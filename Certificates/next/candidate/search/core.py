"""Block elimination and Nesterov-Todd predictor-corrector search, untrusted."""

import os
STABLE=os.environ.get("STABILIZE")=="1"
import ctypes as ct
import time
from pathlib import Path

import numpy as np
from collections import defaultdict
from functools import lru_cache
from scipy.linalg.lapack import dpotrf, dpotrs

@lru_cache(None)
def tri(n):
    j, i = np.tril_indices(n)
    return i, j, np.where(i == j, 1.0, np.sqrt(2.0))


def svec(a):
    i, j, k = tri(a.shape[-1])
    return (a[..., i, j] + a[..., j, i]) * (0.5 * k)


def mat(a, n):
    i, j, k = tri(n)
    M = np.empty(a.shape[:-1] + (n, n))
    M[..., i, j] = M[..., j, i] = a / k
    return M


lib = ct.CDLL("./nt.so")
lib.accumulate.argtypes = [ct.c_int] + [ct.c_void_p] * 9
lib.accumulate.restype = ct.c_int


def pointer(a):
    assert a.flags.c_contiguous
    return ct.c_void_p(a.ctypes.data)


def bt(L):
    return L.transpose(0, 2, 1)


class NT:
    def __init__(self, f, init=0.25):
        self.f = f
        self.nu = f.nu
        self.n = f.n
        # every block references either all global variables or one local system
        core = f.coreid
        A = f.A
        ng = len(f.core)
        self.ng = ng
        sc = A.indices.copy()
        pos = {}
        tasks = defaultdict(list)
        live = ng * ng
        for kind, t, _ in f.local:
            bs = f.by[kind, t]
            b = bs[0]["off"]
            end = bs[-1]["off"] + bs[-1]["n"] * (bs[-1]["n"] + 1) // 2
            a, e = A.indptr[b], A.indptr[end]
            active = np.unique(sc[a:e])
            k = core[active]
            y = active[k >= 0]
            v = active[k < 0]
            u = np.concatenate([y, v])
            mapping = np.empty(self.n, np.int32)
            mapping[u] = np.arange(len(u))
            sc[a:e] = mapping[sc[a:e]]
            tasks[(len(y), len(v))].append((live, core[y], v))
            for bb in bs:
                pos[bb["off"]] = (len(u), live)
            live += len(u) ** 2
        self.local = []
        for (g, p), lst in tasks.items():
            starts, ci, pr = map(np.array, zip(*lst))
            self.local.append(
                (
                    ci,
                    pr,
                    starts[:, None, None]
                    + np.arange((g + p) ** 2).reshape(1, g + p, g + p),
                )
            )
        self.tot = live
        dims = []
        sizes = []
        offs = []
        ids = []
        for n, ix in f.groups.items():
            for j in ix[:, 0]:
                dims.append(n)
                ids.append(j)
                if j in pos:
                    w, i = pos[j]
                else:
                    w = ng
                    i = 0
                    x = slice(A.indptr[j], A.indptr[j + n * (n + 1) // 2])
                    sc[x] = core[sc[x]]
                    assert (sc[x] >= 0).all()
                sizes.append(w)
                offs.append(i)
        if max(live, len(A.data), A.shape[0]) >= 2**31:
            raise OverflowError("indices too large for native assembly")
        private_ids = np.concatenate([pr.ravel() for _, pr, _ in self.local])
        assert np.array_equal(np.sort(np.r_[private_ids, f.core]), np.arange(self.n))
        assert np.all(sc >= 0)
        assert A.dtype == np.float64 and A.has_sorted_indices
        self.aux = [
            np.array(x, np.int32) for x in [dims, sizes, offs, ids, A.indptr, sc]
        ] + [np.ascontiguousarray(A.data)]
        self.group = f.groups
        self.s = np.zeros(len(f.b))
        self.z = self.s.copy()
        for n, ix in self.group.items():
            dg = np.arange(n)
            id = ix[:, dg * (dg + 3) // 2]
            self.s[id] = 1.0
            self.z[id] = init
        self.x = np.zeros(self.n)
        self.tm = defaultdict(float)

    def scale(self):
        ss = []
        self.info = {}
        for n, ix in self.group.items():
            s = mat(self.s[ix], n)
            z = mat(self.z[ix], n)
            L = np.linalg.cholesky(s)
            vals, U = np.linalg.eigh(bt(L) @ z @ L)
            if np.min(vals) <= 0:
                raise ValueError(("negval", np.min(vals)))
            v = np.sqrt(vals)
            C = L @ U
            Y = bt(np.linalg.inv(C))
            Z = Y * v[:, None, :]
            D = Z @ bt(Y)
            self.info[n] = (C, Y, Z, v, D)
            ss.append(D.ravel())
        self.D = np.concatenate(ss)

    def hess(self):
        if STABLE and hasattr(self,"fact"):del self.fact
        big = np.zeros(self.tot)
        status = lib.accumulate(
            len(self.aux[0]),
            *[pointer(x) for x in self.aux],
            pointer(self.D),
            pointer(big),
        )
        if status:
            raise ArithmeticError("native assembly index out of bounds")
        g = self.ng
        G = big[: g * g].reshape(g, g)
        ops = []
        for ci, pr, idx in self.local:
            sub = big[idx]
            p = ci.shape[1]
            ee = sub[:, :p, :p]
            if pr.shape[1]:
                B = sub[:, p:, :p]
                C = sub[:, p:, p:]
                if STABLE:
                    t=np.arange(C.shape[1])
                    d=1/np.sqrt(np.maximum(C[:,t,t],1e-24))
                    K=C*d[:,:,None]*d[:,None,:]
                    K=(K+bt(K))*.5
                    for rho in [2.e-15,2.e-13,2.e-11,2.e-9,2.e-7]:
                        try:
                            L=np.linalg.cholesky(K+rho*np.eye(K.shape[1]))
                            break
                        except np.linalg.LinAlgError:pass
                    else:raise ValueError("unstable local normal equations")
                    H=np.linalg.inv(L)*d[:,None,:]
                    V=H@B
                    R=bt(H)@H
                    Z=bt(H)@V
                    ee-=bt(V)@V
                else:
                    R = np.linalg.inv(C)
                    Z = R @ B
                    ee -= bt(B) @ Z
                ops.append((ci, pr, R, Z))
            np.add.at(G, (ci[:, :, None], ci[:, None, :]), ee)
        self.ops = ops
        return G

    def factor(self, G):
        self.gre = 1 / np.sqrt(np.maximum(np.diag(G), 1e-20))
        G *= self.gre[:, None]
        G *= self.gre[None, :]

        # LAPACK on Fortran-order upper triangle.
        if STABLE:
            np.fill_diagonal(G,1.)
            for rho in [1.e-13,1.e-11,1.e-9,1.e-7,1.e-5]:
                X=G.copy()
                np.fill_diagonal(X,1.+rho)
                self.fact,err=dpotrf(X.T,lower=0,overwrite_a=1,clean=0)
                if not err:
                    if rho>1.e-13:print("scaled regularizer",rho,flush=True)
                    break
                print("retrying pivot",err,rho,flush=True)
                del self.fact,X
        else:self.fact, err = dpotrf(G.T, lower=0, overwrite_a=1, clean=0)
        if err:
            raise ValueError(("err", err, "size", self.ng))

    def solve(self, rhs):
        f = self.f
        yg = rhs[f.core].copy()
        y = np.zeros_like(rhs)
        for ci, pr, R, Z in self.ops:
            np.add.at(yg, ci, -(bt(Z) @ rhs[pr][:, :, None])[:, :, 0])
        x, ok = dpotrs(self.fact, self.gre * yg, lower=0)
        if ok:
            raise ArithmeticError(("dpotrs", ok))
        y[f.core] = self.gre * x
        for ci, pr, R, Z in self.ops:
            y[pr] = (R @ rhs[pr][:, :, None] - Z @ y[f.core][ci][:, :, None])[:, :, 0]
        return y

    def nr(self, v):
        res = np.empty_like(self.s)
        for n, ix in self.group.items():
            D = self.info[n][-1]
            res[ix] = svec(D @ mat(v[ix], n) @ D)
        return res

    def alpha(self, dir, s):
        am = -1.0
        for n, ix in self.group.items():
            C, Y, _, v, _ = self.info[n]
            if s:
                Q = bt(Y)
            else:
                Q = bt(C) / v[:, :, None]
            M = Q @ mat(dir[ix], n) @ bt(Q)
            am = min(am, np.min(np.linalg.eigvalsh(M)))
        return -1 / am

    def correct(self, mu, ds, dz):
        res = np.empty_like(self.s)
        for n, ix in self.group.items():
            C, Y, Z, v, _ = self.info[n]
            K = bt(Y) @ mat(ds[ix], n) @ Y
            J = bt(C) @ mat(dz[ix], n) @ C
            # J is diag(v) Jhat diag(v)
            T = K @ (J / v[:, None, :])
            R = -(T + bt(T)) / (v[:, :, None] + v[:, None, :])
            res[ix] = svec(Z @ R @ bt(Z) + mu * (Y @ bt(Y)))
        return res

    def iter(self, step=0.98):
        f = self.f
        A = f.A
        mu = self.s @ self.z / self.nu
        t = time.time()
        self.scale()
        self.tm["scale"] += time.time() - t
        t = time.time()
        G = self.hess()
        self.tm["asm"] += time.time() - t
        t = time.time()
        self.factor(G)
        self.tm["factor"] += time.time() - t
        t = time.time()
        rp = A @ self.x + f.b - self.s
        R = np.zeros_like(self.z)
        for j in range(2):
            rhs = A.T @ (R - self.nr(rp)) - f.c
            dx = self.solve(rhs)
            ds = A @ dx + rp
            dz = R - self.z - self.nr(ds)
            ap = self.alpha(ds, True)
            ad = self.alpha(dz, False)
            if j == 0:
                mu2 = (self.s + ap * ds) @ (self.z + ad * dz) / self.nu
                sigma = min(0.9, max(0.001, (mu2 / mu) ** 3))
                R = self.correct(sigma * mu, ds, dz)
        self.tm["step"] += time.time() - t
        self.s += step * ap * ds
        self.x += step * ap * dx
        self.z += step * ad * dz
        return [ap, ad, sigma]

    def cost(self):
        f = self.f
        return (
            f.f0 + self.x @ f.c,
            f.f0 - self.z @ f.b,
            self.s @ self.z / self.nu,
            np.linalg.norm(f.A @ self.x + f.b - self.s),
            np.linalg.norm(f.A.T @ self.z - f.c),
        )

    def test(self):
        """Compare the elimination to a full Hessian product at an interior iterate."""
        self.scale()
        K = self.hess()
        r = np.random.default_rng(2026).normal(size=self.n)
        self.factor(K)
        z = self.solve(r)
        return np.max(np.abs(r - self.f.A.T @ self.nr(self.f.A @ z)))
