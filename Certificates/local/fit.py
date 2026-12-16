"""Optional NumPy search for the cubic witness. The proof uses check.py only."""
from model import coords, slots
from itertools import combinations
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
n, m = 22, 66
p = np.array(coords(.19970166517668889656))
E = np.eye(m).reshape(n, 3, m)
k,r,ct,c,alpha,num=20,.135,3.0625,0,.54,160
r2 = r*r


def rotate(t, u):
    return np.einsum('abc,ai,bj,ck->ijk', t, u, u, u, optimize=True)


def fit_cubic(C, B, H):
    # Minimize the largest eigenvalue of the weighted Gram of the slices.
    # An exponential update searches over weights for this eigenvalue.
    b = np.linalg.cholesky(B)
    transform = np.linalg.solve(np.linalg.cholesky(H), b)
    target = rotate(C, np.linalg.inv(b).T)
    Y = np.eye(m)
    accum = np.zeros_like(Y)
    best = np.inf
    for _ in range(int(num)):
        eig, V = np.linalg.eigh(transform.T @ Y @ transform)
        Z = rotate(target, V)
        # Least squares allocation of each coefficient among three slots.
        a = 1/np.maximum(eig, eig[-1]*1e-14)
        slots = a[:, None, None] + a[None, :, None] + a[None, None, :]
        F = 3*Z*a[:, None, None]/slots
        G = transform @ V @ F.reshape(m, -1)
        gram = G @ G.T
        score = np.linalg.eigvalsh(gram)[-1]
        if score < best:
            best = score
            slices = rotate(F, V.T @ b.T)
        accum += .06*gram/score
        lam, U = np.linalg.eigh(accum)
        Y = (U*np.exp(lam - lam[-1])) @ U.T
    print(f'Predicted cubic factor {np.sqrt(best):.7f}')
    return slices


def generate():
    A = np.zeros((m, m))
    C = np.zeros((m, m, m))
    weighted = np.zeros_like(A)
    K = np.zeros((n, n))
    U = np.einsum('ij,ijk->ik', p, E)
    P = np.eye(m) - U.T @ U
    R = sum(np.cross(x, t.T).T for x, t in zip(p, E))
    weights = []
    for i, j in combinations(range(n), 2):
        s = p[i] @ p[j]
        b = (2-2*s)**(-.5)
        L = p[j] @ E[i] + p[i] @ E[j]
        l2 = np.outer(L, L)
        q = (E[i].T @ E[j] + E[j].T @ E[i])/2
        A += b**3*(q - .5*s*(E[i].T @ E[i] + E[j].T @ E[j])) + (1.5*b**5-c)*l2
        C += L[:, None, None]*((3*b**5-2*c)*q + 2.5*b**7*l2)
        K[i, j] = K[j, i] = .5*(ct*b**5+c)
        a = 0
        weights.append(a)
        weighted += a*l2

    cross = U @ A @ P
    for j in range(m):
        C[:, j, j] -= cross[j//3, :]
    C = (C + C.transpose(1, 2, 0) + C.transpose(2, 0, 1))/3
    K += .25*(k*np.eye(n) - U @ A @ U.T)
    A0 = P @ A @ P + k*(U.T @ U) + 10*(R.T @ R)
    e, V = np.linalg.eigh(A0)
    # Choose T proportional to a fractional power of A0, then scale it
    # to dominate all the diagonal row matrices associated with K.
    inv = (V*e**(-alpha/2)) @ V.T
    coeff = max(np.linalg.eigvalsh((inv*np.repeat(row, 3)) @ inv)[-1] for row in K)
    T = (V*(coeff*e**alpha)) @ V.T + .002*np.eye(m)
    B = A0 - r2*T
    print(k,r,ct,c,alpha,round(np.linalg.eigvalsh(B)[0],6),flush=True)
    H = (np.eye(m)/r2 + 15*(U.T @ U)/r2 + 100*(R.T @ R))/(1+15*r2/4)
    F = fit_cubic(C, B, H)
    with (HERE/'tensor.txt').open('w') as fout:
        for rank,arr in [(2,T),(3,F)]:
            count,ids=slots(rank)
            vals=np.zeros(count)
            for key,idx in ids.items():
                if idx:vals[abs(idx)-1]=np.sign(idx)*arr[key]
            print(*(int(round(v*10**6)) for v in vals),file=fout)
if __name__=='__main__':generate()
