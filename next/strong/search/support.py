"""One-sided angle polynomials in a full labelled moment relaxation."""
from itertools import combinations
import json
from pathlib import Path
import math
import os

import numpy as np
from scipy import sparse
import reduced
from config import group,A
from theta_support import exps,scale,exponents

lift0=reduced.lift
make0=reduced.make
vertices=[i for i in range(22) if min(p[i] for p in group)==i]

def defaults():
    base=json.loads((Path(__file__).parents[1]/"supports.json").read_text())
    assert base["exp"]==[list(e) for e in exps]
    return {str(100+i):base["polys"][i%2] for i in range(2*len(vertices))}

def prices():
    if os.environ.get("N22_PRICES"):
        return json.loads(Path(os.environ["N22_PRICES"]).read_text())
    return defaults()

def lift(b,p,lookup):
    if b["kind"]=="zonal" and b["n"]==1: return b,[0]
    return lift0(b,p,lookup)

def make(key,D,cfg):
    config,m=make0(key,D,cfg)
    theta=np.zeros((D+1,D+1,D+1))
    custom=prices()
    faces=[t for t in m.triples if all(A[a]>>b&1 for a,b in combinations(t,2))]
    new0=m.npsd
    rows=[];cols=[];coefs=[]
    for ident in sorted(map(int,custom)):
        assert 100<=ident<200
        i=vertices[((ident-100)//2)%len(vertices)]
        orb=sorted(set(g[i] for g in group))
        sign=2*(ident%2)-1
        col=m.npsd-new0
        values=custom[str(ident)]
        basis=exponents(len(values))
        assert max(map(sum,basis))<=D
        theta.fill(0)
        for e,w in zip(basis,values,strict=True):
            theta[e]=w/scale
        m._newpsd('angle%d'%ident,1,kind='zonal',deg=ident)
        for t in faces:
            off=m.eq_by["T_"+"_".join(map(str,t))]["off"]
            for anchor in orb:
                if anchor not in t: continue
                axis=2-t.index(anchor)
                for e in m.exps:
                    value=theta[e[axis],e[(axis+1)%3],e[(axis+2)%3]]
                    if max(e)==0:value-=sign*2*math.pi/A[anchor].bit_count()
                    if abs(value)>1e-14:
                        rows.append(off+m.rowid[e]); cols.append(col); coefs.append(-value/len(orb))
    B=sparse.coo_matrix((coefs,(rows,cols)),shape=(m.neq,m.npsd-new0))
    m.BP=sparse.hstack([m.BP,B],format='csr')
    m.cpsd=np.r_[m.cpsd,np.zeros(m.npsd-new0)]
    return config,m

def save(cfg,m,f,z,out,bits=42):
    v,ps=f.recons(z)
    print('Coefficient residual',np.linalg.norm(m.BF@v + m.BP@ps - m.rhs))
    lib=reduced.certlib
    fs=lib.factors_from_solution(m,ps,0)
    fc=lib.floatcert(m,cfg,lib.shares_of(m,v),fs)
    lib.write_cert(fc,str(out),bits)

def install():
    reduced.make=make
    reduced.lift=lift
    reduced.tocert=save
