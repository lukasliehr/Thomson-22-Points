from shapes import *
from test import table
import numpy as np
from scipy.optimize import Bounds,milp,LinearConstraint
import scipy.sparse as sp
def pick(L,stars,disjoint,degree3=True,limit=20):
    nvars=0;rows=[];b=[];stars=list(stars);choice=defaultdict(list);cost={};groups={};byedge=defaultdict(set)
    def create(w):
        nonlocal nvars
        nvars+=1;cost[nvars-1]=w;return nvars-1
    def add(data,rhs):
        rows.append(data);b.append(rhs)
    for j,(s,T) in enumerate(stars):
        g=L[s]
        side={}
        for i in T:
            for q,v in T[i]:
                t=create(len(q))
                groups[t]=j,i,q,v
                choice[i].append(t)
                for a,c,e,f in q:
                    if (a,c) not in side:
                        side[a,c]=create(1000)
                    byedge[side[a,c]].add(t)
        if disjoint:
            for face in choose(V,3):
                if all(b in g[a] for a,b in choose(face,2)):
                    add({side[e]:1 for e in choose(face,2) if e in side},1)
        if degree3:
            for i in V:add({v:1 for e,v in side.items() if i in e},len(g[i])-3)
    for z,tab in byedge.items():
        bymesh=defaultdict(list)
        for t in tab:bymesh[groups[t][1]].append(t)
        for r,v in bymesh.items():add({**{t:1 for t in v},z:-1},0)
    for i in L:
        if i not in choice:return
        add({t:-1 for t in choice[i]},-1)
    mat=sp.lil_matrix((len(rows),nvars))
    for j,r in enumerate(rows):
        for v,w in r.items():mat[j,v]=w
    opt=milp(np.array(list(cost.values())),integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(mat.tocsr(),-np.inf,b),options={'time_limit':limit})
    if opt.x is None:return
    result=[{} for s,T in stars]
    for v in groups:
        if opt.x[v]<0.5:continue
        j,i,q,p=groups[v];result[j][i]=(q,p)
    return int(round(opt.fun)),result
if __name__=='__main__':
    import json
    L=source();del L[11323]
    N=int(sys.argv[1])
    for s in [12280,12279,264,10157]:
        T=table(L[s],L,N)
        if len(T)!=len(L):print(s,'miss',set(L)-set(T),flush=True);continue
        for cond in [True,False]:
            r=pick(L,[(s,T)],cond)
            print(N,s,cond,r and r[0],flush=True)
            if r:
                with open(f'map{N}_{s}_{int(cond)}.json','w') as f:json.dump(r[1][0],f)
                a=set(q for Q,p in r[1][0].values() for q in Q)
                print(sorted(a),flush=True)
