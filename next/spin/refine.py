from preamble import *
from spfaces import *
SUP=json.loads((HERE/'supports.json').read_text())
def facecharge(B,T):
    t=T.t;i,j,k=t
    if not T.face:return
    pols=[{} for _ in range(7)]
    for w,J in enumerate([T.all]+T.weak):
        if w and rep(T.E[w-1]) not in ACTIVE:continue
        def add(L,typ,sg,p):
            P=SUP[f'{int(w>0)}{typ}{sg}']
            for r,c in zip(exps(4),P):
                e=[0]*3
                for a in range(3):e[p[a]]=r[a]
                addto(pols[L],J[tuple(e)],Q(c,1<<29))
        add(0,'d',1,[0,1,2] if not w else [(w-1+h)%3 for h in range(3)])
        for p0 in range(3):
            typ='a' if not w or p0==w-1 else 'b'
            p=[p0,(p0+1)%3,(p0+2)%3] if typ=='a' else [w-1,p0,4-w-p0]
            for z,s0 in enumerate([1,-1]):add(1+2*p0+z,typ,s0,p)
    orient=1 if ori[i,j]==k else -1
    B.block(1,('anch',t),('local',t))
    B.row(0,0,sub(scale(B.vec(i,j,k),orient),pols[0]))
    for p0 in range(3):
        v=t[2-p0];e=unit(B.ang[t,v])
        for z,s0 in enumerate([1,-1]):
            B.block(1,('ang',t,p0,s0),('local',t))
            B.row(0,0,sub(scale(e,s0),scale(pols[1+2*p0+z],Q(1,2))))
def globe(B):
    B.ang={(t,v):B.new() for t in B.tri if t in faces for v in t}
    for v in V:
        P=many(*(unit(i) for (t,u),i in B.ang.items() if u==v))
        for sign in [1,-1]:
            B.block(1,('sum',v,sign))
            B.row(0,0,scale(sub(P,unit(c=Q(3141592653589+(sign<0),10**12))),sign))
