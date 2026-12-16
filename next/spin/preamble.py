from pathlib import Path
import sys,os
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'finish'))
sys.path.insert(1,str(HERE/'../candidate/search'))
from profile import decode,isos
GID=int(os.environ['REC'])
raw=(ROOT/'families/weak-open.g6').read_bytes()
assert 0<=GID<16060
adj=decode(raw[41*GID:41*(GID+1)])
assert sum(x.bit_count() for x in adj)==120
def order_faces():
    from itertools import combinations as choose
    E=[(i,j) for i,j in choose(range(22),2) if adj[i]>>j&1]
    oriented={}
    def add(i,j,k):
        for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
            if (a,b) in oriented:
                assert oriented[a,b]==c
            oriented[a,b]=c
    def third(i,j):
        mask=adj[i]&adj[j]
        assert mask.bit_count()==2
        return [v for v in range(22) if mask>>v&1]
    i,j=E[0];add(i,j,third(i,j)[0])
    while len(oriented)<120:
        n=len(oriented)
        for (i,j),k in list(oriented.items()):
            if (j,i) not in oriented:
                t=third(i,j)
                t.remove(k);add(j,i,t[0])
        assert n<len(oriented)
    return oriented
ori=order_faces()
