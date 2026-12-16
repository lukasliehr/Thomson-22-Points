"""Generate an orbit cover for nonempty weak sets on the candidate completion.
All pair intervals in the output use units of 10^-6, closed on both sides.
They are initial enclosures only. The order and diagonal constraints still apply.
"""
from pathlib import Path
import json,itertools,sys
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("Enable assertions")
here=Path(__file__).parent.resolve()
root=here.parent
M=json.loads((root/'local/graph.json').read_text())
A=M['adjacency'];group=M['automorphisms']
pairs=list(itertools.combinations(range(22),2))
E={p for p in pairs if A[p[0]][p[1]]}
def edge(i,j):return (i,j) if i<j else (j,i)
def move(g,e):return edge(g[e[0]],g[e[1]])
def common(e):return {j for j in range(22) if A[e[0]][j] and A[e[1]][j]}
def orbit(e):return {move(p,e) for p in group}
def name(e):return '%d,%d'%e
assert len(E)==60 and len(group)==24
for g in group:
    assert sorted(g)==list(range(22)) and {move(g,p) for p in E}==E
assert all(list(map(g.__getitem__,p)) in group for g in group for p in group)
def build():
    reps=[(0,5),(1,14),(0,2),(1,20)]
    assert [len(orbit(e)) for e in reps]==[12,12,24,12]
    S=set();rows=[]
    for rep in reps:
        U=orbit(rep)
        assert not S&U
        C=common(rep);assert len(C)==2
        opp=tuple(sorted(C));assert opp not in E
        rim={edge(i,j) for i in rep for j in C}
        fixed=rim|S
        assert rep not in fixed
        d={e:515000 if e in rim else 475000 if e in fixed else 334978 for e in E}
        box={}
        for pair in pairs:
            if pair in E:
                lo,hi=d[pair],475000 if pair==rep else 795000
            else:
                x,y=pair;neigh=common(pair);n=len(neigh)
                vals=sorted([d[edge(x,i)]+d[edge(y,i)] for i in neigh],reverse=True)
                lo=max([-1000000]+[sum(vals[:i])**2//(2*i*(1000000+(i-1)*795000))-1000000 for i in range(1,n+1)])
                hi=[115000,435000,475000][min(2,n)]
            assert lo<hi
            box[name(pair)]=[lo,hi]
        rows.append(dict(weak=rep,opposite=opp,forced_strong=sorted(fixed),rim=sorted(rim),
                         minimal_in=sorted(U),stabilizer=[g for g in group if move(g,rep)==rep],intervals=box))
        S.update(U)
    assert S==E
    return dict(scale=1000000,reference_labelling='local/graph.json',cells=rows)
if __name__=='__main__':
    data=build();p=here/'four.json'
    if '--record' in sys.argv:p.write_text(json.dumps(data,separators=(',',':'))+'\n')
    assert json.loads(p.read_text())==json.loads(json.dumps(data))
    for row in data['cells']:
        print('weak representative',row['weak'],'rim',row['rim'],'opposite',row['opposite'],'forced strong',len(row['forced_strong']),'stabilizer',len(row['stabilizer']))
    print('PASS cover only. No energy exclusion on these four cells is asserted.')
