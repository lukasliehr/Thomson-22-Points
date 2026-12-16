"""Profile the verified residual stream, retaining original row indices."""
from check import Path, load_graphs, np

ids, G=load_graphs()
left=list(map(int,Path('left.txt').read_text().split()))
assert left==sorted(set(left)) and set(left)<=set(ids)
a,b=np.triu_indices(22,1)
def profile(name,rows):
    mat=np.zeros((len(rows),22,22),'u1')
    mat[:,a,b]=G[rows]
    d=mat.sum(axis=1)+mat.sum(axis=2)
    assert d.min()>=4 and d.max()<=8
    print(name,len(rows))
    print("minimum degree 4",int(np.sum(d.min(axis=1)==4)))
    print("numbers of degree-four vertices",np.bincount((d==4).sum(axis=1),minlength=6).tolist())
    print("maximum degree 6/7/8",np.bincount(d.max(axis=1).astype(int),minlength=9)[6:].tolist())
    print("all degrees 5 and 6",int(np.sum((d.min(axis=1)>=5)&(d.max(axis=1)<=6))))
    print("reference family",10157 in rows,"second trial family",11323 in rows)
profile("input",ids)
profile("remaining",left)
