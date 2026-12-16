from extensions import *
def minimal_union(L,D,C):
    def possible_union(live):
        todo=[]
        for i in L:
            candidates={e-live for e in D[i] if C<=e}
            if frozenset() in candidates:continue
            if len(candidates)==1:return possible_union(live|next(iter(candidates)))
            todo.append(candidates)
        if not todo:return live
        return min((possible_union(live|s) for s in min(todo,key=len)),key=len)
    return possible_union(C)
def explore(L):
 g,opt=core(5084212105510944)
 for j,e in enumerate(opt):
  for rev in [False,True]:
   ref=flip(L[src],*e) if rev else L[src]
   seen=set()
   for steps in orders(g,e,rev):
    f=pattern(ref,steps)
    key1=tuple(sorted(tuple(sorted(t)) for t in f))
    if key1 in seen:continue
    seen.add(key1)
    if not all(next(locs(orient(L[i]),f),None) for i in [10157,6678,12279,264,334,460,257,2018,342,5189,6672,7135,5998,5191,255,353]):continue
    out=solve(L,f,48)
    if out:
     D,A=out
     for c in A:
      w=minimal_union(L,D,c)
      print(j,int(rev),len(c),len(w),flush=True)
      yield D,c,w,f
if __name__=='__main__':
 L=inputs();best=None
 for D,C,W,P in explore(L):
    x=(-len(C),len(W))
    if best is None or x<best:
       best=x
       pick={i:next(p for e,p in D[i].items() if C<=e<=W) for i in L}
       (HERE/'shared.json').write_text(json.dumps((P,pick)))
