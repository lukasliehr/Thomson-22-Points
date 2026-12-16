from tree import *
def main():
    folder,budget,mode,a,n=sys.argv[1:6];folder=Path(folder);folder.mkdir(exist_ok=True)
    src=mesh();sol=opt();V=Exact();S=masks();u=inputs();t=time.time()
    ids=sorted(u)
    ids=np.random.default_rng(625).permutation(ids)
    for i in ids[int(a)::int(n)]:
        row=src[i];wt=0;tic=time.process_time()
        x=u[i].copy()
        if Path(f'pine/{i}.bin').exists():
            (folder/f'{i}.bin').write_bytes(Path(f'pine/{i}.bin').read_bytes())
            print(i, 'Y', 'pilot',flush=True)
            continue
        w,log,memo=solve(row,V,sol,S,x,int(budget),wt,float(mode))
        if w:(folder/f'{i}.bin').write_bytes(w)
        (folder/f'{i}.log').write_text(repr(memo))
        print(i, 'Y' if w else 'N',*log,round(time.process_time()-tic,2),round(time.time()-t,2),flush=True)
if __name__=='__main__':main()
