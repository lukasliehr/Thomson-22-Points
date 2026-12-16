from witness import *
from propose import getsolver,start,B,p
def run(src,dst,rounds=(0,250,650),weight=3,seed=0):
 ids0=np.loadtxt(src,dtype=int,ndmin=1)
 assert len(ids0)>0 and set(ids0)<=set(inputs())
 ids,G,M,raw=read_graphs(count=ids0)
 chk=Check();m=getsolver('tuned')
 left=[];lowest=1<<61;begin=time.monotonic();hits=0
 with open(dst+'.proof','wb') as store:
  for k,row in enumerate(M):
   F=np.zeros(S+D+4)
   if seed==0:F[:1146]=start(ids[k])
   grid=m.mix(row.ctypes.data,F.ctypes.data,*rounds,.36,seed,p.ctypes.data,weight,B)
   packed=pack(int(ids[k]),F) if grid>0 else None
   v=chk.apply(row,ids[k],packed) if packed else -1
   if grid>0:hits+=1
   if Q(v,1<<42)>limit:lowest=min(v,lowest);store.write(packed)
   else:left.append(int(ids[k]))
 Path(dst+'.left').write_text(''.join(f'{k}\n' for k in left))
 print('tested',len(ids),'hits',hits,'verified',len(ids)-len(left),'open',len(left),'minimum',lowest,'seconds',round(time.monotonic()-begin,2),flush=True)
if __name__=='__main__':
 if len(sys.argv)>3:run(*sys.argv[1:3],tuple(map(int,sys.argv[3:6])),float(sys.argv[6]),int(sys.argv[7]))
 else:run(*sys.argv[1:3])
