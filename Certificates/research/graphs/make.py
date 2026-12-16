"""Write explicit labels for three independent deductions. No search is needed for verification."""
from patch import *
L=inputs();P,S=json.load(open(HERE/'shared.json'));D=Path('labels')
D.mkdir(exist_ok=True)
g,opt=core(5084212105510944);H=enum(264,g,opt,L)
for name in ['shared','ten','three']:
 data=['row\tchoices\timage_of_0_through_21']
 for i in sorted(L):
    mask='-'
    if name=='shared':p=S[str(i)]
    if name=='ten':
        q,p=min(H[i],key=lambda x:(len(set(x[0])^{5}),len(x[0]),x[0])) if i!=264 else H[i][0]
        mask=''.join('1' if j in q else '0' for j in range(10))
    if name=='three':
        q,p=json.load(open(HERE/'map3_12280_0.json'))[str(i)]
        mask=','.join(f'{a}-{b}' for a,b,c,d in q) or '-'
    data.append(str(i)+'\t'+mask+'\t'+' '.join(map(str,p)))
 (D/(name+'.tsv')).write_text('\n'.join(data)+'\n')
