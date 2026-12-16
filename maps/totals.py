from pathlib import Path
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
C=Counter()
for j in range(5):
    for line in Path('tri%d.log'%j).read_text().splitlines():
        p=line.split()
        if len(p)==4 and all(s.isdigit() for s in p):
            a,b,c,n=map(int,p)
            C[a,b,c]+=n
out=(sum(C.values()),sum(n for (a,b,c),n in C.items() if c<=10 and a<=5 and a+b<=17),sum(n for (a,b,c),n in C.items() if c<=6),C[0,0,6])
assert out==(765598927,62083314,1735,40)
print('All, admitted, max degree 6, degrees 5 and 6 only',out)
