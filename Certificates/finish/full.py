"""Enumerate the complete-contact subcases of a remaining list and check the target mapping."""
from profile import *
p=Path(sys.argv[1])
raw=p.read_bytes()
assert len(raw)%41==0
target=[sum(b<<i for i,b in enumerate(row)) for row in json.loads((ROOT/'local'/'graph.json').read_text())['adjacency']]
ok=Counter();target_rows=[]; rem=bytearray()
for k in range(len(raw)//41):
 row=raw[41*k:41*k+41]
 g=decode(row);D=list(map(int.bit_count,g))
 if min(D)<4 or max(D)>7 or D.count(4)+D.count(7)>4: continue
 if min(D)==5 and max(D)==6:
    a=next(isos(g,target),None)
    if a is not None:
        target_rows.append((k,a)); continue
 ok[D.count(4),D.count(7)]+=1;rem.extend(row)
print('possible complete, excluding reference',sum(ok.values()),'histogram',sorted(ok.items()))
print('complete contacts imply reference for',target_rows)
assert len(target_rows)==1
Path(sys.argv[2]).write_bytes(rem)
