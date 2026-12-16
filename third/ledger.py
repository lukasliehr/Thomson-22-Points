"""Generate a human-readable row index directly from a successful arithmetic replay."""
from pathlib import Path
import lzma,json,re,hashlib
import sys
HERE=Path(__file__).parent.resolve()
sys.path.insert(0,str(HERE.parent/'next/hybrid'))
import mesh
def make(path,out):
    log=(path/'replay.log').read_text()
    assert 'PASS restricted post-census replay.' in log
    rows=list(map(int,(path/'closed.txt').read_text().split()))
    values={}
    for l in log.splitlines():
        if l.startswith('degree '):value=l.split()[7];D=int(l.split()[1])
        if l.startswith('PASS row '):
            i=int(l.split()[2]);assert i not in values
            assert len(value)==19,(i,value)
            values[i]=(value[:-16]+'.'+value[-16:],D)
    if 10157 in rows and 10157 not in values:
        assert 'Reference orbit cover accepted for row 10157.' in log
        rows.remove(10157)
    assert rows==list(values)
    lines=['row\tsymmetries\tdegree4_vertices\tdegree7_vertices\tmoment_degree\troot_basis\tpatches\tcompounds\textra_forms\tangles\trim\tpaths\tedge_split\tfraction_bits\tcertified_floor']
    for i in rows:
        w=json.loads(lzma.decompress((path/'proofs'/f'{i}.xz').read_bytes()))
        g=mesh.graph(i);d=list(map(sum,g))
        assert w['row']==i and values[i][1]==w['D']
        q=w.get('four',{})
        col=[i,len(mesh.group_of(g)),d.count(4),d.count(7),w['D'],w['profile'],len(q.get('patches',[])),q.get('compounds',''),q.get('rich',''),int(q.get('local',True)),w.get('rims',0),w.get('gates',0),q.get('level',0),w['bits'],values[i][0]]
        lines.append('\t'.join(map(str,col)))
    out.write_text('\n'.join(lines)+'\n')
    print('count',len(rows),'minimum',min(values.values()))
if __name__=='__main__':make(HERE,HERE/'ledger.tsv')
