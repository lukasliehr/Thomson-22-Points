"""List proposal parameters by decoding the checked restricted archives."""
from restricted import data
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent


def table():
    lines=['file\trow\tD\tBITS\tPRIOR\tGE\tLE\tFLOOR']
    for d in ('limited','rules'):
        for p in sorted((HERE/d).glob('*.qx')):
            w=data(p)
            r=w['cut']
            join=lambda a: ','.join(map(str,a)) or '-'
            expr = str(r['min'])+':'+join(r['indices']) if r else '-'
            sign = r.get('sign',1) if r else 0
            values = [str(p.relative_to(HERE)),w['row'],w['D'],w['bits'],join(w['prior']),
                      expr if sign==1 else '-',expr if sign==-1 else '-',int(r is None)]
            lines.append('\t'.join(map(str,values)))
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    text=table()
    if sys.argv[1:]==['--record']:
        (HERE/'settings.tsv').write_text(text)
    assert (HERE/'settings.tsv').read_text()==text
    print(text,end='')
