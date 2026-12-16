"""Find a smallest subcover of an already verified collection of labelled conditions."""
import sys
import csv
from itertools import combinations
from pathlib import Path
from collections import defaultdict

def select(folder):
    rows=defaultdict(list)
    with (folder/'cover.tsv').open() as f:
        for record in csv.DictReader(f,delimiter='\t'):
            path=folder/'branches'/record['test']
            rows[int(record['row'])].append((path,set(map(int,record['orbit_indices_within_row'].split(',')))))
    for i,V in rows.items():
        total=set().union(*(s for _,s in V))
        def score(X):
            return len(X),sum(p.stat().st_size for p,s in X)
        assert len(V)<20
        selected=min((subset for k in range(len(V)+1) for subset in combinations(V,k)
                      if set().union(*(s for p,s in subset))==total),key=score)
        print(i,score(selected),[p.name for p,s in selected])

if __name__=='__main__':
    select(Path(__file__).resolve().parent)
