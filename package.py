"""Legacy packager for the first census only. Use git archive HEAD for the full handoff."""
import tarfile
from pathlib import Path
root=Path(__file__).parent.resolve()
files=[]
for sub in ['local','candidate','hole','maps','spectral','finish','sieve','degrees','structure','families','endgame','verification']:
    for f in (root/sub).rglob('*'):
        if not f.is_file() or any(p in f.parts for p in ('__pycache__','work','chunks','chunks2','batch','deeper','trees','again')):continue
        if f.suffix in ('.so','.npz','.gz','.pyc') and f.name!='plantri58.tar.gz':continue
        files.append(f)
files+=list((root/'refs/study/counts/ref').glob('*.*'))+[root/'refs/study/counts/verify.py',root/'refs/T18/Certificates/N18/bridge/check16.py',root/'refs/T18/AnalyticArguments/PROOF.md']
files+=[root/'refs/study'/name for name in ('counts/search.py','counts/mine.cpp','counts/dense.py','special/hist.py','special/export_hist.py')]
files+=[root/name for name in ['check.sh','package.py','README.md','ROUTE.md','SOURCES.md','requirements.txt','replay.log'] if (root/name).exists()]
out=root/'Thomson22-reduction.tar.xz'
with tarfile.open(out,'w:xz',preset=5) as tar:
    for f in sorted(files):
        tar.add(f,arcname='Thomson22/'+str(f.relative_to(root)))
print(len(files),'files,',out.stat().st_size,'bytes')
