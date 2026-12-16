"""Verify the mapping of the original proof tree to the repository layout.

Pass an unmodified directory containing the four original manifests, e.g.
an extraction of the pre-reorganization snapshot recorded in README.md.
This compares input files and arithmetic programs, not computation results.
"""
from pathlib import Path
import hashlib
import sys

if not __debug__ or len(sys.argv) != 2:
    raise SystemExit('Pass the original, unmodified proof directory with assertions enabled.')

ROOT = Path(__file__).resolve().parents[1]
OLD = Path(sys.argv[1])
MANIFESTS = ('INPUTS.sha256', 'CONTINUATION.sha256', 'SPARSE.sha256', 'FINAL.sha256')
assert hashlib.sha256((OLD/'FINAL.sha256').read_bytes()).hexdigest() == '0c2d29a1d6971a1488ec8654595789803e6b279ed61d5dc48872425354475232'


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


entries = {}
for name in MANIFESTS:
    for m in (OLD/name).read_text().splitlines():
        sha, rel = m.split('  ',1)
        p = Path(rel)
        assert not p.is_absolute() and '..' not in p.parts
        assert p not in entries and digest(OLD/p) == sha, rel
        entries[p] = sha

# Top-level handoffs and their old inventory scripts live in the snapshot.
# Documentation is reorganized. No verifier in the stage directories is exempt.
omitted = {Path(p) for p in (*MANIFESTS, '.gitignore', '.gitattributes',
                          'package.py', 'replay.sh', 'replay-four.sh', 'replay-two.sh')}
checked = []
for p, sha in entries.items():
    if p.suffix == '.md' or p in omitted:
        continue
    assert digest(ROOT/p) == sha, p
    checked.append(p)

# Compare the common setup, --full branch and final checks. The only change
# allowed within the latter section is the new option in the usage message.
def commands(path):
    text = path.read_text()
    setup = text[text.index('set -euo pipefail'):text.index('  --inventory)')]
    route = text[text.index('  --nine|--delta|--new|--checkpoint|--full)'):]
    usage = "  *) echo 'Usage: bash replay.sh [--inventory|--last|--direct|"
    assert route.count(usage) == 1
    return setup, route.replace(usage + '--reference|', usage)


assert commands(OLD/'replay.sh') == commands(ROOT/'replay.sh')
assert len(entries)==1373
print('PASS',len(entries),'source digests and',len(checked),'unchanged files in the certificate tree.')
print('PASS full route commands and the final two-case invocation are unchanged.')
