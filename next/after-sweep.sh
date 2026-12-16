#!/usr/bin/env bash
# Place the additional proofs and replay in a separate archive. Run once per search.
set -euo pipefail
project="${1:-$HOME/thomson22_route}"
root="$project/release-160/Thomson22"
dest="$project/sweep160"
out="$dest/extension"
test ! -e "$out"
cd "$root"
exec >>"$dest/collect.log" 2>&1
trap 'rc=$?; if [[ "$rc" -ne 0 ]]; then echo "FAILED $rc" > "$dest/collect.status"; fi' EXIT
date
echo WAITING > "$dest/collect.status"
until [[ $(cat "$dest/results/status") == CHECKED ]]; do
    if grep -q '^FAILED' "$dest/results/status"; then exit 1;fi
    sleep 60
done
echo CHECKING > "$dest/collect.status"
python3 -B -u next/extra.py "$out" --collect-from "$project" --jobs 3
cp next/extra.py "$dest/extra.py"
tar -C "$dest" --transform='s|^|Thomson22/next/|' -cJf "$dest/extension-checked.tar.xz" extra.py extension
cd "$dest"
sha256sum extension-checked.tar.xz > extension.sha256
date
echo CHECKED > "$dest/collect.status"
