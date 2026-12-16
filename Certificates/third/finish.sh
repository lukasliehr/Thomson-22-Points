#!/usr/bin/env bash
# Once the separate forecast run has finished, check all new witnesses together.
set -euo pipefail
project="${1:-$HOME/thomson22_route}"
root="$(cd "$(dirname "$0")/.." && pwd)"
dest="$project/third"
out="$dest/followup"
test ! -e "$out"
cd "$root"
exec >>"$dest/union.log" 2>&1
trap 'rc=$?; if [[ "$rc" -ne 0 ]];then echo "FAILED $rc" > "$dest/union.status";fi' EXIT
date
echo WAITING > "$dest/union.status"
while (( SECONDS < 25200 )); do
    running=0
    for name in n22-sweep160 n22-quad-4 n22-quad-lift n22-resolve n22-quad-strong2 n22-strong-2; do
        if tmux has-session -t "=$name" 2>/dev/null;then running=1;fi
    done
    if [[ $running -eq 0 ]];then break;fi
    sleep 60
done
echo CHECKING > "$dest/union.status"
python3 -B -u third/combine.py "$out" --collect-from "$project" --jobs 5
tar -C "$dest" --transform='s|^|Thomson22/third/|' -cJf "$dest/followup.tar.xz" followup
cd "$dest"
sha256sum followup.tar.xz >followup.sha256
date
echo CHECKED > "$dest/union.status"
