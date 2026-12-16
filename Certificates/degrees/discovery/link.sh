set -eu
cd valence
d=$1; k=$2
python link_probe.py "$d" "$k" 23 1
python export.py "link${d}_${k}_1.npz" "link${d}_${k}_1.json"
python ../../valence/check_degree.py ../bern "link${d}_${k}_1.json"
