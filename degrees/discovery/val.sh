set -eu
cd degrees
d=$1; a=$2; b=$3; eq=0
if [[ $d == 4 ]]; then eq=1; fi
config="22 $d $a $b ${4:-9} ${5:-10} 7 12 16 $eq 1 1"
python search.py $config 650 ${6:-20}
base="search-${config// /-}"
python refine.py "$base.npz" ${7:-12}
python ../valence/export.py "best-$base.npz" "$base.json"
python ../../valence/check_degree.py ../bern "$base.json"
