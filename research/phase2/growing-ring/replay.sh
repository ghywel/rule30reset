#!/usr/bin/env bash
# ./replay.sh fast     checks the small, independent controls
# ./replay.sh          also reruns the main finite searches and speed
# ./replay.sh full     also reruns the exploratory potential and prefix calculations
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cd "$scratch"
export PYTHONDONTWRITEBYTECODE=1
compare() {
    local name=$1
    shift
    "$@" > "$name.txt"
    diff -u "$here/$name.txt" "$name.txt"
    echo "$name ok"
}
compile() {
    "${CXX:-c++}" -std=c++17 -O3 "$here/$1.cpp" -o "$1"
}
for n in audit controls walls arithmetic integers critical; do compare "$n" python3 "$here/$n.py"; done
if [[ ${1:-} == fast ]]; then exit 0; fi
for n in gaps lift more speed torus square; do compile "$n"; done
for n in gaps lift more; do compare "$n" "./$n"; done
compare speed ./speed 1000000
compare torus ./torus 30
compare square ./square 52
for n in ancestors age sparse physical; do compile "$n"; compare "$n" "./$n"; done
if [[ ${1:-} == full ]]; then
    compile reach
    compare reach ./reach
    compare cylinders python3 "$here/cylinders.py"
    for n in front upper potential; do compile "$n"; done
    compare front python3 "$here/sweep.py" 18
    compare faster python3 "$here/faster.py" 22
    {
        ./potential 15 44 5
        ./potential 18 35 4
        for i in 22 23 24 25; do ./potential "$i" 17 2; done
    } > pot.txt
    diff -u "$here/pot.txt" pot.txt
    echo 'potential ok'
fi
