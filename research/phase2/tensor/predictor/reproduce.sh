#!/bin/sh
# claudeM5: rebuild the width diagnostic of the predictor block in a fresh directory OUT.
# usage: sh reproduce.sh OUT        (needs a C++17 compiler and python3; under a minute on ten cores)
set -e
here=$(cd "$(dirname "$0")" && pwd)
mkdir "$1"
cd "$1"
c++ -O3 -std=c++17 -pthread -o splits "$here/../splits/splits.cpp"
c++ -O3 -std=c++17 -o authority "$here/authority.cpp"
c++ -O3 -std=c++17 -o ctrl "$here/ctrl.cpp"
./splits 1048576 0 10 seed20
python3 -I -c "import hashlib; d=hashlib.sha256(open('seed20.cols','rb').read()).hexdigest(); assert d=='98267f93a9d563755a800d81c6c64e42fd977013fb293fc32c26c8d0720f7595', d"
./ctrl 1048576 1 ctrl1.cols
./ctrl 1048576 2 ctrl2.cols
for x in seed20 ctrl1 ctrl2; do
  echo "== $x"
  ./authority $x.cols 1048576 64 16384 65536 262144 1048448
done > authority.txt
diff "$here/authority.txt" authority.txt && echo "authority.txt reproduced"
python3 -I "$here/silent.py" seed20.cols
