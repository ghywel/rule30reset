#!/bin/bash
# claudeM5 (M325). Run in a work directory holding A.npy (from recount.py).
# exact.sh NAME WORD SECONDS : UNSAT means no single eastern row beside 0111 reads WORD with every 20-cell prefix in A
D=$(cd "$(dirname "$0")" && pwd); mkdir -p ex
python3 $D/enc.py "$2" ex/$1.cnf 1 > /dev/null && s=$(date +%s) && r=$(timeout $3 kissat -q ex/$1.cnf | grep '^s' ); echo "$1 ${r:-s TIMEOUT} $(( $(date +%s)-s ))s"; rm -f ex/$1.cnf
