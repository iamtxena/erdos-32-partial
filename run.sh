#!/bin/bash
# run.sh kmin kmax N0 threads
N=$3
for k in $(seq $1 $2); do ./search 0 $k $N $4 > data/s_$k.log; n=$(grep ' FEAS' data/s_$k.log | tail -1 | sed 's/.* N=\([0-9]*\) .*/\1/'); [ -n "$n" ] && N=$((n+1)); done
