#!/bin/bash
# Lane R2H: the X7 run of round 2h part 1 (3f60982) against the two emissions that stand for the head.
W=/home/dombarker/project-offloads/future-version-20261111
python3 -I $W/r2h/bin/r2h_x7_compare.py $W/x7/runs/4dceeaab48e $W/r2h/x7/runs/r2h-3f609822675 $W/r2h/cmp/c1-vs-4dceeaab48e
echo ======
python3 -I $W/r2h/bin/r2h_x7_compare.py $W/sc-x7gates/x7/runs/0e08c52c3ca $W/r2h/x7/runs/r2h-3f609822675 $W/r2h/cmp/c1-vs-0e08c52c3ca
