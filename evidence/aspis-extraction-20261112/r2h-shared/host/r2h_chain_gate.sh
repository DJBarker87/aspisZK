#!/bin/bash
# Lane R2H chain (not itself in a scope): the round gate on round 2h part 2 (f0b57a47776), whose verifier ELF differs
# from the head's (02ce4424... against 33d66a28...; the Pool is identical). W/fv_round_checks.sh (the lead's script,
# unchanged), as lane F3 ran it for round 2g, in one fv_slot.sh scope with memory cap 6 GiB. The verifier ELF has the
# measurement ids (attempt R2H-c2-meas), the Pool ELF is the deployed-feature build (R2H-c2-pool).
# Time is expected in compilation (four cold target directories), about 6 minutes of client tests, then the mutant
# campaign and the worst-case runs.
set -u
W=/home/dombarker/project-offloads/future-version-20261111; R=$W/r2h
cd $W
df -h ~ | tail -1
FV_CAP_G=6 bash fv_slot.sh R2H-c2-gate-1 10800 bash fv_round_checks.sh r2h-f0b57a47776 r2h/src-f0b57a47776 $R/out/R2H-c2-meas/artifacts/aspis_r1_cost_probe_program.so $R/out/R2H-c2-pool/artifacts/aspis_pool.so
echo "R2H-c2-gate-1 exit $?"
tail -3 rounds/r2h-f0b57a47776/steps.txt
df -h ~ | tail -1
echo R2H-CHAIN-GATE-DONE
