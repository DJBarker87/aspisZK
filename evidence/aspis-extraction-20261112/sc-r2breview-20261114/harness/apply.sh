#!/bin/bash
# usage: apply.sh <tree>   appends the differential-test modules (scratch tree only; never the repo)
T=$1; H=$(cd $(dirname $0); pwd)
cat $H/append_candidate.rs >> $T/crates/aspis-r1-cost-probe/src/candidate.rs
cat $H/append_one_tx.rs >> $T/crates/aspis-r1-cost-probe/src/one_tx.rs
cat $H/append_weights.rs >> $T/crates/aspis-r1-cost-probe/src/weights.rs
cat $H/append_r1_wire.rs >> $T/crates/aspis-r1-cost-probe/src/r1_wire.rs
cat $H/append_state_only_poseidon.rs >> $T/crates/aspis-statement/src/state_only_poseidon.rs
cat $H/append_r1_pool_adapter.rs >> $T/programs/r1-cost-probe/src/r1_pool_adapter.rs
