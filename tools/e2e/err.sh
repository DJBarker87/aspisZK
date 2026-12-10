#!/bin/bash
S=/private/tmp/claude-501/-Users-dominic-ZK/dd1e5acf-262b-429f-9dd1-c95d82658eac/scratchpad
awk -v pat="E2EPoolCostProofs.lean:$1:" -v nl="${2:-40}" 'index($0,pat){f=1;n=0} f{print; n++} n>nl{exit}' $S/proofs.out | cut -c1-${3:-170}
