Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. Terminal-arm target: not proved.

No new theorem is claimed. The real program and any bit figure are out of scope.

The round 272 and 273 receipts were already committed at `aedd8a55a33`. Their five attempt artifacts were recovered and the committed source hashes agree. The landing check recognizes the five modules. Their successful X20 compiles and axiom results are recorded in the corresponding JSON receipts; no unchanged compile was repeated.

Item (2′), `freshKS_cut`, remains open. Round 273 preserves `ReusedK`, and round 274 preserves a rational sum parameterized by a prefix contribution. The actual `RootSplit.FreshKS produced r c` is `HonestIdeal.KSFailure r c ∧ ¬ RootSplit.Reused produced r`, and `RootSplit.Reused` tests committed roots against `produced r`. The existing generic sum does not identify that `produced` value, the selected run, or the actual coin score with a contribution determined by the selected block and its prior blocks. This round does not establish that identification or a counterexample.

Item (3), `prodNK`, remains open. The targeted KS campaign type is `AspisRR.RoundKS2.Adv := List (Bytes × State) → List (Input × Bool) → Prover`; `camp` invokes it for successive submissions against the shared oracle. Construction of the adapter and proofs of ordered submissions, oracle answers and reads through the cut remain to be done. The distinction between total reads and adversary reads remains required for the intended mass interface. The `NodeSep` premise of `RoundKS9.campaign_sep_bound` is disproved for the pinned node input by `RoundKS9.nodeInput_not_separated`; that separated theorem cannot establish the pinned campaign bound.

The four diagnostic X20 attempts in `RR-LEAN-ROUND275-RECEIPTS.json` exited 1 because of unresolved names in the probe. They do not establish a theorem or a counterexample. The final probe also displayed the definitions quoted above. No new hypotheses were introduced. No background jobs remain.

Remaining in order: identify the actual per-submission FreshKS score as a function of the selected prefix and instantiate the cut theorem; construct `prodNK` and prove its submission, answer and cut-read correspondence; prove the split pointwise and campaign bounds and terminal-arm transport. Landing check exits 0.
