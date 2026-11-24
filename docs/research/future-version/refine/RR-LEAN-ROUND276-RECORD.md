Consumer: `Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse`. Terminal-arm target: not proved.

Item (2′) is partial. `AspisRR276Fresh.lean` proves model helper theorems for a fixed `Run`:

- Line 15, `reused_mono (small large : Run → List State) (r : Run) (h : ∀ x, x ∈ small r → x ∈ large r) : RootSplit.Reused small r → RootSplit.Reused large r`.
- Line 22, `freshKS_mono (small large : Run → List State) (r : Run) (c : HonestIdeal.Coins) (h : ∀ x, x ∈ small r → x ∈ large r) : RootSplit.FreshKS large r c → RootSplit.FreshKS small r c`.
- Line 29, `freshKS_score_mono (small large : Run → List State) (r : Run) (h : ∀ x, x ∈ small r → x ∈ large r) : HonestIdeal.coinScore (RootSplit.FreshKS large) r ≤ HonestIdeal.coinScore (RootSplit.FreshKS small) r`.

The hypothesis `h` is the explicit root-inclusion premise of these generic monotonicity helpers; it is not an adversary restriction and has not been established for the concrete cut. The same run appears on both sides, so KSFailure is identical by construction. These statements do not establish the concrete cut/full root inclusion, equality of the submission-specific KSFailure across the cut, the summed cut inequality, or a source refinement.

Item (3) remains open. The intended campaign type, read from the RR-KS branch, is `RoundKS2.Adv := List (Bytes × State) → List (Input × Bool) → Prover`. No adapter or correspondence theorem is claimed. The campaign bound and terminal transport remain open. The real program and any bit figure are out of scope.

The successful X20 compile and its axiom audit, along with diagnostic and failed attempts, are recorded in `RR-LEAN-ROUND276-RECEIPTS.json`. The initial diagnostic failed to launch; the next diagnostic inspected definitions. Two proof attempts failed before the successful source revision. Existing dependencies were reused. No background jobs remain. Landing check exits 0.
