# RR-KS round 14: parameterized campaign model, partial

Proved: the model's node address is parameterized through its merged multiproof,
decision and shared-oracle campaign, and the old-address instance equals the
existing model. The 0xFF nodeC address is separated in the decoder. Open: the
weight and soundness proof for the new model, its D4 bound and figures, and the
client merged-level call-site refinement. This advances the D4 campaign theorem
obligation; it does not establish it.

The item-29 reference is the client union emission of extraction 6e52deafce8
from source c88da9f6fbd. The lexical call-graph record c00a8de6d66 is not a Lean
proof. This emission is not a pin of record: fixtures and devnet deployment are
owed. The measured public lengths are 1520 and 1524. The real program and any
bit figure are out of scope.

All the following are model theorems with no hypotheses beyond their explicitly
quantified arguments. They assert no source-to-model refinement:

- `AspisRRKS14Model.lean:36`: `level_old : ∀ fuel live nodes, level oldNode fuel live nodes = runLevel fuel live nodes`.
- `AspisRRKS14Model.lean:56`: `levels_old : ∀ h live nodes, levels oldNode h live nodes = runLevels h live nodes`.
- `AspisRRKS14Model.lean:63`: `separated_nodeC : NodeTagSeparated (nodeC 0xFF)`. This reuses round 9's separation theorem; it is not a proof about a call site.
- `AspisRRKS14Decision.lean:50`: `inPlace_old : ∀ n root live nodes, inPlace oldNode n root live nodes = verifyInPlaceB n root live nodes`.
- `AspisRRKS14Decision.lean:55`: `tail_old : ∀ n cap start p kind live, tail oldNode n cap start p kind live = tailB n cap start p kind live`.
- `AspisRRKS14Decision.lean:59`: `merged_old : ∀ p q kind, merged oldNode p q kind = verifyMerged p q kind`.
- `AspisRRKS14Decision.lean:64`: `mergedAll_old : ∀ p q, mergedAll oldNode p q = verifyMergedAll p q`.
- `AspisRRKS14Decision.lean:76`: `decision_old : decision oldNode = dV_aspisR33`.
- `AspisRRKS14Decision.lean:84`: `campaign_old : ∀ D A k, campaign oldNode D A k = campaignWin D dV_aspisR33 A k`.

`separatedNode` instantiates the parameter with nodeC, and `campaign` retains the
existing unrestricted adversary and shared-oracle experiment. The old-instance
equality does not transport the security proof to the new address. The next
step is to establish the parameterized read-shape, weight and soundness lemmas,
then derive the numerical campaign result before addressing the client call
site. The prior `campaign_D4_sep` cannot supply this result: its NodeSep premise
is false for its old-address model.

The two focused X20 compiles and their axiom audits are in
`RR-KS-ROUND14-RECEIPTS.json`; prior objects were reused. Landing check exits 0.
Status: target not yet established.
