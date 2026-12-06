# Round 25 premises

Every hypothesis of the two top results and its status. No hypothesis carries a conclusion; no new axiom, behaviour row, SDK observation or platform-width assumption is introduced.

## `relative_whole_and_consistent25` (AspisWithdrawJointWitness25.lean:40)

| Hypothesis | Status |
|---|---|
| `fixed : Fixed10` (eleven rows: key equality, key bytes, account meta, slice-array equality and inequality, is-ok-and, result-to-option, deposit helper, as-ref, program-address find, chunks) | adopted rows, unchanged from rounds 22 and 24 |
| `total : PubkeyBytesTotality14` | adopted (owner decision 19 November, item 12) |
| `candidateC : poolOptionU64Eq18` | adopted (owner decision 19 November, item 14) |
| `thenRow : poolThenSomeUsize24` | **candidate row E, not adopted**: "Turning a true/false value into an optional value never fails." The only premise of this theorem that no owner decision covers |
| `different`, `verifierPool`, `verifierToken`, `unique`, `systemKey`, `tokenKey`, `guards`, `handles` | stated domain conditions on the 17-account tuple (distinct keys, injective guards and data handles under the item-13 occurrence contract) |
| `delay`, `hdelay : delay ≠ 0` | domain condition, necessary and sufficient for the registry image to decode (POOL-HASH `registry_images_largest_domain4`); the witness holds for every nonzero delay |
| inner: nonzero bytes list, `hints.next_page = 0` | stated domain conditions (as round 22) |
| inner: `PoolBorrowCarried`, `poolAccountInfoClone`, `Obs22 ...` | primitive observation boundary and adopted rows; `ObsConsistent21` and `AllocationConsistent22` are proved before `Obs22` is assumed |

Removed relative to round 24: the hypothesis `closed : Closed22c` (thirteen computation targets) and the conjunct `LegacyRegistryMode24`.

## `withdraw_layer1_25` (AspisWithdrawLayer1Statement25.lean:82)

`poolThenSomeUsize24` (candidate row E) and `WithdrawAntecedent18` for the same execution. Nothing else. The registry result `poolResultOk` used in the V2 branch is the seventh component of `Fixed10`, inside the antecedent.

## Closed22c targets and their discharge

| Target group | Discharge |
|---|---|
| `ClosedLoad19` (request bound, hint split, checkpoint codec, invariant frontier) | `closed_groups25` from POOL-HASH `proved_targets_withdraw4`; the slice-array inequality row inside is `Fixed10` |
| `ClosedMarker21` | same |
| `ClosedValues22c` (result validation, next lane, authenticated lane, result encoding, terminal codec) | same; result validation and next lane under the adopted `poolOptionU64Eq18`, terminal codec under `poolSliceArrayNe` |
| `WithdrawalWireTagGoal22` | same |
| `RegistryImagesGoal21` (false at delay zero) | not used; replaced by `registry_images_largest_domain4` at a nonzero delay, giving both images, with `registry_auth25` and `complete_observed25` taking the delay-parameterised value |
