import AspisHonestCopyHelperG

/-! The wallet's honest premise (owner decision, 1 December 2026).

Completeness is stated for what the user chooses: the amount, the recipient and the fee. The
wallet chooses the note salts and resamples whenever a commitment's sentinel limb (limb 7) is
zero; pool and deployment domain are fixed nonzero deployment constants; recipient amounts are
positive. `WalletHonest x w` is `Rspend x w` plus exactly the refusals the wallet and the trace
compiler apply on the wallet's path, as the Rust states them (sources at
codex/demo-relayer-20261201 ca8ecf2f3c4, paths below `crates/`):

* input value nonzero: `aspis-wallet/src/spend.rs:35` (transfer) and `:62` (withdrawal),
  `positive_value(witness.input.pair.value)` (`notes.rs:11-17`: `value == 0 || value >=
  VALUE_LIMIT` refused); `aspis-statement/src/pool_v1/pair_trace.rs:508` (`validate_common`,
  `input.value == 0`), which the forest compiler calls (`pair_forest_trace.rs:648`, `:700`).
* transfer recipient value nonzero: `spend.rs:36` `positive_value(witness.recipient.value)`;
  `pair_forest_trace.rs:661` `witness.recipient.value == 0` gives `Conservation`.
* recipient commitment limb 7 nonzero: `spend.rs:38` `accepted_commitment(recipient_commitment)`
  (`notes.rs:50-52`: `commitment[7] != M31(0)`).
* change commitment limb 7 nonzero: `spend.rs:39` (transfer), `spend.rs:65` (withdrawal);
  for a transfer also `pair_tree_profile.rs:213-224` `two_outputs(recipient, change)`
  (`OccupiedSentinelZero` when the second commitment's lane `POOL_V1_PAIR_SECOND_SENTINEL_LANE`
  = 7 is zero), called at `pair_forest_trace.rs:331-333`.
* pool and deployment domain not all zero: `payment_relation.rs:193-195` (`validate_common`,
  `ZeroRequiredBinding`).
* withdrawal destination not all zero: `payment_relation.rs:261-262` (`InvalidDestination`).

Not added, because `Rspend` already contains them: the withdrawal amount refusal
(`spend.rs:64`, `payment_relation.rs:258`; `PublicOptionShape.canonical` has
`withdrawalAmount ≠ some 0`, see `withdrawal_amount_pos`), the value bounds `< VALUE_LIMIT = 2^30`
(`Fin (2^30)` in the witness) and the fee rule (`payment_relation.rs:234`, `feeCanonical`).

Not added, because it is not on the wallet's path: `pair_trace.rs:684-685` and `:786` refuse a
zero CHANGE value, but they are in `build_transfer_inner`/`build_withdrawal_inner`, reached only
from the non-forest `compile_pool_v1_pair_*_merged_c1_v1`; the wallet calls only the forest
compilers (`spend.rs:42`, `:67`), which do not refuse a zero change, and `notes.rs:19-22`
(`change_value`) states that change may be zero.

Salts. The limb-7 clauses are the only ones that depend on the salts. The wallet draws each
output salt in `notes.rs:187-192` (`salt_with`): it samples a fresh digest and returns the first
one whose commitment passes `accepted_commitment`. `salt_loop_accepts` models that loop over any
sample stream: whatever it returns satisfies the clause, so a wallet-built statement always
meets it, and the loop returns exactly when some sample is accepted.

The constructive part, that for every user choice there is a salt with limb 7 nonzero
(`SentinelSalt`), is NOT proved here, for this reason: limb 7 is lane 7 of the concrete
Poseidon2 permutation (R0P.Poseidon, explicit round constants) applied after absorbing the salt.
No structural fact in the model implies that this lane is not identically zero on the p^8 salts
of one (owner, value, asset): the model asserts no bijectivity of the permutation (R0P.Poseidon:
"No bijectivity over arbitrary K is asserted"), and even bijectivity would not suffice, since p^8
inputs fit inside the p^15-element hyperplane {lane 7 = 0}. Evaluating the permutation per user
choice is impossible over 2^(31*10) choices. It is a property of the concrete hash, kept here as
the named predicate `SentinelSalt`; it enters only satisfiability (that the wallet's loop
terminates), never the completeness conclusion. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestWallet
open R0P AspisR1 AspisRefine.HonestCopyHelper
abbrev M31 := HonestSpend.M31
attribute [local instance] Classical.propDecidable

/-- 32 zero bytes, the Rust `[0u8; 32]`. -/
def zero32 : List (Fin 256) := List.replicate 32 0

/-- The wallet's honest premise: the relation plus the wallet-path refusals (sources above). -/
def WalletHonest (x : Public M31) (w : SpendRelation.Wspend) : Prop :=
  SpendRelation.Rspend x w ∧
  -- spend.rs:35, :62 positive_value(input); pair_trace.rs:508 input.value == 0
  0 < w.inputValue.val ∧
  -- spend.rs:36 positive_value(recipient.value); pair_forest_trace.rs:661 recipient.value == 0
  (x.variant = .privateTransfer → 0 < w.outputValue.val) ∧
  -- spend.rs:38 accepted_commitment(recipient_commitment), notes.rs:50-52
  (∀ r, x.recipient = some r → r 7 ≠ 0) ∧
  -- spend.rs:39, :65 accepted_commitment(change_commitment); pair_tree_profile.rs:220-222
  x.change 7 ≠ 0 ∧
  -- payment_relation.rs:193-195 ZeroRequiredBinding
  x.pool ≠ zero32 ∧ x.deploymentDomain ≠ zero32 ∧
  -- payment_relation.rs:261-262 InvalidDestination
  (∀ d, x.destination = some d → d ≠ zero32)

theorem rspend_of {x : Public M31} {w : SpendRelation.Wspend} (h : WalletHonest x w) :
    SpendRelation.Rspend x w := h.1

/-- spend.rs:64 / payment_relation.rs:258 need no clause: `Rspend` already forces a positive
withdrawal amount. -/
theorem withdrawal_amount_pos (x : Public M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .withdrawal) : 0 < w.outputValue.val :=
  HonestSpend.output_pos_of x w h hv

/-- The audit's first witness: the explicit fee-0 inhabitant of `Rspend` has an all-zero pool,
which `payment_relation.rs:193` refuses. So `WalletHonest` is strictly stronger than `Rspend`. -/
theorem explicit_spend_not_wallet :
    ¬ WalletHonest (HonestSpend.statement HonestSpend.explicitData)
      (HonestSpend.witness HonestSpend.explicitData) := by
  intro h
  exact h.2.2.2.2.2.1 rfl

/-! ### Salts -/

/-- For one (owner, value, asset), some salt gives a commitment with limb 7 nonzero. -/
def SentinelSalt (owner : Digest M31) (value asset : M31) : Prop :=
  ∃ salt : Digest M31, noteCommitment owner value asset salt 7 ≠ 0

/-- `notes.rs:187-192` `salt_with` over a sample stream: the index of the first accepted salt. -/
def acceptedAt (owner : Digest M31) (value asset : M31) (samples : Nat → Digest M31) (n : Nat) :
    Prop :=
  noteCommitment owner value asset (samples n) 7 ≠ 0

/-- The loop returns (some index) exactly when some sample is accepted, and the salt it returns,
the first accepted sample, satisfies the limb-7 clause. -/
theorem salt_loop_accepts (owner : Digest M31) (value asset : M31) (samples : Nat → Digest M31)
    (hstop : ∃ n, acceptedAt owner value asset samples n) :
    noteCommitment owner value asset (samples (Nat.find hstop)) 7 ≠ 0 ∧
      ∀ m < Nat.find hstop, noteCommitment owner value asset (samples m) 7 = 0 := by
  classical
  refine ⟨Nat.find_spec hstop, fun m hm => ?_⟩
  have := Nat.find_min hstop hm
  unfold acceptedAt at this
  exact not_not.mp this

/-- If the loop ever returns, `SentinelSalt` holds; conversely `SentinelSalt` is exactly the
statement that an accepting sample exists for some stream (the constant stream at that salt). -/
theorem sentinel_iff_stream (owner : Digest M31) (value asset : M31) :
    SentinelSalt owner value asset ↔
      ∃ samples : Nat → Digest M31, ∃ n, acceptedAt owner value asset samples n := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨fun _ => s, 0, hs⟩
  · rintro ⟨samples, n, hn⟩
    exact ⟨samples n, hn⟩

/-! ### Withdrawals under the wallet premise -/

/-- Round 8's `production_balance_general` under `WalletHonest`: it follows because
`WalletHonest` implies `Rspend`. Only `OffPole` is added. -/
theorem production_balance_wallet (x : Public M31) (w : SpendRelation.Wspend)
    (h : WalletHonest x w) (hv : x.variant = .withdrawal)
    (lam chi : M31) (pad : Fin 1024 → M31)
    (hpole : OffPole lam chi (traceOf x w h.1 hv)) :
    ProductionHolds x lam chi (withHelper x lam chi pad (traceOf x w h.1 hv)) ∧
      CopyLinkBalance x (withHelper x lam chi pad (traceOf x w h.1 hv)) :=
  production_balance_general x w h.1 hv lam chi pad hpole

#print axioms rspend_of
#print axioms withdrawal_amount_pos
#print axioms explicit_spend_not_wallet
#print axioms salt_loop_accepts
#print axioms sentinel_iff_stream
#print axioms production_balance_wallet
end AspisRefine.HonestWallet
