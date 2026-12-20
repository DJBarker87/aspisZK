import F2NightNullifierEntry
import G37WalletLink

/-! Nullifier words of a successful emitted compilation, tied to the
actual input witness of that invocation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.payment_relation
open AspisRefine AspisRefine.G37 AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisE2E.PoseidonBridge (absM31_eq_natCast)
open AspisE2E.F2Fac (Matches typed wordsOf)
open AspisE2E.WitnessHardnessN1 (Key)
open ManySpend.Multi

attribute [local irreducible] R0P.poseidonPermutation

private theorem digest_abstraction (d : Digest12) : absDigestPA d = absDigest d := by
  funext i
  have hi : i.val < d.val.length := by simp
  simp only [absDigestPA, absM31PA, absDigest, arrayAt, absM31_eq_natCast,
    Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

private theorem copy_compiler_nullifier
    (input : PoolV1PairForestInputNoteWitnessV1) (out : U32)
    (rec : Option PoolV1OutputNoteWitnessV1) (chg : PoolV1OutputNoteWitnessV1)
    (pub : ForestPublic) (laneAnchor : Digest12) (s : PoolV1PairLiveSnapshotV1)
    (c : I1.Compilation)
    (hc : compile_forest_from_copies input out rec chg pub laneAnchor s = ok (.Ok c)) :
    absDigestPA pub.nullifier =
      R0P.nullifierHash (absDigestPA input.pair.nullifier_key) (absDigestPA input.pair.salt) := by
  unfold compile_forest_from_copies at hc
  obtain ⟨records, hrecords, hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨selected, _, hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨leaf, _, hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨mismatch, _, hc⟩ := I1.bind_returns _ _ _ hc
  cases mismatch
  swap
  · cases Result.ok_injective hc
  obtain ⟨anchor, _, hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨check, _, hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨mapped, _, hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨branch, hbranch, hc⟩ := I1.bind_returns _ _ _ hc
  rcases mapped with value | err
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch] at hbranch
    subst hbranch
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
  simp [core.result.Result.Insts.CoreOpsTry.branch] at hbranch
  subst hbranch
  obtain ⟨badAnchor, _, hc⟩ := I1.bind_returns _ _ _ hc
  cases badAnchor
  swap
  · cases Result.ok_injective hc
  obtain ⟨root, _, hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨badRoot, _, hc⟩ := I1.bind_returns _ _ _ hc
  cases badRoot
  swap
  · cases Result.ok_injective hc
  obtain ⟨nf, hnf, hc⟩ := I1.bind_returns _ _ _ hc
  obtain ⟨badNullifier, hbad, hc⟩ := I1.bind_returns _ _ _ hc
  cases badNullifier
  swap
  · cases Result.ok_injective hc
  have he := array8_ne_false_eq nf pub.nullifier hbad
  unfold CopyRecords.nullifier at hnf
  obtain ⟨raw, hraw, hd⟩ := I1.bind_returns _ _ _ hnf
  have heRaw : raw = pub.nullifier := (I2.digest_eq27 raw nf hd).symm.trans he
  have hh := (note_digest_r_nullifier_abs records.w records.p raw hraw).2
  rw [heRaw] at hh
  unfold CopyRecords.new at hrecords
  obtain ⟨⟨rw, rp⟩, hmake, hend⟩ := I1.bind_returns _ _ _ hrecords
  have hr := Result.ok_injective hend
  cases hr
  obtain ⟨_, _, _, hk, hs, _⟩ := records_facts input out rec chg s pub.asset rw rp hmake
  rw [hk, hs] at hh
  exact hh

/-- Refine the existential compiler return by exposing the input pair actually
passed to the successful invocation. The other arguments remain existential. -/
def CompiledFromInput (payment : I3.Payment32) (compiled : I1.Compilation)
    (input : PoolV1PairForestInputNoteWitnessV1) : Prop :=
  match payment with
  | .PrivateTransfer p => ∃ (w : PoolV1PairForestPrivateTransferWitnessV1)
      (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1),
      w.input = input ∧
      compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok compiled)
  | .Withdrawal p => ∃ (w : PoolV1PairForestWithdrawalWitnessV1)
      (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1),
      w.input = input ∧
      compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok compiled)

theorem compileReturn32_input (payment : I3.Payment32) (compiled : I1.Compilation) :
    I3.CompileReturn32 payment compiled ↔ ∃ input, CompiledFromInput payment compiled input := by
  cases payment
  all_goals
    simp only [I3.CompileReturn32, CompiledFromInput]
    constructor
    · rintro ⟨w, ctx, s, h⟩
      exact ⟨w.input, w, ctx, s, rfl, h⟩
    · rintro ⟨_, w, ctx, s, _, h⟩
      exact ⟨w, ctx, s, h⟩

private theorem canonical_words (nf : Digest12)
    (hc : ∀ x ∈ nf.val, CanonM31 x) : CanonicalWords11 nf :=
  fun x hx => hc x hx

theorem compiler_nullifier_words (payment : I3.Payment32) (compiled : I1.Compilation)
    (input : PoolV1PairForestInputNoteWitnessV1) (h : CompiledFromInput payment compiled input) :
    (Compile.semanticView (I3.publicOf32 payment compiled)).nullifier =
      wordsOf (R0P.nullifierHash (absDigestPA input.pair.nullifier_key) (absDigestPA input.pair.salt)) := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, rfl, hc⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hcan, _, _, _, _, _, lane, hcopy⟩ :=
      compile_transfer_checks p w ctx s compiled hc
    have hw := copy_compiler_nullifier _ _ _ _ _ lane s compiled hcopy
    change absDigestPA p.nullifier = _ at hw
    change p.nullifier = _
    rw [← hw, digest_abstraction, wordsOf_absDigest _ (canonical_words _ hcan)]
  | Withdrawal p =>
    obtain ⟨w, ctx, s, rfl, hc⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcan, _, _, _, _, lane, hcopy⟩ :=
      compile_withdrawal_checks p w ctx s compiled hc
    have hw := copy_compiler_nullifier _ _ _ _ _ lane s compiled hcopy
    change absDigestPA p.nullifier = _ at hw
    change p.nullifier = _
    rw [← hw, digest_abstraction, wordsOf_absDigest _ (canonical_words _ hcan)]

theorem compiledInput_matches (c : CompiledPayment) (input : PoolV1PairForestInputNoteWitnessV1)
    (h : CompiledFromInput c.payment c.compiled input)
    (nk : Key) (salts : List Key) (i : Nat)
    (hk : absDigestPA input.pair.nullifier_key = nk) (hs : salts[i]? = some (absDigestPA input.pair.salt)) :
    Matches salts nk (typed c) (some i) := by
  refine ⟨_, hs, ?_⟩
  rw [← hk]
  exact compiler_nullifier_words c.payment c.compiled input h

#print axioms compileReturn32_input
#print axioms compiler_nullifier_words
#print axioms compiledInput_matches

end AspisE2E.F2Night
