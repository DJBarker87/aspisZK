import F2NightAppendFrontier

/-! The pair index in the same compiler return comes from the extracted
append increment. The wallet tree-capacity bound excludes word wrap. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std Result ProverAspis PTOP.R2L
open aspis_statement.pool_v1
open pair_forest_trace pair_forest_copy_builder incremental_merkle pair_tree_profile pair_terminal
open AspisRefine AspisRefine.Semantic AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open pair_forest_semantic_terminal (SemanticPublic)
open AspisE2E.IdealKeyRecovery AspisE2E.F2CountExt
open AspisE2E.WitnessHardnessN1 (Key)
open AspisR1.PublicByteCodec (Bytes)
open R0P (poseidonPermutation)

attribute [local irreducible] R0P.poseidonPermutation

private theorem append_core_index (index : U64)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (leaf : Array aspis_core.field.M31 8#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (next : IncrementalMerkleTreeV1) (receipt : AppendOneV1)
    (h : append_one_core_v1 index frontier leaf empty = ok (.Ok (next, receipt))) :
    next.next_leaf_index = U64.wrapping_add index 1#u64 := by
  unfold append_one_core_v1 at h
  obtain ⟨capacity, _, h⟩ := I1.bind_returns _ _ _ h
  by_cases hfull : index = capacity
  · simp only [hfull, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [hfull, ↓reduceIte] at h
  obtain ⟨⟨updated, carry, level⟩, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  have hi' : U64.wrapping_add index 1#u64 = i := Result.ok_injective hi
  subst i
  rw [I2.POOL_DEPTH_val30] at h
  by_cases hl : level = 20#usize
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    exact (congrArg IncrementalMerkleTreeV1.next_leaf_index
      (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).1).symm
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r, _, h⟩ := I1.bind_returns _ _ _ h
    cases r with
    | Err e => cases Result.ok_injective h
    | Ok root =>
      obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
      exact (congrArg IncrementalMerkleTreeV1.next_leaf_index
        (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).1).symm

private theorem append_tree_index (tree next : IncrementalMerkleTreeV1) (receipt : AppendOneV1)
    (leaf : Array aspis_core.field.M31 8#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (h : IncrementalMerkleTreeV1.append_one_with_empty_roots tree leaf empty =
      ok (.Ok (next, receipt))) :
    next.next_leaf_index = U64.wrapping_add tree.next_leaf_index 1#u64 := by
  unfold IncrementalMerkleTreeV1.append_one_with_empty_roots at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with vim | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  obtain ⟨hin, hem⟩ := I2.from_parts_inner30 _ _ _ _ _ hr
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  unfold ValidatedIncrementalMerkleTreeV1.append_one at hr
  obtain ⟨r', hr', hr⟩ := I1.bind_returns _ _ _ hr
  rcases r' with ⟨⟨inner, rc⟩⟩ | e
  swap
  · cases Result.ok_injective hr
    simp [core.result.Result.map] at h
  simp only [] at hr
  cases Result.ok_injective hr
  rw [hin, hem] at hr'
  unfold core.result.Result.map at h
  simp only [IncrementalMerkleTreeV1.append_one_with_empty_roots.closure.Insts.CoreOpsFunctionFnOnceTuplePairValidatedIncrementalMerkleTreeV1AppendOneV1PairIncrementalMerkleTreeV1AppendOneV1.call_once,
    ValidatedIncrementalMerkleTreeV1.into_inner, bind_ok] at h
  obtain ⟨mapped, hm, h⟩ := I1.bind_returns _ _ _ h
  have hm' : (inner, rc) = mapped := Result.ok_injective (show ok (inner, rc) = ok mapped from hm)
  cases hm'
  have he := (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).1
  rw [← he]
  exact append_core_index _ _ _ _ _ _ hr'

theorem late_append_index (records : CopyRecords) (snapshot : PoolV1PairLiveSnapshotV1)
    (op : Array aspis_core.field.M31 8#usize) (after : PoolV1PairVerifiedAfterstateV1)
    (h : late_append records snapshot op = ok (.Ok after)) :
    after.next_pair_index = U64.wrapping_add snapshot.next_pair_index 1#u64 := by
  unfold late_append at h
  split at h
  · cases Result.ok_injective h
  obtain ⟨empty, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r', hr', h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r' with source | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases b with ⟨next, receipt⟩ | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨bad, _, h⟩ := I1.bind_returns _ _ _ h
  cases bad
  swap
  · cases Result.ok_injective h
  have hi : next.next_leaf_index = after.next_pair_index :=
    congrArg PoolV1PairVerifiedAfterstateV1.next_pair_index
      (core.result.Result.Ok.inj (Result.ok_injective h))
  rw [← hi]
  rcases r with tree | e
  swap
  · unfold core.result.Result.map_err at hr'
    obtain ⟨_, _, hr'⟩ := I1.bind_returns _ _ _ hr'
    cases Result.ok_injective hr'
  have hs : tree = source := core.result.Result.Ok.inj (Result.ok_injective hr')
  subst tree
  have hs := I2.from_parts_with_empty30 _ _ _ _ _ hr
  rcases a with val | e
  swap
  · unfold core.result.Result.map_err at hb
    obtain ⟨_, _, hb⟩ := I1.bind_returns _ _ _ hb
    cases Result.ok_injective hb
  have hv : val = (next, receipt) := core.result.Result.Ok.inj (Result.ok_injective hb)
  subst val
  have hi := append_tree_index source next receipt op empty ha
  rw [hs] at hi
  exact hi

theorem compile_append_index (payment : I3.Payment32) (compiled : I1.Compilation)
    (hc : I3.CompileReturn32 payment compiled) :
    compiled.public_statement.candidate_afterstate.next_pair_index =
      U64.wrapping_add compiled.public_statement.live_snapshot.next_pair_index 1#u64 := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, h⟩ := hc
    obtain ⟨_, hf, _⟩ := I2.transfer_entry28 p w ctx s compiled h
    obtain ⟨records, op, val, _, _, ha, hcand, hs⟩ := I2.compile_late30 _ _ _ _ _ _ _ compiled hf
    rw [hcand, hs]
    exact late_append_index records s op val ha
  | Withdrawal p =>
    obtain ⟨w, ctx, s, h⟩ := hc
    obtain ⟨_, hf, _⟩ := I2.withdrawal_entry28 p w ctx s compiled h
    obtain ⟨records, op, val, _, _, ha, hcand, hs⟩ := I2.compile_late30 _ _ _ _ _ _ _ compiled hf
    rw [hcand, hs]
    exact late_append_index records s op val ha

theorem compile_append_index_val (payment : I3.Payment32) (compiled : I1.Compilation)
    (hc : I3.CompileReturn32 payment compiled) (hw : G37.WalletBuilt payment) :
    compiled.public_statement.candidate_afterstate.next_pair_index.val =
      compiled.public_statement.live_snapshot.next_pair_index.val + 1 := by
  have hbound : compiled.public_statement.live_snapshot.next_pair_index.val < 2 ^ 20 := by
    cases payment with
    | PrivateTransfer p =>
      obtain ⟨wr, ctx, s, h⟩ := hc
      obtain ⟨_, _, _, hh⟩ := G37.compile_transfer_to_walletHonest20 p wr ctx s compiled h hw
      exact hh.2
    | Withdrawal p =>
      obtain ⟨wr, ctx, s, h⟩ := hc
      obtain ⟨_, _, _, hh⟩ := G37.compile_withdrawal_to_walletHonest20 p wr ctx s compiled h hw
      exact hh.2
  rw [compile_append_index payment compiled hc, U64.wrapping_add_val_eq, Nat.mod_eq_of_lt]
  · rfl
  · simp only [show (1#u64).val = 1 from rfl, UScalar.size_def, UScalarTy.U64_numBits_eq]
    omega

def appendAfterstateWords (inputs : AppendInputs) (result : Digest12 × Option Digest12) :
    Nat × Digest12 × FrontierArray :=
  (inputs.index + 1, result.1, appendFrontierWords inputs result.2)

def typedAfterstateWords (v : SemanticPublic) : Nat × Digest12 × FrontierArray :=
  let after := v.transition.candidate_afterstate
  (after.next_pair_index.val, after.next_root, after.next_frontier)

/-- The same returning delivery fields and live snapshot produce the
compiler's entire candidate afterstate, including the incremented index. -/
theorem buildTypedDelivery20_append_afterstate (H : List U8 → DeliveryDigest)
    (okR okC : Bool) (finishR : SealContext → Option RecipientCipher)
    (finishC : SealContext → Option ChangeCipher) (pool domain : Bytes) (idx : Nat)
    (pk nf : Key) (a : FieldInputs20) (template payment : I3.Payment32)
    (compiled : I1.Compilation)
    (hp : (buildTypedDelivery20 poseidonPermutation H okR okC finishR finishC
      pool domain idx pk nf a template).2 = some payment)
    (hc : I3.CompileReturn32 payment compiled) :
    ∃ f, run poseidonPermutation (buildFields20 pk nf a) = some f ∧
      let v := Compile.semanticView (I3.publicOf32 payment compiled)
      let inputs := typedAppendInputs v
      let result := appendWords (run poseidonPermutation (buildAppend inputs f.change f.recipient))
      appendAfterstateWords inputs result = typedAfterstateWords v := by
  obtain ⟨f, hf, he⟩ := buildTypedDelivery20_append_frontier H okR okC finishR finishC
    pool domain idx pk nf a template payment compiled hp hc
  refine ⟨f, hf, ?_⟩
  dsimp only at he ⊢
  have hi := compile_append_index_val payment compiled hc
    (buildTypedDelivery20_walletBuilt _ H okR okC finishR finishC pool domain idx pk nf a template payment hp)
  have ht := Compile.semantic_transition payment compiled
  unfold appendAfterstateWords typedAfterstateWords
  refine Prod.ext ?_ he
  simp only [typedAppendInputs, ht, hi]

#print axioms late_append_index
#print axioms compile_append_index
#print axioms compile_append_index_val
#print axioms buildTypedDelivery20_append_afterstate

end AspisE2E.F2Night
