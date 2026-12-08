import R2LInhabFinal

noncomputable section
namespace PTOP.R2L.Inhab2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_trace pair_forest_copy_builder
open PTOP.R2L.Inhab
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

/-! ### General Rust standard-library rows (unadopted; zero Aspis symbols) -/

/-- General Rust stdlib row for `core::slice::iter::Iter::all` (`FunsExternal.lean:231`):
a stateless predicate returning `ok (true, f)` on every element of `s` yields `ok (true, it')`. -/
def StdSliceIterAll : Prop :=
  ∀ {T F : Type} (inst : core.ops.function.FnMut F T Bool)
    (s : Slice T) (f : F),
    (∀ x ∈ s.val, inst.call_mut f x = ok (true, f)) →
    ∃ it_out,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
        inst ⟨s, 0⟩ f = ok (true, it_out)

/-- General Rust stdlib row for `core::slice::iter::Iter::any` (`FunsExternal.lean:242`):
a stateless predicate returning `ok (false, f)` on every element of `s` yields `ok (false, it')`. -/
def StdSliceIterAny : Prop :=
  ∀ {T F : Type} (inst : core.ops.function.FnMut F T Bool)
    (s : Slice T) (f : F),
    (∀ x ∈ s.val, inst.call_mut f x = ok (false, f)) →
    ∃ it_out,
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        inst ⟨s, 0⟩ f = ok (false, it_out)

/-- General Rust stdlib row for `core::option::Option::branch` (`FunsExternal.lean:194`):
`branch (some x)` returns `ok (.Continue x)` for every `T` and `x : T`. -/
def StdOptionTryBranch : Prop :=
  ∀ {T : Type} (x : T),
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) =
      ok (core.ops.control_flow.ControlFlow.Continue x)

/-- General Rust stdlib row for `core::array::Array::map` (`FunsExternal.lean:49`):
mapping a pure state-preserving `FnMut` callback `f : T → U` over an array succeeds pointwise. -/
def StdArrayMapPure : Prop :=
  ∀ {T F U : Type} [Inhabited T] [Inhabited U] {n : Usize}
    (inst : core.ops.function.FnMut F T U) (input : Array T n) (state : F)
    (f : T → U),
    (∀ a, inst.call_mut state a = ok (f a, state)) →
    ∃ output : Array U n,
      core.array.Array.map inst input state = ok output ∧
      ∀ i : Nat, i < n.val → output[i]! = f (input[i]!)

/-- General Rust stdlib row for `core::slice::Slice::chunks` (`FunsExternal.lean:264`) and
`core::slice::iter::Chunks::next` (`FunsExternal.lean:254`):
for any non-zero chunk size `sz`, `Slice.chunks s sz` yields an iterator walking `s.val`
in consecutive `sz`-sized chunks until empty. -/
def StdSliceChunks : Prop :=
  ∀ {T : Type} (s : Slice T) (sz : Usize), 0 < sz.val →
    ∃ (rem : core.slice.iter.Chunks T → List T) (it0 : core.slice.iter.Chunks T),
      core.slice.Slice.chunks s sz = ok it0 ∧
      rem it0 = s.val ∧
      ∀ it,
        (rem it = [] → ∃ it',
          core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it =
            ok (none, it')) ∧
        (rem it ≠ [] → ∃ c it',
          core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next it =
            ok (some c, it') ∧
          c.val = (rem it).take sz.val ∧
          rem it' = (rem it).drop sz.val)

/-- Bundle of the 1 adopted + 5 unadopted general Rust stdlib rows (no Aspis functions/closures). -/
structure StdRows2 : Prop where
  platform : I1.PlatformWord64
  iterAll : StdSliceIterAll
  iterAny : StdSliceIterAny
  optBranch : StdOptionTryBranch
  arrayMap : StdArrayMapPure
  sliceChunks : StdSliceChunks

theorem optBranchUnit_of_std (h : StdOptionTryBranch) : StdOptionTryBranchUnit :=
  h ()

/-! ### Proved `Slice.contains` (zero library row needed) -/

theorem m31_lists_eq (xs ys : List aspis_core.field.M31) (hlen : xs.length = ys.length) :
    List.allM (fun xy : aspis_core.field.M31 × aspis_core.field.M31 =>
      (do let b ← core.cmp.PartialEq.ne.default
            aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq xy.1 xy.2
          ok (decide (¬ b = true)))) (xs.zip ys) = ok (decide (xs = ys)) := by
  have hf : ∀ a b : aspis_core.field.M31,
      (do let r ← core.cmp.PartialEq.ne.default
            aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq a b
          ok (decide (¬ r = true))) = ok (decide (a = b)) := by
    intro a b
    by_cases h : a = b
    · subst h
      simp [core.cmp.PartialEq.ne.default,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok]
    · simp [core.cmp.PartialEq.ne.default,
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok, h]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      rw [List.zip_cons_cons, List.allM_cons, hf x y, bind_tc_eq, bind_ok]
      by_cases hxy : x = y
      · subst hxy
        simp only [decide_true, ↓reduceIte, List.cons.injEq, true_and]
        exact ih ys hlen'
      · have hcons : ¬ (x :: xs = y :: ys) := fun h => hxy (List.cons.inj h).1
        simp only [decide_eq_false hxy, Bool.false_eq_true, ↓reduceIte, decide_eq_false hcons]
        rfl

theorem digest_array_eq (a b : Digest) :
    core.array.equality.PartialEqArray.eq
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hlen : a.val.length = b.val.length := by rw [a.property, b.property]
  simp only [Array.length, a.property, b.property, ↓reduceIte,
    core.cmp.PartialEq.ne.trait_default]
  have hml2 := m31_lists_eq a.val b.val hlen
  have hiff : (a.val = b.val) ↔ (a = b) := ⟨Aeneas.Std.Array.ext a b, fun h => by rw [h]⟩
  have hdec : decide (a.val = b.val) = decide (a = b) := by
    by_cases h : a = b
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  rw [← hdec]
  convert hml2 using 1

/-- Proved directly from Aeneas's definition of `core.slice.Slice.contains` (no stdlib row). -/
theorem slice_contains_digest_false (spent : Slice Digest) (nf : Digest)
    (hunspent : nf ∉ spent.val) :
    core.slice.Slice.contains
      (Array.Insts.CoreCmpPartialEqArray 8#usize
        aspis_core.field.M31.Insts.CoreCmpPartialEqM31) spent nf = ok false := by
  unfold core.slice.Slice.contains
  change List.anyM (core.array.equality.PartialEqArray.eq
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 nf) spent.val = ok false
  generalize spent.val = xs at hunspent ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : nf ≠ x := fun h => hunspent (h ▸ List.mem_cons_self)
    have hnotxs : nf ∉ xs := fun h => hunspent (List.mem_cons_of_mem x h)
    rw [List.anyM_cons, digest_array_eq nf x]
    simp only [decide_eq_false hne, bind_tc_eq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ih hnotxs

/-! ### Deriving `pair_trace.digest_canonical` and `StdSliceIterRows` from general stdlib rows -/

theorem digest_canonical_true_of_std (iterAll : StdSliceIterAll) (d : Digest)
    (hd : Compile.DigestTail d 0) :
    pair_trace.digest_canonical d = ok true := by
  have hmem : ∀ x ∈ (Array.to_slice d).val,
      pair_trace.digest_canonical.closure.Insts.CoreOpsFunctionFnMutTupleShared0M31Bool.call_mut
        () x = ok (true, ()) := by
    intro x hx
    have hx' : x ∈ d.val := by rwa [Array.val_to_slice] at hx
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx'
    have hk8 : k < (8#usize).val := by rw [← d.property]; exact hk
    have hlt : d[k]! < aspis_core.field.P := hd k (Nat.zero_le _) hk8
    have hget : d[k]! = x := by
      rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, Option.getD_some]
      exact hxk
    rw [hget] at hlt
    unfold pair_trace.digest_canonical.closure.Insts.CoreOpsFunctionFnMutTupleShared0M31Bool.call_mut
    simp only [decide_eq_true_eq.mpr hlt]
  obtain ⟨it_out, hall⟩ := iterAll
    pair_trace.digest_canonical.closure.Insts.CoreOpsFunctionFnMutTupleShared0M31Bool
    (Array.to_slice d) () hmem
  unfold pair_trace.digest_canonical
  simp only [lift, core.slice.Slice.iter, bind_ok, hall]
  rfl

theorem siblings_any_false_of_std (iterAll : StdSliceIterAll) (iterAny : StdSliceIterAny)
    (sibs : Array Digest 20#usize) (hsibs : Compile.DigestsTail sibs 0) :
    ∃ it it_out,
      core.slice.Slice.iter (Array.to_slice sibs) = ok it ∧
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        pair_trace.validate_common.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayM318Bool
        it () = ok (false, it_out) := by
  have hmem : ∀ d ∈ (Array.to_slice sibs).val,
      pair_trace.validate_common.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayM318Bool.call_mut
        () d = ok (false, ()) := by
    intro d hd_mem
    have hd_mem' : d ∈ sibs.val := by rwa [Array.val_to_slice] at hd_mem
    obtain ⟨k, hk, hdk⟩ := List.mem_iff_getElem.mp hd_mem'
    have hk20 : k < (20#usize).val := by rw [← sibs.property]; exact hk
    have hcanon : Compile.DigestTail (sibs[k]!) 0 := hsibs k (Nat.zero_le _) hk20
    have hget : sibs[k]! = d := by
      rw [Array.getElem!_Nat_eq, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem hk, Option.getD_some]
      exact hdk
    rw [hget] at hcanon
    unfold pair_trace.validate_common.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayM318Bool.call_mut
    rw [digest_canonical_true_of_std iterAll d hcanon, bind_ok]
    rfl
  obtain ⟨it_out, hany⟩ := iterAny
    pair_trace.validate_common.closure.Insts.CoreOpsFunctionFnMutTupleShared0ArrayM318Bool
    (Array.to_slice sibs) () hmem
  exact ⟨⟨Array.to_slice sibs, 0⟩, it_out, rfl, hany⟩

theorem stdSliceIterRows_of_std (iterAll : StdSliceIterAll) (iterAny : StdSliceIterAny) :
    StdSliceIterRows :=
  { contains_false := slice_contains_digest_false,
    digest_canonical_true := digest_canonical_true_of_std iterAll,
    siblings_any_false := siblings_any_false_of_std iterAll iterAny }

/-- Proved unconditionally (the new `pair_forest_copy_builder.digest` is an explicit
8-element array literal): `pair_forest_copy_builder.digest d = ok d`. -/
theorem digest_eq_ok_self (_arrayMap : StdArrayMapPure) (d : Array U32 8#usize) :
    pair_forest_copy_builder.digest d = ok d := by
  unfold pair_forest_copy_builder.digest
  simp only [I2.idx_ok29 d 0#usize (by decide), I2.idx_ok29 d 1#usize (by decide),
    I2.idx_ok29 d 2#usize (by decide), I2.idx_ok29 d 3#usize (by decide),
    I2.idx_ok29 d 4#usize (by decide), I2.idx_ok29 d 5#usize (by decide),
    I2.idx_ok29 d 6#usize (by decide), I2.idx_ok29 d 7#usize (by decide), bind_ok]
  congr 1
  apply Aeneas.Std.Array.ext
  have hlen : d.val.length = 8 := d.property
  apply List.ext_getElem (by simp [Array.make, hlen])
  intro k hk1 hk2
  have hk : k < 8 := by omega
  match k, hk with
  | 0, _ => simp [Array.make, Array.getElem!_Nat_eq, getElem!_pos d.val 0 (by rw [hlen]; decide)]
  | 1, _ => simp [Array.make, Array.getElem!_Nat_eq, getElem!_pos d.val 1 (by rw [hlen]; decide)]
  | 2, _ => simp [Array.make, Array.getElem!_Nat_eq, getElem!_pos d.val 2 (by rw [hlen]; decide)]
  | 3, _ => simp [Array.make, Array.getElem!_Nat_eq, getElem!_pos d.val 3 (by rw [hlen]; decide)]
  | 4, _ => simp [Array.make, Array.getElem!_Nat_eq, getElem!_pos d.val 4 (by rw [hlen]; decide)]
  | 5, _ => simp [Array.make, Array.getElem!_Nat_eq, getElem!_pos d.val 5 (by rw [hlen]; decide)]
  | 6, _ => simp [Array.make, Array.getElem!_Nat_eq, getElem!_pos d.val 6 (by rw [hlen]; decide)]
  | 7, _ => simp [Array.make, Array.getElem!_Nat_eq, getElem!_pos d.val 7 (by rw [hlen]; decide)]

/-! ### Item (1): Pinning `lane_anchor` to `pair_forest_trace.lane_root w.input.pair` -/

theorem transfer_outer_eq_forest_pinned (platform : I1.PlatformWord64)
    (iterAll : StdSliceIterAll) (iterAny : StdSliceIterAny)
    (p : payment_relation.PoolV1PrivateTransferPublicV1)
    (w : PoolV1PairForestPrivateTransferWitnessV1) (ctx : Context) (s : Snapshot)
    (wf : TransferOuterWF p w ctx s) :
    ∃ anchor, pair_forest_trace.lane_root w.input.pair = ok (.Ok anchor) ∧
      Compile.DigestTail anchor 0 ∧
      compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s =
        compile_forest_from_copies w.input w.recipient.value (some w.recipient) w.change
          (transferForestPublic p) anchor s := by
  have iterRows := stdSliceIterRows_of_std iterAll iterAny
  rcases wf.canonical with ⟨hnk, hsalt, _, _, _, _, _, _, hasset, _, hsibs, _, _⟩
  obtain ⟨anchor, hlane, hanc_canon⟩ := lane_root_ok platform w.input.pair wf.leaf_wf hsibs
  have hstmt : payment_relation.validate_pool_v1_private_transfer_public_v1
      { p with anchor_root := anchor } = ok (.Ok ()) :=
    stmt_transfer_ok { p with anchor_root := anchor }
      { pool := wf.pool_nonzero, domain := wf.domain_nonzero,
        sequence := wf.sequence_bound, anchor := hanc_canon,
        nullifier := wf.nullifier_canon, asset := hasset }
      wf.fee_valid wf.recipient_commit_canon wf.change_commit_canon
  have hcomm : pair_trace.validate_common p.pool p.deployment_domain p.anchor_sequence
      anchor p.nullifier p.asset_id w.input.pair
      { ctx with runtime_binding := { ctx.runtime_binding with anchor_root := anchor } } =
      ok (.Ok ()) :=
    validate_common_ok platform iterRows p.pool p.deployment_domain p.anchor_sequence
      anchor p.nullifier p.asset_id w.input.pair
      { ctx with runtime_binding := { ctx.runtime_binding with anchor_root := anchor } }
      { bind_pool := wf.bind_pool, bind_domain := wf.bind_domain, bind_seq := wf.bind_seq,
        bind_anchor := rfl, bind_asset := wf.bind_asset, unspent := wf.unspent,
        nk_canon := hnk, salt_canon := hsalt, sibs_canon := hsibs,
        value_nonzero := wf.input_nonzero, value_bound := wf.input_bound,
        index_bound := wf.index_bound, leaf_wf := wf.leaf_wf,
        selected_spendable := wf.selected_spendable }
  exact ⟨anchor, hlane, hanc_canon, transfer_eq_forest platform p w ctx s anchor
    { canonical := wf.canonical, lane := hlane, statement := hstmt, common := hcomm,
      pool := wf.snap_pool, domain := wf.snap_domain,
      recipient_nonzero := wf.recipient_nonzero, recipient_bound := wf.recipient_bound,
      change_bound := wf.change_bound, conservation := wf.conservation }⟩

theorem withdrawal_outer_eq_forest_pinned (platform : I1.PlatformWord64)
    (iterAll : StdSliceIterAll) (iterAny : StdSliceIterAny)
    (p : payment_relation.PoolV1WithdrawalPublicV1)
    (w : PoolV1PairForestWithdrawalWitnessV1) (ctx : Context) (s : Snapshot)
    (wf : WithdrawalOuterWF p w ctx s) :
    ∃ anchor, pair_forest_trace.lane_root w.input.pair = ok (.Ok anchor) ∧
      Compile.DigestTail anchor 0 ∧
      compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s =
        compile_forest_from_copies w.input p.amount none w.change
          (withdrawalForestPublic p) anchor s := by
  have iterRows := stdSliceIterRows_of_std iterAll iterAny
  rcases wf.canonical with ⟨hnk, hsalt, _, _, _, _, _, _, hasset, _, hsibs, _, _⟩
  obtain ⟨anchor, hlane, hanc_canon⟩ := lane_root_ok platform w.input.pair wf.leaf_wf hsibs
  have hstmt : payment_relation.validate_pool_v1_withdrawal_public_v1
      { p with anchor_root := anchor } = ok (.Ok ()) :=
    stmt_withdrawal_ok { p with anchor_root := anchor }
      { pool := wf.pool_nonzero, domain := wf.domain_nonzero,
        sequence := wf.sequence_bound, anchor := hanc_canon,
        nullifier := wf.nullifier_canon, asset := hasset }
      wf.fee_valid wf.amount_nonzero wf.amount_bound wf.destination_nonzero wf.change_commit_canon
  have hcomm : pair_trace.validate_common p.pool p.deployment_domain p.anchor_sequence
      anchor p.nullifier p.asset_id w.input.pair
      { ctx with runtime_binding := { ctx.runtime_binding with anchor_root := anchor } } =
      ok (.Ok ()) :=
    validate_common_ok platform iterRows p.pool p.deployment_domain p.anchor_sequence
      anchor p.nullifier p.asset_id w.input.pair
      { ctx with runtime_binding := { ctx.runtime_binding with anchor_root := anchor } }
      { bind_pool := wf.bind_pool, bind_domain := wf.bind_domain, bind_seq := wf.bind_seq,
        bind_anchor := rfl, bind_asset := wf.bind_asset, unspent := wf.unspent,
        nk_canon := hnk, salt_canon := hsalt, sibs_canon := hsibs,
        value_nonzero := wf.input_nonzero, value_bound := wf.input_bound,
        index_bound := wf.index_bound, leaf_wf := wf.leaf_wf,
        selected_spendable := wf.selected_spendable }
  exact ⟨anchor, hlane, hanc_canon, withdrawal_eq_forest platform p w ctx s anchor
    { canonical := wf.canonical, lane := hlane, statement := hstmt, common := hcomm,
      pool := wf.snap_pool, domain := wf.snap_domain,
      change_bound := wf.change_bound, conservation := wf.conservation }⟩

#print axioms slice_contains_digest_false
#print axioms digest_canonical_true_of_std
#print axioms siblings_any_false_of_std
#print axioms digest_eq_ok_self
#print axioms transfer_outer_eq_forest_pinned
#print axioms withdrawal_outer_eq_forest_pinned
end PTOP.R2L.Inhab2
end
