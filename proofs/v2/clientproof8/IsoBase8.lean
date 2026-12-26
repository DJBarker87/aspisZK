import IsoPrims
import SecretPair7
import HonestPremises8

noncomputable section
namespace V2.ClientProof.Iso8
open Aeneas Aeneas.Std Result
open V2.ClientProof V2.ClientProof.Iso

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

universe u v w z u1 u2

/-! ## Zero CrossTypeParametricity: All Pure Core Externals Discharged Directly

Compared to `IsoBase7`:
- `CrossTypeParametricity` is deleted completely.
- `core.result.Result.is_err` is defined by pattern matching in `AspisV2/FunsExternal.lean`,
  making `rel_result_is_err` an unconditional zero-axiom lemma.
- `core.num.U8.reverse_bits` and `core.num.U32.reverse_bits` are defined at the bit level
  in `AspisV2Prover/FunsExternal.lean`, making `rel_u8_reverse_bits` and
  `rel_u32_reverse_bits` unconditional zero-axiom lemmas (and proving `BitReversalTotal`).
- `alloc.vec.Vec.try_reserve_exact` at the only two distinct crate-local element types
  (`Point<M31>` and `PoolV1PairCopyRowLinkV1`) is moved into `HonestDeviceAllocations8`
  (`TryReserveAllocations`) with exact element types and bounded sizes. -/

/-! ## Discharged Concrete Stdlib Lemmas (zero external axioms) -/

/-- `core::mem::drop` is concretely `fun _ => ok ()` in `AspisV2.FunsExternal`. -/
theorem drop_transparent_proved : V2.ClientProof.Interval.Split.DropTransparent :=
  fun _ _ => rfl

theorem rel_drop_proved (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop) (x1 : T1) (x2 : T2) (_ : RT x1 x2) :
    RelResult Eq (AspisV2Client.core.mem.drop x1) (_root_.core.mem.drop x2) :=
  relResult_ok rfl

/-- Parametricity of `core::result::Result::is_err` proved directly from its
faithful pattern-matching definition in `AspisV2/FunsExternal.lean` (zero external axioms). -/
theorem rel_result_is_err (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (E1 : Type w) (E2 : Type z) (RE : E1 → E2 → Prop)
    (r1 : core.result.Result T1 E1) (r2 : core.result.Result T2 E2)
    (hr : RelCoreResult RT RE r1 r2) :
    RelResult Eq
      (AspisV2Client.core.result.Result.is_err r1)
      (_root_.core.result.Result.is_err r2) := by
  cases r1 <;> cases r2
  · exact relResult_ok rfl
  · exact False.elim hr
  · exact False.elim hr
  · exact relResult_ok rfl

theorem rel_option_branch (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (o1 : Option T1) (o2 : Option T2) (ho : RelOption RT o1 o2) :
    RelResult (RelCoreCF (RelOption Eq) RT)
      (AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitTry.branch o1)
      (_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch o2) := by
  cases o1 with
  | none =>
    cases o2 with
    | some _ => cases ho
    | none =>
      simp only [AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        _root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok]
      exact relResult_ok (by simp [RelCoreCF, RelOption])
  | some a1 =>
    cases o2 with
    | none => cases ho
    | some a2 =>
      simp only [AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        _root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok]
      exact relResult_ok ho

theorem rel_option_from_residual (T1 T2 : Type) (RT : T1 → T2 → Prop)
    (r1 r2 : Option Never) (hr : RelOption Eq r1 r2) :
    RelResult (RelOption RT)
      (AspisV2Client.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T1 r1)
      (_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T2 r2) := by
  cases r1 with
  | some x => cases x
  | none =>
    cases r2 with
    | some x => cases x
    | none =>
      have hfrom : ∀ (T : Type),
          _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T none = ok none := fun T => by
        simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
          core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      change RelResult (RelOption RT)
        (_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T1 none)
        (_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T2 none)
      rw [hfrom T1, hfrom T2]
      exact relResult_ok trivial

private theorem relList_anyM {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop}
    {f1 : A1 → Std.Result Bool} {f2 : A2 → Std.Result Bool}
    (hf : ∀ a1 a2, R a1 a2 → RelResult Eq (f1 a1) (f2 a2)) :
    ∀ {l1 l2}, List.Forall₂ R l1 l2 → RelResult Eq (l1.anyM f1) (l2.anyM f2)
  | [], [], .nil => relResult_ok rfl
  | a1 :: l1, a2 :: l2, .cons h tl => by
    simp only [List.anyM]
    apply relResult_bind (hf a1 a2 h)
    intro b1 b2 hb; subst hb
    cases b1
    · exact relList_anyM hf tl
    · exact relResult_ok rfl

theorem rel_slice_ne_array (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (U1 : Type w) (U2 : Type z) (RU : U1 → U2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (e1 : core.cmp.PartialEq T1 U1) (e2 : core.cmp.PartialEq T2 U2) (he : RelPartialEq RT RU e1 e2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2)
    (a1 : Std.Array U1 n1) (a2 : Std.Array U2 n2) (ha : RelArray RU a1 a2) :
    RelResult Eq
      (AspisV2Client.Slice.Insts.CoreCmpPartialEqArray.ne (N := n1) e1 s1 a1)
      (_root_.Slice.Insts.CoreCmpPartialEqArray.ne (N := n2) e2 s2 a2) := by
  subst hn
  change RelResult Eq
    (core.slice.cmp.PartialEqSlice.ne e1 s1 a1.to_slice)
    (core.slice.cmp.PartialEqSlice.ne e2 s2 a2.to_slice)
  unfold core.slice.cmp.PartialEqSlice.ne
  have ha' : RelSlice RU a1.to_slice a2.to_slice := by
    show List.Forall₂ RU a1.to_slice.val a2.to_slice.val
    rw [array_val_to_slice, array_val_to_slice]; exact ha
  have hl1 : s1.length = s2.length := hs.length_eq
  have hl2 : a1.to_slice.length = a2.to_slice.length := ha'.length_eq
  apply rel_ite _ (by rw [hl1, hl2])
  · apply relList_anyM _ (relList_zip hs ha')
    intro p1 p2 hp
    exact he.2 p1.1 p2.1 hp.1 p1.2 p2.2 hp.2
  · exact relResult_ok rfl

private theorem relList_ofFn {A1 : Type u} {A2 : Type v} {R : A1 → A2 → Prop} :
    ∀ {n : Nat} (f1 : Fin n → A1) (f2 : Fin n → A2),
      (∀ i, R (f1 i) (f2 i)) → List.Forall₂ R (List.ofFn f1) (List.ofFn f2)
  | 0, _, _, _ => by simp
  | n + 1, f1, f2, hf => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (hf 0) (relList_ofFn (fun i => f1 i.succ) (fun i => f2 i.succ) (fun i => hf i.succ))

theorem rel_slice_as_chunks (T1 : Type u) (T2 : Type v) (RT : T1 → T2 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2)
    (s1 : Slice T1) (s2 : Slice T2) (hs : RelSlice RT s1 s2) :
    RelResult (RelProd (RelSlice (RelArray RT)) (RelSlice RT))
      (AspisV2Client.core.slice.Slice.as_chunks n1 s1)
      (_root_.core.slice.Slice.as_chunks n2 s2) := by
  subst hn
  change RelResult (RelProd (RelSlice (RelArray RT)) (RelSlice RT))
    (if n1.val = 0 then fail .panic else ok (_root_.verifierChunks s1 n1))
    (if n1.val = 0 then fail .panic else ok (_root_.verifierChunks s2 n1))
  by_cases hz : n1.val = 0
  · simp [hz, RelResult, Result.fail, Result.match.vis]
  · simp only [hz, ↓reduceIte]
    apply relResult_ok
    have hlen : s1.val.length = s2.val.length := hs.length_eq
    unfold _root_.verifierChunks
    constructor
    · show List.Forall₂ (RelArray RT) (Slice.from _ _).val (Slice.from _ _).val
      simp only [slice_val_from]
      have hof : ∀ {k1 k2 : Nat} (hk : k1 = k2)
          (f1 : Fin k1 → Std.Array T1 n1) (f2 : Fin k2 → Std.Array T2 n1),
          (∀ (i : Nat) (h1 : i < k1) (h2 : i < k2), RelArray RT (f1 ⟨i, h1⟩) (f2 ⟨i, h2⟩)) →
          List.Forall₂ (RelArray RT) (List.ofFn f1) (List.ofFn f2) := by
        intro k1 k2 hk f1 f2 hf; subst hk
        exact relList_ofFn f1 f2 (fun i => hf i.val i.isLt i.isLt)
      apply hof (by rw [hlen])
      intro i _ _
      show List.Forall₂ RT (Array.make _ _ _).val (Array.make _ _ _).val
      simp only [Array.make, array_val_from]
      exact relList_take (relList_drop hs (i * n1.val)) n1.val
    · show List.Forall₂ RT (Slice.from _ _).val (Slice.from _ _).val
      simp only [slice_val_from, hlen]
      exact relList_drop hs (s2.val.length / n1.val * n1.val)

/-! ## Discharged Monomorphic & Equality-Extraction Helpers (zero external axioms) -/

theorem rel_u32_reverse_bits (x1 x2 : U32) (h : x1 = x2) :
    RelResult Eq (AspisV2Client.core.num.U32.reverse_bits x1) (_root_.core.num.U32.reverse_bits x2) := by
  subst h; exact relResult_ok rfl

theorem rel_u8_reverse_bits (x1 x2 : U8) (h : x1 = x2) :
    RelResult Eq (AspisV2Client.core.num.U8.reverse_bits x1) (_root_.core.num.U8.reverse_bits x2) := by
  subst h; exact relResult_ok rfl

theorem eq_of_relVec_sub {A : Type u} {R : A → A → Prop} (hr : ∀ x y, R x y → x = y)
    {v1 v2 : alloc.vec.Vec A} (h : RelVec R v1 v2) : v1 = v2 := by
  apply (relVec_eq_iff v1 v2).mp
  exact h.imp hr

theorem eq_of_relRange_sub {A : Type u} {R : A → A → Prop} (hr : ∀ x y, R x y → x = y)
    {r1 r2 : core.ops.range.Range A} (h : RelRange R r1 r2) : r1 = r2 := by
  cases r1; cases r2
  have h1 := hr _ _ h.1
  have h2 := hr _ _ h.2
  subst h1; subst h2; rfl

/-! ## Dictionary Equalities for Unified Identical-Type Externals -/

theorem m31_debug_eq :
    AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug =
    AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug := rfl

theorem partial_bit_cell_eq :
    AspisV2Client.aspis_statement.pool_v1.fee_conservation.partial_bit_cell =
    AspisV2Prover.aspis_statement.pool_v1.fee_conservation.partial_bit_cell := by
  funext base bit
  unfold AspisV2Client.aspis_statement.pool_v1.fee_conservation.partial_bit_cell
    AspisV2Prover.aspis_statement.pool_v1.fee_conservation.partial_bit_cell
  rfl

theorem is_partial_bit_cell_fnMut_eq :
    AspisV2Client.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool =
    AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool := by
  have hmut :
      AspisV2Client.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut =
      AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut := by
    funext c i
    unfold AspisV2Client.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
      AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBool.call_mut
    rw [partial_bit_cell_eq]
    rfl
  have honce :
      AspisV2Client.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once =
      AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once := by
    funext c i
    unfold AspisV2Client.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
      AspisV2Prover.aspis_statement.pool_v1.fee_conservation.is_partial_bit_cell.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
    rw [hmut]
    rfl
  show core.ops.function.FnMut.mk
    (core.ops.function.FnOnce.mk _) _ =
    core.ops.function.FnMut.mk
    (core.ops.function.FnOnce.mk _) _
  rw [honce, hmut]

theorem array_u8_ord_eq :
    AspisV2Client.Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8 =
    AspisV2Prover.Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8 := by
  rfl

theorem pair_array_u8_ord_eq :
    AspisV2Client.Pair.Insts.CoreCmpOrd
      (AspisV2Client.Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)
      (AspisV2Client.Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8) =
    AspisV2Prover.Pair.Insts.CoreCmpOrd
      (AspisV2Prover.Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8)
      (AspisV2Prover.Array.Insts.CoreCmpOrd 32#usize core.cmp.OrdU8) := by
  rfl

theorem rel_box_slice_array_m31_debug :
    RelDebug (RelSlice (RelArray Eq))
      (AspisV2Client.Box.Insts.CoreFmtDebug alloc.alloc.Global
        (AspisV2Client.Slice.Insts.CoreFmtDebug (Std.Array.Insts.CoreFmtDebug 1024#usize
          AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug)))
      (AspisV2Prover.Box.Insts.CoreFmtDebug alloc.alloc.Global
        (AspisV2Prover.Slice.Insts.CoreFmtDebug (Std.Array.Insts.CoreFmtDebug 1024#usize
          AspisV2Prover.aspis_core.field.M31.Insts.CoreFmtDebug))) := by
  intro s1 s2 hs f1 f2 hf
  have heq : s1 = s2 := eq_of_relSlice_sub (fun _ _ h => (relArray_eq_iff _ _).mp h) hs
  subst heq; subst hf
  exact relResult_refl (relProd_refl (relCoreResult_refl (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)) _

theorem rel_vec_into_boxed_slice_array_m31
    (v1 v2 : alloc.vec.Vec (Std.Array AspisV2Client.aspis_core.field.M31 1024#usize))
    (hv : RelVec (RelArray Eq) v1 v2) :
    RelResult (RelSlice (RelArray Eq))
      (AspisV2Client.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v1)
      (_root_.alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v2) := by
  have heq : v1 = v2 := eq_of_relVec_sub (fun _ _ h => (relArray_eq_iff _ _).mp h) hv
  subst heq
  exact relResult_refl (relSlice_refl (relArray_refl fun _ => rfl)) _

theorem rel_box_array_try_from_array_m31
    (s1 s2 : Slice (Std.Array AspisV2Client.aspis_core.field.M31 1024#usize))
    (hs : RelSlice (RelArray Eq) s1 s2) :
    RelResult (RelCoreResult (RelArray (RelArray Eq)) (RelSlice (RelArray Eq)))
      (AspisV2Client.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 27#usize s1)
      (_root_.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 27#usize s2) := by
  have heq : s1 = s2 := eq_of_relSlice_sub (fun _ _ h => (relArray_eq_iff _ _).mp h) hs
  subst heq
  exact relResult_refl (relCoreResult_refl
    (relArray_refl (relArray_refl fun _ => rfl))
    (relSlice_refl (relArray_refl fun _ => rfl))) _

/-! ## Bounded Honest-Device `Vec::try_reserve_exact` Relational Helpers -/

abbrev usize256 : Usize := 256#usize
abbrev usize1024 : Usize := 1024#usize

def SharedLenValid (n : Usize) : Prop := n = 256#usize ∨ n = 1024#usize

theorem sharedLenValid_256 : SharedLenValid usize256 := Or.inl rfl
theorem sharedLenValid_1024 : SharedLenValid usize1024 := Or.inr rfl

theorem alloc_try_reserve_point_m31 (halloc : TryReserveAllocations)
    (R : AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31 →
         AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31 → Prop)
    (n1 n2 : Usize) (hn : n1 = n2) (hsize : n1 = 256#usize ∨ n1 = 1024#usize) :
    RelResult (RelProd (RelCoreResult Eq Eq) (RelVec R))
      (AspisV2Client.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new _) n1)
      (_root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
        (alloc.vec.Vec.new _) n2) := by
  subst hn
  change RelResult _
    (_root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new _) n1)
    (_root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new _) n1)
  rw [halloc.point_m31_client n1 hsize, halloc.point_m31_prover n1 hsize]
  exact relResult_ok ⟨rfl, List.Forall₂.nil⟩

theorem alloc_try_reserve_copy_links (halloc : TryReserveAllocations)
    (R : AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 →
         AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1 → Prop)
    (v1 : alloc.vec.Vec AspisV2Client.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (v2 : alloc.vec.Vec AspisV2Prover.aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairCopyRowLinkV1)
    (hv : RelVec R v1 v2) (hlen1 : v1.val.length ≤ 127) :
    RelResult (RelProd (RelCoreResult Eq Eq) (RelVec R))
      (AspisV2Client.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v1 72#usize)
      (_root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v2 72#usize) := by
  have hlen2 : v2.val.length ≤ 127 := by
    have heq : v1.val.length = v2.val.length := hv.length_eq
    omega
  change RelResult _
    (_root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v1 72#usize)
    (_root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global v2 72#usize)
  rw [halloc.copy_links_client v1 hlen1, halloc.copy_links_prover v2 hlen2]
  exact relResult_ok ⟨rfl, hv⟩

/-- Relational equivalence of `aspis_core.r0.heap.filled` when client and prover
share an identical Lean element type (`u32`, `M31`, `Quintic`, `[u8; 32]`):
zero allocation premises needed because both sides invoke the same
`_root_.alloc.vec.Vec.try_reserve_exact` on identical arguments. -/
theorem rel_heap_filled_same (T : Type) (RT : T → T → Prop)
    (hRefl : ∀ x, RT x x)
    (RE : AspisV2Client.aspis_core.r0.Error → AspisV2Prover.aspis_core.r0.Error → Prop)
    (hAlloc : RE .Allocation .Allocation)
    (c1 c2 : core.marker.Copy T) (hc : RelCopy RT c1 c2)
    (n1 n2 : Usize) (hn : n1 = n2) (v1 v2 : T) (hv : RT v1 v2) :
    RelResult (RelCoreResult (RelVec RT) RE)
      (AspisV2Client.aspis_core.r0.heap.filled c1 n1 v1)
      (AspisV2Prover.aspis_core.r0.heap.filled c2 n2 v2) := by
  subst hn
  unfold AspisV2Client.aspis_core.r0.heap.filled AspisV2Prover.aspis_core.r0.heap.filled
  have htr : RelResult (RelProd (RelCoreResult Eq Eq) (RelVec RT))
      (AspisV2Client.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new T) n1)
      (_root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new T) n1) :=
    relResult_refl (relProd_refl (relCoreResult_refl (fun _ => rfl) (fun _ => rfl)) (relVec_refl hRefl)) _
  apply relResult_bind htr
  intro p1 p2 hp
  rcases p1 with ⟨r1, out1⟩
  rcases p2 with ⟨r2, out2⟩
  rcases hp with ⟨hr, hout⟩
  have hme : RelResult (RelCoreResult Eq RE)
      (core.result.Result.map_err
        (AspisV2Client.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError c1) r1 ())
      (core.result.Result.map_err
        (AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError c2) r2 ()) := by
    cases r1 <;> cases r2
    · exact relResult_ok rfl
    · exact False.elim hr
    · exact False.elim hr
    · simp only [core.result.Result.map_err,
        AspisV2Client.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
        AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
        bind_tc_ok]
      exact relResult_ok hAlloc
  apply relResult_bind hme
  intro m1 m2 hm
  cases m1 <;> cases m2
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply relResult_bind (rel_Vec_resize T T RT c1.cloneInst c2.cloneInst hc out1 out2 hout n1 n1 rfl v1 v2 hv)
    intro o1 o2 ho
    exact relResult_ok ho
  · exact False.elim hm
  · exact False.elim hm
  · simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok, bind_tc_ok]
    exact relResult_ok hm

/-- Relational equivalence of `aspis_core.r0.heap.filled` at `Point<M31>` (`8` B/elem)
for the exact block lengths `256` (`2,048` B) and `1,024` (`8,192` B), using only
`TryReserveAllocations.point_m31_{client,prover}` from `HonestDeviceAllocations8`. -/
theorem rel_heap_filled_point (halloc : TryReserveAllocations)
    (RP : AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31 →
          AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31 → Prop)
    (RE : AspisV2Client.aspis_core.r0.Error → AspisV2Prover.aspis_core.r0.Error → Prop)
    (c1 : core.marker.Copy (AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31))
    (c2 : core.marker.Copy (AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31))
    (hc : RelCopy RP c1 c2)
    (n1 n2 : Usize) (hn : n1 = n2) (hsize : n1 = 256#usize ∨ n1 = 1024#usize)
    (v1 : AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31)
    (v2 : AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31)
    (hv : RP v1 v2) :
    RelResult (RelCoreResult (RelVec RP) RE)
      (AspisV2Client.aspis_core.r0.heap.filled c1 n1 v1)
      (AspisV2Prover.aspis_core.r0.heap.filled c2 n2 v2) := by
  subst hn
  unfold AspisV2Client.aspis_core.r0.heap.filled AspisV2Prover.aspis_core.r0.heap.filled
  have h1 : AspisV2Client.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31)) n1 =
      .ok (.Ok (), alloc.vec.Vec.new _) := halloc.point_m31_client n1 hsize
  have h2 : _root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31)) n1 =
      .ok (.Ok (), alloc.vec.Vec.new _) := halloc.point_m31_prover n1 hsize
  have htr :
      RelResult (fun p1 p2 => p1.1 = .Ok () ∧ p2.1 = .Ok () ∧ RelVec RP p1.2 p2.2)
        (AspisV2Client.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
          (alloc.vec.Vec.new (AspisV2Client.aspis_core.r0.domain.Point AspisV2Client.aspis_core.field.M31)) n1)
        (_root_.alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
          (alloc.vec.Vec.new (AspisV2Prover.aspis_core.r0.domain.Point AspisV2Prover.aspis_core.field.M31)) n1) := by
    rw [h1, h2]
    exact relResult_ok ⟨rfl, rfl, List.Forall₂.nil⟩
  apply relResult_bind htr
  rintro ⟨r1, out1⟩ ⟨r2, out2⟩ ⟨hr1, hr2, hout⟩
  dsimp only at hr1 hr2 hout
  subst hr1; subst hr2
  have hme : RelResult (fun m1 m2 => m1 = core.result.Result.Ok () ∧ m2 = core.result.Result.Ok ())
      (core.result.Result.map_err
        (AspisV2Client.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError c1)
        (core.result.Result.Ok ()) ())
      (core.result.Result.map_err
        (AspisV2Prover.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError c2)
        (core.result.Result.Ok ()) ()) :=
    relResult_ok ⟨rfl, rfl⟩
  apply relResult_bind hme
  rintro m1 m2 ⟨hm1, hm2⟩
  subst hm1; subst hm2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply relResult_bind (rel_Vec_resize _ _ RP c1.cloneInst c2.cloneInst hc out1 out2 hout n1 n1 rfl v1 v2 hv)
  intro o1 o2 ho
  exact relResult_ok ho

private theorem usize_numBits_gt_8 : 8 < UScalarTy.Usize.numBits := by
  have h := System.Platform.numBits_eq
  change 8 < System.Platform.numBits
  rcases h with h | h <;> omega

private theorem usize_two_pow_gt_256 : 256 < 2 ^ UScalarTy.Usize.numBits := by
  have h := System.Platform.numBits_eq
  change 256 < 2 ^ System.Platform.numBits
  rcases h with h | h <;> rw [h] <;> decide

private theorem shiftLeft_one_eight : (1#usize <<< 8#u32 : Result Usize) = ok 256#usize := by
  change UScalar.shiftLeft 1#usize 8#u32 = ok 256#usize
  unfold UScalar.shiftLeft
  have h8 : (8#u32).val = 8 := rfl
  have hlt : (8#u32).val < UScalarTy.Usize.numBits := by rw [h8]; exact usize_numBits_gt_8
  simp only [hlt, ↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  change ((1#usize).bv <<< 8).toNat = (256#usize).val
  rw [BitVec.toNat_shiftLeft]
  change 1 <<< 8 % 2 ^ UScalarTy.Usize.numBits = 256
  exact Nat.mod_eq_of_lt usize_two_pow_gt_256

theorem subtree_leaves_client :
    AspisV2Client.f5w24_prover.SUBTREE_LEAVES = ok 256#usize := by
  unfold AspisV2Client.f5w24_prover.SUBTREE_LEAVES AspisV2Client.f5w24_prover.SUBTREE_BITS
  have hcast : UScalar.cast .U32 8#usize = 8#u32 := by
    apply UScalar.val_eq_imp; scalar_tac
  rw [hcast, lift, bind_ok]
  exact shiftLeft_one_eight

theorem subtree_leaves_prover :
    AspisV2Prover.f5w24_prover.SUBTREE_LEAVES = ok 256#usize := by
  unfold AspisV2Prover.f5w24_prover.SUBTREE_LEAVES AspisV2Prover.f5w24_prover.SUBTREE_BITS
  have hcast : UScalar.cast .U32 8#usize = 8#u32 := by
    apply UScalar.val_eq_imp; scalar_tac
  rw [hcast, lift, bind_ok]
  exact shiftLeft_one_eight

theorem rel_bind_subtree_leaves {B1 B2 : Type} {RB : B1 → B2 → Prop}
    (k1 : Usize → Result B1) (k2 : Usize → Result B2)
    (hk : RelResult RB (k1 256#usize) (k2 256#usize)) :
    RelResult RB
      (Std.bind AspisV2Client.f5w24_prover.SUBTREE_LEAVES k1)
      (Std.bind AspisV2Prover.f5w24_prover.SUBTREE_LEAVES k2) := by
  rw [subtree_leaves_client, subtree_leaves_prover, bind_ok, bind_ok]
  exact hk

#print axioms drop_transparent_proved
#print axioms rel_drop_proved
#print axioms rel_result_is_err
#print axioms rel_option_branch
#print axioms rel_option_from_residual
#print axioms rel_slice_ne_array
#print axioms rel_slice_as_chunks
#print axioms rel_u32_reverse_bits
#print axioms rel_u8_reverse_bits
#print axioms m31_debug_eq
#print axioms is_partial_bit_cell_fnMut_eq
#print axioms pair_array_u8_ord_eq
#print axioms alloc_try_reserve_point_m31
#print axioms alloc_try_reserve_copy_links
#print axioms rel_heap_filled_same
#print axioms rel_heap_filled_point
#print axioms rel_bind_subtree_leaves
end V2.ClientProof.Iso8
