import nkrefine.FoldpinWeights
import nkrefine.Pin9VerifierLoops

/-!
# FOLDPIN Statement, Copy, Poseidon24, and Terminal Callers

Canonical-input equality and canonical-output preservation between `AspisV2Pin8`
(FOLDPIN) and `AspisV2` (PIN-7 baseline) for the 12 statement/copy/poseidon/terminal
functions consumed by `VerifierBlocksNK` and `VerifierCopyNK`:

1. `Selectors24.row`, `Selectors24.expand`, `Selectors24.boxed_at_point`
2. `add_preweighted`, `add_preweighted_shared`, `add_path_lanes_24`,
   `add_value_lanes_24`, `add_occupancy_lanes_24`, `add_public_digest_lanes_24`
3. `copy_residual_24`, `pattern_values_windowed_24`
4. `internal_linear_lazy_24_f`, `eval_double_24_f`, `eval_full_24_f`,
   `eval_leading_24_f`, `eval_quad_24_f`, `evaluate_poseidon24_quad_f`
5. `equality_value_24`, `terminal_f5w24_loop1`, `terminal_f5w24_loop2`
-/

namespace V2.NKRefine.FoldpinStatement

open Aeneas Aeneas.Std
open V2.NKRefine.VerifierLeaf
open V2.NKRefine.Pin9VerifierArith
open V2.NKRefine.FoldpinWeights
open V2.NKRefine.CrateFieldBridge

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

abbrev Sel24 := AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24
abbrev QuadOpen := AspisV2.aspis_statement.pool_v1.f5w24_poseidon.Poseidon24QuadOpeningsF
abbrev PosSel := AspisV2.aspis_statement.pool_v1.f5w24_poseidon.Poseidon24SelectorsF
abbrev Stmt24 := AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24
abbrev Pay24 := AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24
abbrev M31 := AspisV2.aspis_core.field.M31
abbrev Dig10 := Array M31 10#usize

def CanonM31 (m : M31) : Prop := m.val < 2147483647
def CanonDig10 (d : Dig10) : Prop := AllP CanonM31 d.val

def CanonSel24 (sel : Sel24) : Prop :=
  CanonArrF sel.high ∧ CanonArrF sel.low

def CanonQuadOpen (o : QuadOpen) : Prop :=
  CanonArrF o.z ∧ CanonArrF o.succ_z ∧ CanonArrF o.xor12_z ∧ CanonArrF o.aux

def CanonPosSel (s : PosSel) : Prop :=
  CanonF s.block ∧ CanonArrF s.local

def CanonStmtDigests (stmt : Stmt24) : Prop :=
  (match stmt.payment with
   | .PrivateTransfer p =>
     CanonDig10 p.anchor_root ∧ CanonDig10 p.nullifier ∧
     CanonDig10 p.recipient_commitment ∧ CanonDig10 p.change_commitment
   | .Withdrawal p =>
     CanonDig10 p.anchor_root ∧ CanonDig10 p.nullifier ∧
     CanonDig10 p.change_commitment) ∧
  CanonDig10 stmt.transition.candidate_afterstate.next_root ∧
  AllP CanonDig10 stmt.transition.candidate_afterstate.next_frontier.val ∧
  AllP CanonDig10 stmt.transition.live_snapshot.frontier.val

/-! ## Section 1: Small generic & arithmetic canonicality lemmas -/

macro "finish_ok'" : tactic =>
  `(tactic| (
    constructor
    · first | rfl | trivial
    intro _cf _hcf
    change Result.ok _ = Result.ok _cf at _hcf
    rw [Result.ok.injEq] at _hcf
    subst _hcf
    try dsimp only))

theorem bind_post_only {α β : Type} (m : Result α) {k : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hm : ∀ x, m = Result.ok x → P x)
    (hk : ∀ x, P x → ∀ y, k x = Result.ok y → Q y) :
    ∀ y, (m >>= k) = Result.ok y → Q y :=
  (bind_same_post m hm (fun x hx => ⟨rfl, hk x hx⟩)).2

theorem bind_triv_only {α β : Type} (m : Result α) {k : α → Result β} {Q : β → Prop}
    (hk : ∀ x, ∀ y, k x = Result.ok y → Q y) :
    ∀ y, (m >>= k) = Result.ok y → Q y :=
  bind_post_only m (fun _ _ => trivial) (fun x _ => hk x)

theorem loop_wf_post_only {α β : Type}
    (meas : α → ℕ) (I : α → Prop) (Post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hstep : ∀ s, I s → ∀ cf, body s = Result.ok cf →
      match cf with
      | ControlFlow.cont s' => I s' ∧ meas s' < meas s
      | ControlFlow.done r => Post r) :
    ∀ s, I s → ∀ r, loop body s = Result.ok r → Post r := by
  intro s hs
  exact (loop_wf_eq_post meas I Post body body (fun s' hs' => ⟨rfl, hstep s' hs'⟩) s hs).2

theorem red1_pin9_canon (x : Std.U64) :
    ∀ r, AspisV2Pin8.solmath_fields.quintic.red1 x = Result.ok r → r.val < 2147483647 := by
  intro r hr
  obtain ⟨r', hr', _, hlt⟩ := red1_pin9_ok x
  rw [hr', Result.ok.injEq] at hr; subst hr; exact hlt

theorem red_u64_pin9_canon (x : Std.U64) :
    ∀ r, AspisV2Pin8.solmath_fields.quintic.red_u64 x = Result.ok r → r.val < 2147483647 := by
  intro r hr
  obtain ⟨r', hr', _, hlt⟩ := red_u64_pin9_ok x
  rw [hr', Result.ok.injEq] at hr; subst hr; exact hlt

private theorem canonF_make5 (r0 r1 r2 r3 r4 : Std.U32)
    (h0 : r0.val < 2147483647) (h1 : r1.val < 2147483647) (h2 : r2.val < 2147483647)
    (h3 : r3.val < 2147483647) (h4 : r4.val < 2147483647) :
    CanonF (Array.make 5#usize [r0, r1, r2, r3, r4]) := by
  intro k hk
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4

private theorem bind_ok_eq_post {α1 α2 β : Type} {m1 : Result α1} {m2 : Result α2} {a1 : α1} {a2 : α2}
    {k1 : α1 → Result β} {k2 : α2 → Result β} {Q : β → Prop}
    (h1 : m1 = Result.ok a1) (h2 : m2 = Result.ok a2)
    (hk : k1 a1 = k2 a2 ∧ ∀ y, k1 a1 = Result.ok y → Q y) :
    (m1 >>= k1) = (m2 >>= k2) ∧ ∀ y, (m1 >>= k1) = Result.ok y → Q y := by
  rw [h1, h2]; simp only [Aeneas.Std.bind_tc_ok]; exact hk

private theorem listN_fromList_toList {α : Type} (l : List α) :
    (Aeneas.Data.ListN.ListN.fromList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [Aeneas.Data.ListN.ListN.fromList, Aeneas.Data.ListN.ListN.toList, ih]

private theorem slice_from_val {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    (Slice.from l h).val = l := by
  simp [Slice.from, Slice.val, listN_fromList_toList]

private theorem to_slice_val {α : Type} {n : Usize} (a : Array α n) :
    (Array.to_slice a).val = a.val := by
  unfold Array.to_slice; exact slice_from_val a.val _

private theorem array_index_of_getElem? {α : Type} {n : Usize} (a : Array α n) (i : Usize) {x : α}
    (h : a.val[i.val]? = some x) :
    Array.index_usize a i = Result.ok x := by
  unfold Array.index_usize
  change (match a.val[i.val]? with | none => Result.fail Error.arrayOutOfBounds | some y => Result.ok y) = _
  rw [h]

private theorem array_index_of_lt {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (h : i.val < a.val.length) :
    Array.index_usize a i = Result.ok (a.val[i.val]'h) :=
  array_index_of_getElem? a i (List.getElem?_eq_getElem h)

theorem pack_base4_eq_canon (s : Slice Q) (hs : AllP CanonF s.val) :
    AspisV2Pin8.aspis_core.field.quintic.pack_base4 s =
      AspisV2.aspis_core.field.quintic.pack_base4 s ∧
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.pack_base4 s = Result.ok r → CanonF r := by
  by_cases h4 : 4 ≤ s.val.length
  · have hidx (k : Usize) (hk : k.val < 4) : ∃ q, Slice.index_usize s k = Result.ok q ∧ SolmathFields.Correct.Canon5 q := by
      have hl : k.val < s.val.length := by omega
      have hix : Slice.index_usize s k = Result.ok (s.val[k.val]'hl) := by
        unfold Slice.index_usize; simp [List.getElem?_eq_getElem hl]
      exact ⟨s.val[k.val]'hl, hix, (canonF_iff_canon5 _).mp (slice_index_allP hs k _ hix)⟩
    obtain ⟨q0, hq0, cq0⟩ := hidx 0#usize (by decide)
    obtain ⟨q1, hq1, cq1⟩ := hidx 1#usize (by decide)
    obtain ⟨q2, hq2, cq2⟩ := hidx 2#usize (by decide)
    obtain ⟨q3, hq3, cq3⟩ := hidx 3#usize (by decide)
    obtain ⟨heq, r', hr', cr'⟩ := Quintic_pack_base4_eq_of_canon s q0 q1 q2 q3 hq0 hq1 hq2 hq3 cq0 cq1 cq2 cq3
    exact ⟨heq, fun r hr => by rw [hr', Result.ok.injEq] at hr; subst hr; exact (canonF_iff_canon5 r').mpr cr'⟩
  · unfold AspisV2Pin8.aspis_core.field.quintic.pack_base4
      AspisV2.aspis_core.field.quintic.pack_base4
    rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_pack_base4]
    unfold SolmathFields.quintic.pack_base4
    apply bind_same_triv (Slice.index_usize s 0#usize); intro q0
    apply bind_same_triv (Slice.index_usize s 1#usize); intro q1
    apply bind_same_triv (Slice.index_usize s 2#usize); intro q2
    have h3 : Slice.index_usize s 3#usize = Result.fail Error.arrayOutOfBounds := by
      have h3none : s.val[3]? = none := List.getElem?_eq_none (by omega)
      unfold Slice.index_usize; simp [h3none]
    rw [h3]; simp only [Bind.bind, Result.fail, Aeneas.Std.bind_vis]
    exact ⟨by congr 1; funext r; exact PEmpty.elim r, fun _ hr => False.elim (result_vis_ne_ok hr)⟩

theorem eq_add_dot3_m31 :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 := by
  funext base w c0 c1 c2
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31
  simp only [eq_pin9_red_u64]

theorem add_dot3_m31_canon (base : Q) (w : Array Q 3#usize) (c0 c1 c2 : Std.U32) :
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31 base w c0 c1 c2 = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.add_dot3_m31
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red_u64_pin9_canon _) fun r0 hr0 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red_u64_pin9_canon _) fun r1 hr1 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red_u64_pin9_canon _) fun r2 hr2 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red_u64_pin9_canon _) fun r3 hr3 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red_u64_pin9_canon _) fun r4 hr4 => ?_
  intro res hres; rw [Result.ok.injEq] at hres; subst hres
  exact canonF_make5 r0 r1 r2 r3 r4 hr0 hr1 hr2 hr3 hr4

theorem Quintic_add_m31_eq_canon (a : Q) (c : Std.U32) (ha : CanonF a) (hc : c.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 a c =
      AspisV2.aspis_core.field.quintic.Quintic.add_m31 a c ∧
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 a c = Result.ok r → CanonF r := by
  obtain ⟨heq, r', hr', cr'⟩ := Quintic_add_m31_eq_of_canon a c ((canonF_iff_canon5 a).mp ha) hc
  exact ⟨heq, fun r hr => by rw [hr', Result.ok.injEq] at hr; subst hr; exact (canonF_iff_canon5 r').mpr cr'⟩

theorem Quintic_pow5_eq_canon (a : Q) (ha : CanonF a) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 a =
      AspisV2.aspis_core.field.quintic.Quintic.pow5 a ∧
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 a = Result.ok r → CanonF r := by
  obtain ⟨heq, r', hr', cr'⟩ := Quintic_pow5_eq_of_canon a ((canonF_iff_canon5 a).mp ha)
  exact ⟨heq, fun r hr => by rw [hr', Result.ok.injEq] at hr; subst hr; exact (canonF_iff_canon5 r').mpr cr'⟩

theorem lift_m31_eq_canon (v : M31) (hv : v.val < 2147483647) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31 v =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.lift_m31 v ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31 v = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.lift_m31
  obtain ⟨heq, r', hr', cr'⟩ := V2.NKRefine.CrateFieldBridge.Quintic_from_m31_eq_of_canon v hv
  exact ⟨heq, fun r hr => by rw [hr', Result.ok.injEq] at hr; subst hr; exact (canonF_iff_canon5 r').mpr cr'⟩

theorem array_index_range_allP {α : Type} {P : α → Prop} {n : Usize} {a : Array α n}
    (ha : AllP P a.val) (st en : Usize) :
    ∀ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice α)) a { start := st, «end» := en } = Result.ok s →
      AllP P s.val := by
  intro s hs
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index,
    Slice.subslice, Array.to_slice] at hs
  split_ifs at hs
  · rw [Result.ok.injEq] at hs; subst hs
    intro x hx
    rw [slice_from_val, slice_from_val] at hx
    unfold List.slice at hx
    exact ha x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · exact False.elim (result_vis_ne_ok hs)

theorem array_index_range_to_allP {α : Type} {P : α → Prop} {n : Usize} {a : Array α n}
    (ha : AllP P a.val) (e : Usize) :
    ∀ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := e } = Result.ok s →
      AllP P s.val := by
  intro s hs
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Array.to_slice] at hs
  split_ifs at hs
  · rw [Result.ok.injEq] at hs; subst hs
    intro x hx
    rw [slice_from_val, slice_from_val] at hx
    have hmem : x ∈ a.val := by
      unfold List.slice at hx
      exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
    exact ha x hmem
  · exact False.elim (result_vis_ne_ok hs)

theorem array_index_range_from_allP {α : Type} {P : α → Prop} {n : Usize} {a : Array α n}
    (ha : AllP P a.val) (st : Usize) :
    ∀ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice α)) a { start := st } = Result.ok s →
      AllP P s.val := by
  intro s hs
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice] at hs
  split_ifs at hs
  · rw [Result.ok.injEq] at hs; subst hs
    intro x hx
    unfold Slice.drop at hx
    rw [slice_from_val, slice_from_val] at hx
    exact ha x (List.mem_of_mem_drop hx)
  · exact False.elim (result_vis_ne_ok hs)

theorem array_from_fn_allP {α F : Type} (N : Usize)
    (inst : core.ops.function.FnMut F Usize α) (f : F) (P : α → Prop)
    (hcall : ∀ (i : Usize), i.val < N.val →
      ∃ x, inst.call_mut f i = Result.ok (x, f) ∧ P x) :
    ∀ arr, core.array.from_fn N inst f = Result.ok arr → AllP P arr.val := by
  intro arr harr
  have hspec := core.array.from_fn.spec_stateless N inst f
    (post := fun _ p => p.2 = f ∧ P p.1)
    (by
      intro i hi
      obtain ⟨x, hx, hpx⟩ := hcall i hi
      rw [hx]
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, hpx⟩)
    (fun _ _ hp => hp.1)
  rw [harr, Aeneas.Std.WP.spec_ok] at hspec
  rw [allP_iff_getElem?]
  intro k y hy
  have hlt : k < arr.val.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hy; cases hy
  have hget : arr.val[k] = y := by rw [List.getElem?_eq_getElem hlt] at hy; cases hy; rfl
  have := hspec k hlt
  rw [hget] at this
  exact this.2

theorem array_from_fn_eq_allP {α F1 F2 : Type} (N : Usize)
    (inst1 : core.ops.function.FnMut F1 Usize α) (f1 : F1)
    (inst2 : core.ops.function.FnMut F2 Usize α) (f2 : F2) (P : α → Prop)
    (hcall : ∀ (i : Usize), i.val < N.val →
      ∃ x, inst1.call_mut f1 i = Result.ok (x, f1) ∧ inst2.call_mut f2 i = Result.ok (x, f2) ∧ P x) :
    core.array.from_fn N inst1 f1 = core.array.from_fn N inst2 f2 ∧
    ∀ arr, core.array.from_fn N inst1 f1 = Result.ok arr → AllP P arr.val := by
  have h1 := core.array.from_fn.spec_stateless N inst1 f1
    (post := fun k p => p.2 = f1 ∧
      (∀ i : Usize, i.val = k → inst1.call_mut f1 i = Result.ok (p.1, f1) ∧
        inst2.call_mut f2 i = Result.ok (p.1, f2)) ∧ P p.1)
    (by
      intro i hi; obtain ⟨x, hx1, hx2, hpx⟩ := hcall i hi
      rw [hx1]
      refine (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, fun j hj => ?_, hpx⟩
      have hji : j = i := UScalar.val_eq_imp j i hj
      subst hji; exact ⟨hx1, hx2⟩)
    (fun _ _ hp => hp.1)
  have h2 := core.array.from_fn.spec_stateless N inst2 f2
    (post := fun k p => p.2 = f2 ∧ ∀ i : Usize, i.val = k → inst2.call_mut f2 i = Result.ok (p.1, f2))
    (by
      intro i hi; obtain ⟨x, _, hx2, _⟩ := hcall i hi
      rw [hx2]
      refine (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, fun j hj => ?_⟩
      have hji : j = i := UScalar.val_eq_imp j i hj
      subst hji; exact hx2)
    (fun _ _ hp => hp.1)
  cases hr1 : core.array.from_fn N inst1 f1 with
  | vis e k => rw [hr1, Aeneas.Std.WP.spec_vis] at h1; exact False.elim h1
  | div => rw [hr1, Aeneas.Std.WP.spec_div] at h1; exact False.elim h1
  | ret a1 =>
    cases hr2 : core.array.from_fn N inst2 f2 with
    | vis e k => rw [hr2, Aeneas.Std.WP.spec_vis] at h2; exact False.elim h2
    | div => rw [hr2, Aeneas.Std.WP.spec_div] at h2; exact False.elim h2
    | ret a2 =>
      rw [hr1, Aeneas.Std.WP.spec_ok] at h1
      rw [hr2, Aeneas.Std.WP.spec_ok] at h2
      have haeq : a1 = a2 := by
        apply Aeneas.Std.Array.ext
        apply List.ext_getElem (by rw [a1.property, a2.property])
        intro k hk1 hk2
        have hNle : N.val ≤ Usize.max := usize_val_le_max N
        have hkN : k < N.val := by rw [a1.property] at hk1; exact hk1
        let iu : Usize := UScalar.ofNatCore k (Nat.lt_trans hkN N.hBounds)
        have hiu : iu.val = k := rfl
        have hp1 := (h1 k hk1).2.1 iu hiu
        have hp2 := (h2 k hk2).2 iu hiu
        have heq : Result.ok (a1.val[k], f2) = Result.ok (a2.val[k], f2) := hp1.2.symm.trans hp2
        rw [Result.ok.injEq, Prod.mk.injEq] at heq; exact heq.1
      refine ⟨congrArg Result.ok haeq, fun arr harr => ?_⟩
      rw [Result.ok.injEq] at harr; subst harr
      rw [allP_iff_getElem?]
      intro k y hy
      have hlt : k < a1.val.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hy; cases hy
      have hget : a1.val[k] = y := by rw [List.getElem?_eq_getElem hlt] at hy; cases hy; rfl
      have := (h1 k hlt).2.2; rw [hget] at this; exact this

/-! ## Section 2: `Selectors24` (`row`, `expand`, `boxed_at_point`) -/

theorem Selectors24_row_eq_canon (sel : Sel24) (row : Usize) (hsel : CanonSel24 sel) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.row sel row =
      AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.row sel row ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.row sel row = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.row
    AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.row
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize sel.high _) (array_index_allP hsel.1 _); intro q hq
  apply bind_same_post (Array.index_usize sel.low _) (array_index_allP hsel.2 _); intro q1 hq1
  exact Quintic_mul_eq_canon q q1 hq hq1

theorem Selectors24_expand_eq_canon (N : Usize) (coords : Slice Q) (hc : AllP CanonF coords.val) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand N coords =
      AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand N coords ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand N coords = Result.ok r →
      CanonArrF r := by
  have hinner : ∀ (x9 : Prep9) (x5 : Prep) (out : Array Q N) (idx : Usize),
      PreparedRel x9 x5 → CanonArrF out →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 out x9 idx =
        AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 out x5 idx ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 out x9 idx = Result.ok r →
        CanonArrF r := by
    intro x9 x5 out idx hx hout
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0
      AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0
    apply loop_wf_eq_post
      (meas := fun s : Array Q N × Usize => s.2.val)
      (I := fun s => CanonArrF s.1)
      (Post := CanonArrF)
    · rintro ⟨o, j⟩ ho
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body
        AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0.body
      by_cases hgt : j.val > 0
      · have hcond : j > 0#usize := hgt
        simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have hj1 : (Std.Usize.wrapping_sub j 1#usize).val = j.val - 1 :=
          usize_sub_val_of_le j 1#usize (by change 1 ≤ j.val; omega)
        apply bind_same_post (Array.index_usize o _) (array_index_allP ho _); intro parent hp
        apply bind_eq_post (Prepared_mul_eq_canon_rel x9 x5 parent hx hp); intro right hright
        apply bind_eq_post (Quintic_sub_eq_canon parent right hp hright); intro q hq
        apply bind_same_post (Array.update o _ q) (array_update_allP ho _ hq); intro o1 ho1
        apply bind_same_post (Array.update o1 _ right) (array_update_allP ho1 _ hright); intro a ha
        finish_ok; exact ⟨ha, by omega⟩
      · have hnot : ¬ (j > 0#usize) := hgt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact ho
    · exact hout
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand
    AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand
  rw [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_ONE]
  apply bind_same_post (Array.update (Array.repeat N _) 0#usize _)
    (array_update_allP (array_repeat_allP N Quintic_ZERO_canon) 0#usize Quintic_ONE_canon)
  intro a ha
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0
    AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0
  apply loop_wf_eq_post
    (meas := fun s : Array Q N × Usize × Usize => coords.val.length - s.2.2.val)
    (I := fun s => CanonArrF s.1 ∧ s.2.2.val ≤ coords.val.length)
    (Post := CanonArrF)
  · rintro ⟨o, len, bit⟩ ⟨ho, hble⟩
    dsimp only at ho hble
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body
      AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0.body
    by_cases hlt : bit.val < coords.val.length
    · have hcond : bit < Slice.len coords := by
        show bit.val < (Slice.len coords).val; rw [Slice.len_val]; exact hlt
      simp only [hcond, ↓reduceIte]
      have hmax : coords.val.length ≤ Usize.max := by
        have := usize_val_le_max (Slice.len coords); rw [Slice.len_val] at this; exact this
      have hb1 : (Std.Usize.wrapping_add bit 1#usize).val = bit.val + 1 :=
        usize_add_val_of_lt bit 1#usize (by change bit.val + 1 ≤ Usize.max; omega)
      apply bind_same_post (Slice.index_usize coords bit) (slice_index_allP hc bit); intro q hq
      obtain ⟨x9, x5, hx9, hx5, hrel⟩ := Prepared_new_rel_canon q hq
      simp only [hx9, hx5, Aeneas.Std.bind_ok]
      apply bind_eq_post (hinner x9 x5 o len hrel ho); intro o1 ho1
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      finish_ok'; exact ⟨⟨ho1, by omega⟩, by omega⟩
    · have hnot : ¬ (bit < Slice.len coords) := by
        show ¬ (bit.val < (Slice.len coords).val); rw [Slice.len_val]; exact hlt
      simp only [hnot, ↓reduceIte]
      finish_ok'; exact ho
  · exact ⟨ha, by change 0 ≤ coords.val.length; omega⟩

theorem Selectors24_boxed_at_point_eq_canon (point : Array Q 10#usize) (hpt : CanonArrF point) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point point =
      AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point point ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point point = Result.ok r →
      CanonSel24 r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point
    AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.boxed_at_point
  apply bind_same_post _ (array_index_range_to_allP hpt 6#usize); intro s hs
  apply bind_eq_post (Selectors24_expand_eq_canon 64#usize s hs); intro high hhigh
  apply bind_same_post _ (array_index_range_from_allP hpt 6#usize); intro s1 hs1
  apply bind_eq_post (Selectors24_expand_eq_canon 16#usize s1 hs1); intro low hlow
  finish_ok'; exact ⟨hhigh, hlow⟩

/-! ## Section 3: Terminal packed lane helpers (`add_path`, `add_value`, `add_occupancy`, `add_public_digest`) -/

theorem sum_high_eq_canon (sel : Sel24) (ranges : Slice (core.ops.range.Range Usize)) (hsel : CanonSel24 sel) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high sel ranges =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high sel ranges ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high sel ranges = Result.ok r → CanonF r := by
  have hinner : ∀ (i : Usize) (acc : Q) (b : Usize), CanonF acc →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 sel acc i b =
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 sel acc i b ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 sel acc i b = Result.ok r →
        r.1 = sel ∧ CanonF r.2 := by
    intro i acc b hacc
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0
    apply loop_wf_eq_post
      (meas := fun s : Q × Usize => i.val - s.2.val)
      (I := fun s => CanonF s.1)
      (Post := fun r : Sel24 × Q => r.1 = sel ∧ CanonF r.2)
    · rintro ⟨ac, bc⟩ hac
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body
      by_cases hlt : bc.val < i.val
      · have hcond : bc < i := hlt
        simp only [hcond, ↓reduceIte]
        have hile := usize_val_le_max i
        have hb1 : (Std.Usize.wrapping_add bc 1#usize).val = bc.val + 1 :=
          usize_add_val_of_lt bc 1#usize (by change bc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize sel.high bc) (array_index_allP hsel.1 bc); intro q hq
        apply bind_eq_post (Quintic_add_eq_canon ac q hac hq); intro ac1 hac1
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok'; exact ⟨hac1, by rw [hb1]; omega⟩
      · have hnot : ¬ (bc < i) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok'; exact ⟨rfl, hac⟩
    · exact hacc
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high
  rw [eq_aspis_core_field_quintic_Quintic_ZERO]
  apply bind_same_triv _; intro iter
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0
  apply loop_wf_eq_post
    (meas := fun s : core.slice.iter.Iter (core.ops.range.Range Usize) × Sel24 × Q => s.1.slice.val.length - s.1.i)
    (I := fun s => s.2.1 = sel ∧ CanonF s.2.2)
    (Post := CanonF)
  · rintro ⟨it, s', ac⟩ ⟨hs', hac⟩
    dsimp only at hs' hac; subst s'
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body
      core.slice.iter.IteratorSliceIter.next
    by_cases hlt : it.i < (Slice.len it.slice).val
    · simp only [hlt, ↓reduceDIte, Aeneas.Std.bind_ok]
      apply bind_eq_post (hinner _ ac _ hac)
      rintro ⟨s1, ac1⟩ ⟨hs1, hac1⟩
      finish_ok'
      have hlen : (Slice.len it.slice).val = it.slice.val.length := Slice.len_val it.slice
      exact ⟨⟨hs1, hac1⟩, by omega⟩
    · simp only [hlt, ↓reduceDIte, Aeneas.Std.bind_ok]
      finish_ok'; exact hac
  · exact ⟨rfl, Quintic_ZERO_canon⟩

theorem add_preweighted_eq_canon (packed : Array Q 24#usize) (offset : Usize) (vals : Slice Q)
    (hpk : CanonArrF packed) (hvals : AllP CanonF vals.val) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted packed offset vals =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted packed offset vals ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted packed offset vals = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop
  apply loop_wf_eq_post
    (meas := fun s : Array Q 24#usize × Usize => vals.val.length - s.2.val)
    (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ vals.val.length)
    (Post := CanonArrF)
  · rintro ⟨pk, i⟩ ⟨hpkc, hile⟩
    dsimp only at hpkc hile
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body
    rw [eq_aspis_core_field_quintic_Quintic_ZERO]
    by_cases hlt : i.val < vals.val.length
    · have hcond : i < Slice.len vals := by show i.val < (Slice.len vals).val; rw [Slice.len_val]; exact hlt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hmax : vals.val.length ≤ Usize.max := by
        have := usize_val_le_max (Slice.len vals); rw [Slice.len_val] at this; exact this
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val_of_lt i 1#usize (by change i.val + 1 ≤ Usize.max; omega)
      apply bind_same_post (Slice.index_usize vals i) (slice_index_allP hvals i); intro q hq
      apply bind_same_post (Array.update (Array.repeat 4#usize _) _ q)
        (array_update_allP (array_repeat_allP 4#usize Quintic_ZERO_canon) _ hq); intro p1 hp1
      apply bind_same_post (Array.index_usize pk _) (array_index_allP hpkc _); intro q1 hq1
      apply bind_eq_post (pack_base4_eq_canon (Array.to_slice p1) (by rw [to_slice_val]; exact hp1)); intro q2 hq2
      apply bind_eq_post (Quintic_add_eq_canon q1 q2 hq1 hq2); intro q3 hq3
      apply bind_same_post (Array.update pk _ q3) (array_update_allP hpkc _ hq3); intro a ha
      finish_ok'; exact ⟨⟨ha, by rw [hi1]; omega⟩, by rw [hi1]; omega⟩
    · have hnot : ¬ (i < Slice.len vals) := by show ¬ (i.val < (Slice.len vals).val); rw [Slice.len_val]; exact hlt
      simp only [hnot, ↓reduceIte]
      finish_ok'; exact hpkc
  · exact ⟨hpk, by change 0 ≤ vals.val.length; omega⟩

theorem add_preweighted_shared_eq_canon (packed : Array Q 24#usize) (offset : Usize)
    (vals : Slice Q) (selector : Q) (hpk : CanonArrF packed) (hvals : AllP CanonF vals.val) (hsel : CanonF selector) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared packed offset vals selector =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared packed offset vals selector ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared packed offset vals selector = Result.ok r →
      CanonArrF r := by
  have hinner : ∀ (i start_slot take : Usize) (p : Array Q 4#usize) (s : Usize),
      CanonArrF p →
      ∀ p1, AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0 vals i start_slot take p s = Result.ok p1 →
        CanonArrF p1 := by
    intro i start_slot take p s hp
    unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0
    apply loop_wf_post_only
      (meas := fun st : Array Q 4#usize × Usize => take.val - st.2.val)
      (I := fun st => CanonArrF st.1)
      (Post := CanonArrF)
    · rintro ⟨pc, sc⟩ hpc
      unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0_loop0.body
      by_cases hlt : sc.val < take.val
      · have hcond : sc < take := hlt
        simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have htle := usize_val_le_max take
        have hs1 : (Std.Usize.wrapping_add sc 1#usize).val = sc.val + 1 :=
          usize_add_val_of_lt sc 1#usize (by change sc.val + 1 ≤ Usize.max; omega)
        refine bind_post_only (Slice.index_usize vals _) (slice_index_allP hvals _) fun q hq => ?_
        refine bind_post_only (Array.update pc _ q) (array_update_allP hpc _ hq) fun a ha => ?_
        intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; dsimp only; exact ⟨ha, by rw [hs1]; omega⟩
      · have hnot : ¬ (sc < take) := hlt
        simp only [hnot, ↓reduceIte]
        intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; exact hpc
    · exact hp
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0
  apply loop_wf_eq_post
    (meas := fun s : Array Q 24#usize × Usize => vals.val.length - s.2.val)
    (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ vals.val.length)
    (Post := CanonArrF)
  · rintro ⟨pk, i⟩ ⟨hpkc, hile⟩
    dsimp only at hpkc hile
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared_loop0.body
    rw [eq_aspis_core_field_quintic_Quintic_ZERO,
      eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0]
    by_cases hlt : i.val < vals.val.length
    · have hcond : i < Slice.len vals := by show i.val < (Slice.len vals).val; rw [Slice.len_val]; exact hlt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hmax : vals.val.length ≤ Usize.max := by
        have := usize_val_le_max (Slice.len vals); rw [Slice.len_val] at this; exact this
      have hss_le : ((Std.Usize.wrapping_add offset i) &&& 3#usize).val ≤ 3 := by
        simp only [HAnd.hAnd, AndOp.and, UScalar.and, UScalar.val, BitVec.toNat_and]
        exact Nat.le_trans Nat.and_le_right (by change (3#usize).val ≤ 3; decide)
      have hi2 : (Std.Usize.wrapping_sub 4#usize ((Std.Usize.wrapping_add offset i) &&& 3#usize)).val =
          4 - ((Std.Usize.wrapping_add offset i) &&& 3#usize).val :=
        usize_sub_val_of_le 4#usize _ (by change _ ≤ 4; omega)
      have hi4 : (Std.Usize.wrapping_sub (Slice.len vals) i).val = vals.val.length - i.val := by
        rw [usize_sub_val_of_le (Slice.len vals) i (by rw [Slice.len_val]; omega), Slice.len_val]
      have htake_ok : ∀ tk, core.cmp.min core.cmp.OrdUsize
            (Std.Usize.wrapping_sub 4#usize ((Std.Usize.wrapping_add offset i) &&& 3#usize))
            (Std.Usize.wrapping_sub (Slice.len vals) i) = Result.ok tk →
          1 ≤ tk.val ∧ tk.val ≤ vals.val.length - i.val := by
        intro tk htk
        simp only [core.cmp.min, core.cmp.OrdUsize, liftFun2, core.cmp.impls.OrdUsize.min,
          Min.min, minOfLe, Result.ok.injEq] at htk
        subst htk
        split_ifs with hlt2
        · have hlt2' : (Std.Usize.wrapping_sub (Slice.len vals) i).val <
              (Std.Usize.wrapping_sub 4#usize ((Std.Usize.wrapping_add offset i) &&& 3#usize)).val := hlt2
          omega
        · have hle2' : (Std.Usize.wrapping_sub 4#usize ((Std.Usize.wrapping_add offset i) &&& 3#usize)).val ≤
              (Std.Usize.wrapping_sub (Slice.len vals) i).val := Nat.le_of_not_lt hlt2
          omega
      apply bind_same_post _ htake_ok; rintro tk ⟨htk1, htkle⟩
      have hi5 : (Std.Usize.wrapping_add i tk).val = i.val + tk.val :=
        usize_add_val_of_lt i tk (by change i.val + tk.val ≤ Usize.max; omega)
      apply bind_same_post _ (hinner i _ tk _ 0#usize (array_repeat_allP 4#usize Quintic_ZERO_canon)); intro p1 hp1
      apply bind_same_post (Array.index_usize pk _) (array_index_allP hpkc _); intro q hq
      apply bind_eq_post (pack_base4_eq_canon (Array.to_slice p1) (by rw [to_slice_val]; exact hp1)); intro q1 hq1
      apply bind_eq_post (Quintic_mul_eq_canon selector q1 hsel hq1); intro q2 hq2
      apply bind_eq_post (Quintic_add_eq_canon q q2 hq hq2); intro q3 hq3
      apply bind_same_post (Array.update pk _ q3) (array_update_allP hpkc _ hq3); intro a ha
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      finish_ok'; exact ⟨⟨ha, by omega⟩, by omega⟩
    · have hnot : ¬ (i < Slice.len vals) := by show ¬ (i.val < (Slice.len vals).val); rw [Slice.len_val]; exact hlt
      simp only [hnot, ↓reduceIte]
      finish_ok'; exact hpkc
  · exact ⟨hpk, by change 0 ≤ vals.val.length; omega⟩

theorem add_path_lanes_24_eq_canon (packed : Array Q 24#usize) (openings : QuadOpen) (sel : Sel24)
    (hpk : CanonArrF packed) (hz : CanonArrF openings.z) (hsz : CanonArrF openings.succ_z) (hsel : CanonSel24 sel) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 packed openings sel =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 packed openings sel ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 packed openings sel = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24
  rw [eq_aspis_core_field_quintic_Quintic_ONE]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_eq_post (sum_high_eq_canon sel _ hsel); intro q hq
  apply bind_same_post (Array.index_usize sel.low 1#usize) (array_index_allP hsel.2 1#usize); intro q1 hq1
  apply bind_same_post (Array.index_usize sel.low 5#usize) (array_index_allP hsel.2 5#usize); intro q2 hq2
  apply bind_eq_post (Quintic_add_eq_canon q1 q2 hq1 hq2); intro q3 hq3
  apply bind_same_post (Array.index_usize sel.low 9#usize) (array_index_allP hsel.2 9#usize); intro q4 hq4
  apply bind_eq_post (Quintic_add_eq_canon q3 q4 hq3 hq4); intro q5 hq5
  apply bind_same_post (Array.index_usize sel.low 13#usize) (array_index_allP hsel.2 13#usize); intro q6 hq6
  apply bind_eq_post (Quintic_add_eq_canon q5 q6 hq5 hq6); intro q7 hq7
  apply bind_eq_post (Quintic_mul_eq_canon q q7 hq hq7); intro ps hps
  apply bind_same_post (Array.index_usize openings.z 0#usize) (array_index_allP hz 0#usize); intro bit hbit
  apply bind_eq_post (Quintic_mul_eq_canon ps bit hps hbit); intro right hright
  apply bind_eq_post (Quintic_sub_eq_canon ps right hps hright); intro left hleft
  apply bind_eq_post (Quintic_sub_eq_canon bit _ hbit Quintic_ONE_canon); intro q8 hq8
  apply bind_eq_post (Quintic_mul_eq_canon right q8 hright hq8); intro q9 hq9
  have hv9 : AllP CanonF (Array.to_slice (Array.make 1#usize [q9])).val := by
    rw [to_slice_val]; exact array_make_allP 1#usize [q9] (hl := rfl) (fun x hx => by simp at hx; subst hx; exact hq9)
  apply bind_eq_post (add_preweighted_eq_canon packed 24#usize _ hpk hv9); intro pk1 hpk1
  have hcl0 : ∀ i : Usize, i.val < (10#usize).val →
      ∃ x, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut openings i = Result.ok (x, openings) ∧
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut openings i = Result.ok (x, openings) ∧
        CanonF x := by
    intro i hi
    have hi10 : i.val < 10 := hi
    have h1i : (Std.Usize.wrapping_add 1#usize i).val = 1 + i.val :=
      usize_add_val_of_lt 1#usize i (by change 1 + i.val ≤ Usize.max; omega)
    have hlen1 : i.val < openings.succ_z.val.length := by rw [openings.succ_z.property]; change i.val < 24; omega
    have hlen2 : (Std.Usize.wrapping_add 1#usize i).val < openings.z.val.length := by
      rw [openings.z.property]; change (Std.Usize.wrapping_add 1#usize i).val < 24; omega
    have ha := array_index_of_lt openings.succ_z i hlen1
    have hb := array_index_of_lt openings.z (Std.Usize.wrapping_add 1#usize i) hlen2
    have ca := array_index_allP hsz i _ ha
    have cb := array_index_allP hz _ _ hb
    obtain ⟨heq, r, hr, cr⟩ := Quintic_sub_eq_of_canon _ _ ((canonF_iff_canon5 _).mp ca) ((canonF_iff_canon5 _).mp cb)
    refine ⟨r, ?_, ?_, (canonF_iff_canon5 r).mpr cr⟩
    · unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
      simp only [ha, hb, hr, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    · unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
      simp only [ha, hb, ← heq, hr, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  have hcl1 : ∀ i : Usize, i.val < (10#usize).val →
      ∃ x, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut openings i = Result.ok (x, openings) ∧
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut openings i = Result.ok (x, openings) ∧
        CanonF x := by
    intro i hi
    have hi10 : i.val < 10 := hi
    have h10i : (Std.Usize.wrapping_add 10#usize i).val = 10 + i.val :=
      usize_add_val_of_lt 10#usize i (by change 10 + i.val ≤ Usize.max; omega)
    have h1i : (Std.Usize.wrapping_add 1#usize i).val = 1 + i.val :=
      usize_add_val_of_lt 1#usize i (by change 1 + i.val ≤ Usize.max; omega)
    have hlen1 : (Std.Usize.wrapping_add 10#usize i).val < openings.succ_z.val.length := by
      rw [openings.succ_z.property]; change (Std.Usize.wrapping_add 10#usize i).val < 24; omega
    have hlen2 : (Std.Usize.wrapping_add 1#usize i).val < openings.z.val.length := by
      rw [openings.z.property]; change (Std.Usize.wrapping_add 1#usize i).val < 24; omega
    have ha := array_index_of_lt openings.succ_z (Std.Usize.wrapping_add 10#usize i) hlen1
    have hb := array_index_of_lt openings.z (Std.Usize.wrapping_add 1#usize i) hlen2
    have ca := array_index_allP hsz _ _ ha
    have cb := array_index_allP hz _ _ hb
    obtain ⟨heq, r, hr, cr⟩ := Quintic_sub_eq_of_canon _ _ ((canonF_iff_canon5 _).mp ca) ((canonF_iff_canon5 _).mp cb)
    refine ⟨r, ?_, ?_, (canonF_iff_canon5 r).mpr cr⟩
    · unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
      simp only [ha, hb, hr, Aeneas.Std.lift, Aeneas.Std.bind_ok]
    · unfold AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut
      simp only [ha, hb, ← heq, hr, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_eq_post (array_from_fn_eq_allP 10#usize _ openings _ openings CanonF hcl0); intro l hl
  apply bind_eq_post (array_from_fn_eq_allP 10#usize _ openings _ openings CanonF hcl1); intro r hr
  apply bind_eq_post (add_preweighted_shared_eq_canon pk1 25#usize (Array.to_slice l) left hpk1 (by rw [to_slice_val]; exact hl) hleft); intro pk2 hpk2
  exact add_preweighted_shared_eq_canon pk2 35#usize (Array.to_slice r) right hpk2 (by rw [to_slice_val]; exact hr) hright

theorem reconstruct_10_24_eq_canon (v : Array Q 24#usize) (hv : CanonArrF v) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 v =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 v ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 v = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24
  apply bind_same_post (Array.index_usize v 9#usize) (array_index_allP hv 9#usize); intro acc hacc
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop
  apply loop_wf_eq_post
    (meas := fun s : Q × Usize => s.2.val)
    (I := fun s => CanonF s.1)
    (Post := CanonF)
  · rintro ⟨ac, ic⟩ hac
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body
    by_cases hgt : ic.val > 0
    · have hcond : ic > 0#usize := hgt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hi1 : (Std.Usize.wrapping_sub ic 1#usize).val = ic.val - 1 :=
        usize_sub_val_of_le ic 1#usize (by change 1 ≤ ic.val; omega)
      apply bind_eq_post (Quintic_add_eq_canon ac ac hac hac); intro q hq
      apply bind_same_post (Array.index_usize v _) (array_index_allP hv _); intro q1 hq1
      apply bind_eq_post (Quintic_add_eq_canon q q1 hq hq1); intro ac1 hac1
      finish_ok'; exact ⟨hac1, by rw [hi1]; omega⟩
    · have hnot : ¬ (ic > 0#usize) := hgt
      simp only [hnot, ↓reduceIte]
      finish_ok'; exact hac
  · exact hacc

theorem add_value_lanes_24_eq_canon (fee : Std.U32) (packed : Array Q 24#usize)
    (openings : QuadOpen) (sel : Sel24)
    (hfee : fee.val < 2147483647) (hpk : CanonArrF packed)
    (hz : CanonArrF openings.z) (hsz : CanonArrF openings.succ_z) (hxz : CanonArrF openings.xor12_z)
    (hsel : CanonSel24 sel) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 fee packed openings sel =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 fee packed openings sel ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24 fee packed openings sel = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  have hloop0 : ∀ (rng : Array Q 33#usize) (i : Usize), CanonArrF rng → i.val ≤ 10 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 openings rng i =
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 openings rng i ∧
      ∀ res, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0 openings rng i = Result.ok res →
        res.1 = openings ∧ CanonArrF res.2 := by
    intro rng i hrng hi
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0
    apply loop_wf_eq_post
      (meas := fun s : Array Q 33#usize × Usize => 10 - s.2.val)
      (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ 10)
      (Post := fun res : QuadOpen × Array Q 33#usize => res.1 = openings ∧ CanonArrF res.2)
    · rintro ⟨rg, ic⟩ ⟨hrgc, hic⟩
      dsimp only at hrgc hic
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop0.body
      by_cases hlt : ic.val < 10
      · have hcond : ic < 10#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hi3 : (Std.Usize.wrapping_add ic 1#usize).val = ic.val + 1 :=
          usize_add_val_of_lt ic 1#usize (by change ic.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize openings.z ic) (array_index_allP hz ic); intro q hq
        apply bind_eq_post (Quintic_square_eq_canon q hq); intro q1 hq1
        apply bind_eq_post (Quintic_sub_eq_canon q1 q hq1 hq); intro q2 hq2
        apply bind_same_post (Array.update rg ic q2) (array_update_allP hrgc ic hq2); intro rg1 hrg1
        apply bind_same_post (Array.index_usize openings.succ_z ic) (array_index_allP hsz ic); intro q3 hq3
        apply bind_eq_post (Quintic_square_eq_canon q3 hq3); intro q4 hq4
        apply bind_eq_post (Quintic_sub_eq_canon q4 q3 hq4 hq3); intro q5 hq5
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_same_post (Array.update rg1 _ q5) (array_update_allP hrg1 _ hq5); intro rg2 hrg2
        apply bind_same_post (Array.index_usize openings.xor12_z ic) (array_index_allP hxz ic); intro q6 hq6
        apply bind_eq_post (Quintic_square_eq_canon q6 hq6); intro q7 hq7
        apply bind_eq_post (Quintic_sub_eq_canon q7 q6 hq7 hq6); intro q8 hq8
        refine ⟨rfl, ?_⟩
        refine bind_post_only (Array.update rg2 _ q8) (array_update_allP hrg2 _ hq8) fun a ha => ?_
        intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; dsimp only; exact ⟨⟨ha, by rw [hi3]; omega⟩, by rw [hi3]; omega⟩
      · have hnot : ¬ (ic < 10#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok'; exact ⟨rfl, hrgc⟩
    · exact ⟨hrng, hi⟩
  have hloop1 : ∀ (rg : Array Q 33#usize) (part : Array Q 31#usize) (prec : Q) (bit : Usize),
      CanonArrF rg → CanonArrF part → CanonF prec → bit.val ≤ 30 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 openings.z openings.succ_z rg part prec bit =
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 openings.z openings.succ_z rg part prec bit ∧
      ∀ res, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1 openings.z openings.succ_z rg part prec bit = Result.ok res →
        CanonArrF res.1 ∧ CanonF res.2 := by
    intro rg part prec bit hrg hpart hprec hbit
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1
    apply loop_wf_eq_post
      (meas := fun s : Array Q 31#usize × Q × Usize => 30 - s.2.2.val)
      (I := fun s => CanonArrF s.1 ∧ CanonF s.2.1 ∧ s.2.2.val ≤ 30)
      (Post := fun res : Array Q 31#usize × Q => CanonArrF res.1 ∧ CanonF res.2)
    · rintro ⟨pt, pc, bc⟩ ⟨hptc, hpcc, hbc⟩
      dsimp only at hptc hpcc hbc
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24_loop1.body
      by_cases hlt : bc.val < 30
      · have hcond : bc < 30#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hb1 : (Std.Usize.wrapping_add bc 1#usize).val = bc.val + 1 :=
          usize_add_val_of_lt bc 1#usize (by change bc.val + 1 ≤ Usize.max; omega)
        have hshl : (Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 bc)).val < 2147483647 := by
          have hbc32 : (UScalar.cast .U32 bc).val = bc.val := by
            simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (by change bc.val < 4294967296; omega)
          change ((1#u32).bv <<< ((UScalar.cast .U32 bc).val % 32)).toNat < 2147483647
          rw [hbc32, Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft, UScalar.bv_toNat,
            UScalar.ofNatCore_val_eq, Nat.shiftLeft_eq, one_mul]
          have hpow : 2 ^ bc.val < 2 ^ 30 := Nat.pow_lt_pow_right (by decide) hlt
          rw [Nat.mod_eq_of_lt (by change 2 ^ bc.val < 4294967296; omega)]
          change 2 ^ bc.val < 2147483647; omega
        refine bind_eq_post (P := fun p => CanonF p.1 ∧ CanonF p.2) ?_ ?_
        · split_ifs
          · refine ⟨rfl, ?_⟩
            simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
            refine bind_post_only (Array.index_usize openings.z _) (array_index_allP hz _) fun q hq => ?_
            refine bind_post_only (Array.index_usize rg _) (array_index_allP hrg _) fun q1 hq1 => ?_
            intro p hp; rw [Result.ok.injEq] at hp; subst hp; exact ⟨hq, hq1⟩
          · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
            apply bind_same_post (Array.index_usize openings.z _) (array_index_allP hz _); intro v hv
            apply bind_eq_post (Quintic_square_eq_canon v hv); intro q hq
            apply bind_eq_post (Quintic_sub_eq_canon q v hq hv); intro q1 hq1
            finish_ok'; exact ⟨hv, hq1⟩
          · refine ⟨rfl, ?_⟩
            simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
            refine bind_post_only (Array.index_usize openings.succ_z _) (array_index_allP hsz _) fun q hq => ?_
            refine bind_post_only (Array.index_usize rg _) (array_index_allP hrg _) fun q1 hq1 => ?_
            intro p hp; rw [Result.ok.injEq] at hp; subst hp; exact ⟨hq, hq1⟩
          · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
            apply bind_same_post (Array.index_usize openings.succ_z _) (array_index_allP hsz _); intro v hv
            apply bind_eq_post (Quintic_square_eq_canon v hv); intro q hq
            apply bind_eq_post (Quintic_sub_eq_canon q v hq hv); intro q1 hq1
            finish_ok'; exact ⟨hv, hq1⟩
        · rintro ⟨v, sq⟩ ⟨hv, hsq⟩
          dsimp only at hv hsq
          apply bind_same_post (Array.update pt bc sq) (array_update_allP hptc bc hsq); intro a2 ha2
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
          apply bind_eq_post (Quintic_mul_m31_eq_canon v _ hv hshl); intro q hq
          apply bind_eq_post (Quintic_add_eq_canon pc q hpcc hq); intro pc1 hpc1
          finish_ok'; exact ⟨⟨ha2, hpc1, by omega⟩, by omega⟩
      · have hnot : ¬ (bc < 30#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok'; exact ⟨hptc, hpcc⟩
    · exact ⟨hpart, hprec, hbit⟩
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_value_lanes_24
  rw [eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK,
    eq_aspis_core_field_quintic_Quintic_ZERO]
  apply bind_same_post (Array.index_usize sel.high _) (array_index_allP hsel.1 _); intro q hq
  apply bind_same_post (Array.index_usize sel.low 0#usize) (array_index_allP hsel.2 0#usize); intro q1 hq1
  apply bind_same_post (Array.index_usize sel.low 2#usize) (array_index_allP hsel.2 2#usize); intro q2 hq2
  apply bind_eq_post (Quintic_add_eq_canon q1 q2 hq1 hq2); intro q3 hq3
  apply bind_same_post (Array.index_usize sel.low 4#usize) (array_index_allP hsel.2 4#usize); intro q4 hq4
  apply bind_eq_post (Quintic_add_eq_canon q3 q4 hq3 hq4); intro q5 hq5
  apply bind_eq_post (Quintic_mul_eq_canon q q5 hq hq5); intro rsel hrsel
  apply bind_eq_post (hloop0 (Array.repeat 33#usize _) 0#usize (array_repeat_allP 33#usize Quintic_ZERO_canon) (by decide))
  rintro ⟨op1, rng1⟩ ⟨hop1, hrng1⟩
  dsimp only at hop1 hrng1; subst op1
  apply bind_eq_post (reconstruct_10_24_eq_canon openings.z hz); intro q6 hq6
  apply bind_eq_post (reconstruct_10_24_eq_canon openings.succ_z hsz); intro q7 hq7
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_eq_post (Quintic_mul_m31_eq_canon q7 _ hq7 (by decide)); intro q8 hq8
  apply bind_eq_post (Quintic_add_eq_canon q6 q8 hq6 hq8); intro q9 hq9
  apply bind_eq_post (reconstruct_10_24_eq_canon openings.xor12_z hxz)
  intro q10 hq10
  apply bind_eq_post (Quintic_mul_m31_eq_canon q10 _ hq10 (by decide)); intro q11 hq11
  apply bind_eq_post (Quintic_add_eq_canon q9 q11 hq9 hq11); intro rec hrec
  apply bind_same_post (Array.index_usize openings.z 10#usize) (array_index_allP hz 10#usize); intro q12 hq12
  apply bind_eq_post (Quintic_sub_eq_canon q12 rec hq12 hrec); intro q13 hq13
  apply bind_same_post (Array.update rng1 30#usize q13) (array_update_allP hrng1 30#usize hq13); intro rng2 hrng2
  apply bind_same_post (Array.index_usize openings.succ_z 10#usize) (array_index_allP hsz 10#usize); intro q14 hq14
  apply bind_same_post (Array.update rng2 31#usize q14) (array_update_allP hrng2 31#usize hq14); intro rng3 hrng3
  apply bind_same_post (Array.index_usize openings.xor12_z 10#usize) (array_index_allP hxz 10#usize); intro q15 hq15
  apply bind_same_post (Array.update rng3 32#usize q15) (array_update_allP hrng3 32#usize hq15); intro rng4 hrng4
  apply bind_eq_post (add_preweighted_shared_eq_canon packed 48#usize (Array.to_slice rng4) rsel hpk (by rw [to_slice_val]; exact hrng4) hrsel); intro pk1 hpk1
  apply bind_eq_post (Selectors24_row_eq_canon sel _ hsel); intro csel hcsel
  apply bind_eq_post (hloop1 rng4 (Array.repeat 31#usize _) _ 0#usize hrng4
    (array_repeat_allP 31#usize Quintic_ZERO_canon) Quintic_ZERO_canon (by decide))
  rintro ⟨part1, prec⟩ ⟨hpart1, hprec⟩
  apply bind_same_post (Array.index_usize openings.z 2#usize) (array_index_allP hz 2#usize); intro q16 hq16
  apply bind_eq_post (Quintic_sub_eq_canon q16 prec hq16 hprec); intro q17 hq17
  apply bind_same_post (Array.update part1 30#usize q17) (array_update_allP hpart1 30#usize hq17); intro part2 hpart2
  apply bind_eq_post (add_preweighted_shared_eq_canon pk1 48#usize (Array.to_slice part2) csel hpk1 (by rw [to_slice_val]; exact hpart2) hcsel); intro pk2 hpk2
  apply bind_same_post (Array.index_usize openings.z 0#usize) (array_index_allP hz 0#usize); intro q18 hq18
  apply bind_same_post (Array.index_usize openings.z 1#usize) (array_index_allP hz 1#usize); intro q19 hq19
  apply bind_eq_post (Quintic_sub_eq_canon q18 q19 hq18 hq19); intro q20 hq20
  apply bind_eq_post (Quintic_sub_eq_canon q20 q16 hq20 hq16); intro q21 hq21
  apply bind_eq_post (Quintic_mul_eq_canon csel q21 hcsel hq21); intro q22 hq22
  apply bind_same_post (Array.index_usize openings.succ_z 0#usize) (array_index_allP hsz 0#usize); intro q23 hq23
  apply bind_same_post (Array.index_usize openings.succ_z 1#usize) (array_index_allP hsz 1#usize); intro q24 hq24
  apply bind_eq_post (Quintic_sub_eq_canon q23 q24 hq23 hq24); intro q25 hq25
  apply bind_eq_post (lift_m31_eq_canon fee hfee); intro q26 hq26
  apply bind_eq_post (Quintic_sub_eq_canon q25 q26 hq25 hq26); intro q27 hq27
  apply bind_eq_post (Quintic_mul_eq_canon csel q27 hcsel hq27); intro q28 hq28
  have hv2 : AllP CanonF (Array.to_slice (Array.make 2#usize [q22, q28])).val := by
    rw [to_slice_val]; exact array_make_allP 2#usize [q22, q28] (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
  exact add_preweighted_eq_canon pk2 81#usize _ hpk2 hv2

theorem add_occupancy_lanes_24_eq_canon (packed : Array Q 24#usize)
    (variant : AspisV2.aspis_statement.pool_v1.f5w24_copy.Variant24)
    (z : Array Q 24#usize) (sel : Sel24)
    (hpk : CanonArrF packed) (hz : CanonArrF z) (hsel : CanonSel24 sel) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 packed variant z sel =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 packed variant z sel ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24 packed variant z sel = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_occupancy_lanes_24
  rw [eq_aspis_statement_pool_v1_f5w24_terminal_VALUE_AUX_BLOCK,
    eq_aspis_core_field_quintic_Quintic_ONE]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_eq_post (Selectors24_row_eq_canon sel _ hsel); intro inp hinp
  apply bind_same_post (Array.index_usize z 0#usize) (array_index_allP hz 0#usize); intro occ hocc
  apply bind_eq_post (Quintic_sub_eq_canon occ _ hocc Quintic_ONE_canon); intro q hq
  apply bind_eq_post (Quintic_mul_eq_canon occ q hocc hq); intro q1 hq1
  apply bind_same_post (Array.index_usize z 1#usize) (array_index_allP hz 1#usize); intro q2 hq2
  apply bind_eq_post (Quintic_sub_eq_canon _ occ Quintic_ONE_canon hocc); intro q3 hq3
  apply bind_eq_post (Quintic_mul_eq_canon q2 q3 hq2 hq3); intro q4 hq4
  have hv2 : AllP CanonF (Array.to_slice (Array.make 2#usize [q1, q4])).val := by
    rw [to_slice_val]; exact array_make_allP 2#usize [q1, q4] (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)
  exact add_preweighted_shared_eq_canon packed 0#usize _ inp hpk hv2 hinp

private theorem pair_empty_roots_24_canon :
    AllP CanonDig10 AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val := by
  have hb : AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.all
      (fun d => d.val.all (fun m => decide (m.val < 2147483647))) = true := by
    unfold AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24
    simp only [Array.make_val]
    decide
  intro d hd m hm
  have hd' := List.all_eq_true.mp hb d hd
  show m.val < 2147483647
  exact of_decide_eq_true (List.all_eq_true.mp hd' m hm)

private def DotsRel (n : ℕ) (d9 : Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize)
    (d5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize) : Prop :=
  ∀ i < 10, ∃ s9 s5, d9.val[i]? = some s9 ∧ d5.val[i]? = some s5 ∧
    s9.count.val ≤ n ∧ ScalarDotRel s9 s5

private theorem push_digest_rel {n : ℕ} (hn : n + 1 < 4294967296)
    {d9 : Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize}
    {d5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize}
    (hrel : DotsRel n d9 d5) {h : Q} {d : Dig10} (hh : CanonF h) (hd : CanonDig10 d) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest d9 h d = Result.ok d9' ∧
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest d5 h d = Result.ok d5' ∧
      DotsRel (n + 1) d9' d5' := by
  have hmax := usize_max_ge_32
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop
  apply loop_wf_rel_ok
    (meas := fun s : Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize × Usize => 10 - s.2.val)
    (Rel := fun s1 s2 => s1.2 = s2.2 ∧ s1.2.val ≤ 10 ∧
      ∀ k < 10, ∃ x9 x5, s1.1.val[k]? = some x9 ∧ s2.1.val[k]? = some x5 ∧
        x9.count.val ≤ (if k < s1.2.val then n + 1 else n) ∧ ScalarDotRel x9 x5)
    (Post := DotsRel (n + 1))
  · rintro ⟨a9, i⟩ ⟨a5, i2⟩ ⟨rfl, hile, hinv⟩
    dsimp only at hile hinv
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest_loop.body
    by_cases hlt : i.val < 10
    · have hcond : i < 10#usize := hlt
      obtain ⟨s9, s5, hs9, hs5, hcnt, hsr⟩ := hinv i.val hlt
      rw [if_neg (by omega)] at hcnt
      have hlen9 : i.val < a9.val.length := by rw [a9.property]; exact hlt
      have hlen5 : i.val < a5.val.length := by rw [a5.property]; exact hlt
      have him9 : Array.index_mut_usize a9 i = Result.ok (s9, a9.set i) := by
        unfold Array.index_mut_usize; rw [array_index_of_getElem? a9 i hs9]; simp only [Aeneas.Std.bind_tc_ok]
      have him5 : Array.index_mut_usize a5 i = Result.ok (s5, a5.set i) := by
        unfold Array.index_mut_usize; rw [array_index_of_getElem? a5 i hs5]; simp only [Aeneas.Std.bind_tc_ok]
      have hdlen : i.val < d.val.length := by rw [d.property]; exact hlt
      let m := d.val[i.val]'hdlen
      have hdm : Array.index_usize d i = Result.ok m := array_index_of_lt d i hdlen
      have cm : m.val < 2147483647 := array_index_allP hd i m hdm
      obtain ⟨s9', s5', hp9, hp5, hs9c', hsr'⟩ := ScalarDot_push_rel hsr (by omega) hh cm
      have hcnt' : s9'.count.val ≤ n + 1 := by omega
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val_of_lt i 1#usize (by change i.val + 1 ≤ Usize.max; omega)
      left
      refine ⟨(a9.set i s9', Std.Usize.wrapping_add i 1#usize), (a5.set i s5', Std.Usize.wrapping_add i 1#usize),
        ?_, ?_, ⟨rfl, by dsimp; omega, ?_⟩, by dsimp; omega⟩
      · simp only [hcond, ↓reduceIte, him9, hdm, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        change (do let sd1 ← AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push s9 h m
                   Result.ok (ControlFlow.cont (a9.set i sd1, Std.Usize.wrapping_add i 1#usize))) = _
        rw [hp9]; simp only [Aeneas.Std.bind_tc_ok]
      · simp only [hcond, ↓reduceIte, him5, hdm, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        change (do let sd1 ← AspisV2.aspis_core.field.quintic.ScalarDot.push s5 h m
                   Result.ok (ControlFlow.cont (a5.set i sd1, Std.Usize.wrapping_add i 1#usize))) = _
        rw [hp5]; simp only [Aeneas.Std.bind_tc_ok]
      · intro k hk
        dsimp only; rw [Array.set_val_eq, Array.set_val_eq, hi1]
        by_cases hki : k = i.val
        · subst hki
          refine ⟨s9', s5', by rw [List.getElem?_set_self hlen9], by rw [List.getElem?_set_self hlen5],
            by rw [if_pos (by omega)]; exact hcnt', hsr'⟩
        · obtain ⟨x9, x5, hx9, hx5, hxc, hxr⟩ := hinv k hk
          refine ⟨x9, x5, by rw [List.getElem?_set_ne (Ne.symm hki)]; exact hx9,
            by rw [List.getElem?_set_ne (Ne.symm hki)]; exact hx5, ?_, hxr⟩
          by_cases hkl : k < i.val
          · rw [if_pos hkl] at hxc; rw [if_pos (by omega)]; exact hxc
          · rw [if_neg hkl] at hxc; rw [if_neg (by omega)]; exact hxc
    · have hnot : ¬ (i < 10#usize) := hlt
      right
      refine ⟨a9, a5, by simp [hnot], by simp [hnot], fun k hk => ?_⟩
      obtain ⟨x9, x5, hx9, hx5, hxc, hxr⟩ := hinv k hk
      rw [if_pos (by omega)] at hxc
      exact ⟨x9, x5, hx9, hx5, hxc, hxr⟩
  · refine ⟨rfl, by dsimp; decide, fun k hk => ?_⟩
    obtain ⟨x9, x5, hx9, hx5, hxc, hxr⟩ := hrel k hk
    exact ⟨x9, x5, hx9, hx5, by simp [hxc], hxr⟩

private theorem finish_bucket_rel
    (pk : Array Q 24#usize) (low h_sum : Q)
    {n : ℕ} {d9 : Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize}
    {d5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize}
    (z : Array Q 24#usize) (start : Usize)
    (hpk : CanonArrF pk) (hlow : CanonF low) (hhs : CanonF h_sum) (hz : CanonArrF z) (hd : DotsRel n d9 d5) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket pk low h_sum d9 z start =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket pk low h_sum d5 z start ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket pk low h_sum d9 z start = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket
  rw [eq_aspis_core_field_quintic_Quintic_ZERO]
  obtain ⟨plow9, plow5, hpl9, hpl5, hplow⟩ := Prepared_new_rel_canon low hlow
  simp only [hpl9, hpl5, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_post _ (array_index_range_allP hz _ _); intro s hs
  apply bind_eq_post (pack_base4_eq_canon s hs); intro z0 hz0
  apply bind_same_post _ (array_index_range_allP hz _ _); intro s1 hs1
  apply bind_eq_post (pack_base4_eq_canon s1 hs1); intro z1 hz1
  apply bind_same_post (Array.index_usize z _) (array_index_allP hz _); intro q hq
  apply bind_same_post (Array.index_usize z _) (array_index_allP hz _); intro q1 hq1
  have hz2s : AllP CanonF (Array.to_slice (Array.make 4#usize [q, q1, AspisV2.aspis_core.field.quintic.Quintic.ZERO, AspisV2.aspis_core.field.quintic.Quintic.ZERO])).val := by
    rw [to_slice_val]; exact array_make_allP 4#usize _ (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hq
      · exact hq1
      · exact Quintic_ZERO_canon
      · exact Quintic_ZERO_canon)
  apply bind_eq_post (pack_base4_eq_canon _ hz2s); intro z2 hz2
  have hidx_fin : ∀ (idx : Usize), idx.val < 10 →
      ∃ s9 s5 r, Array.index_usize d9 idx = Result.ok s9 ∧ Array.index_usize d5 idx = Result.ok s5 ∧
        AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish s9 = Result.ok r ∧
        AspisV2.aspis_core.field.quintic.ScalarDot.finish s5 = Result.ok r ∧ CanonF r := by
    intro idx hidx
    obtain ⟨s9, s5, hs9, hs5, _, hsr⟩ := hd idx.val hidx
    obtain ⟨r, hr9, hr5, cr⟩ := ScalarDot_finish_eq hsr
    exact ⟨s9, s5, r, array_index_of_getElem? d9 idx hs9, array_index_of_getElem? d5 idx hs5, hr9, hr5, cr⟩
  obtain ⟨_, _, r0, i90, i50, f90, f50, cr0⟩ := hidx_fin 0#usize (by decide)
  obtain ⟨_, _, r1, i91, i51, f91, f51, cr1⟩ := hidx_fin 1#usize (by decide)
  obtain ⟨_, _, r2, i92, i52, f92, f52, cr2⟩ := hidx_fin 2#usize (by decide)
  obtain ⟨_, _, r3, i93, i53, f93, f53, cr3⟩ := hidx_fin 3#usize (by decide)
  obtain ⟨_, _, r4, i94, i54, f94, f54, cr4⟩ := hidx_fin 4#usize (by decide)
  obtain ⟨_, _, r5, i95, i55, f95, f55, cr5⟩ := hidx_fin 5#usize (by decide)
  obtain ⟨_, _, r6, i96, i56, f96, f56, cr6⟩ := hidx_fin 6#usize (by decide)
  obtain ⟨_, _, r7, i97, i57, f97, f57, cr7⟩ := hidx_fin 7#usize (by decide)
  obtain ⟨_, _, r8, i98, i58, f98, f58, cr8⟩ := hidx_fin 8#usize (by decide)
  obtain ⟨_, _, r9, i99, i59, f99, f59, cr9⟩ := hidx_fin 9#usize (by decide)
  have he0s : AllP CanonF (Array.to_slice (Array.make 4#usize [r0, r1, r2, r3])).val := by
    rw [to_slice_val]; exact array_make_allP 4#usize _ (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  have he1s : AllP CanonF (Array.to_slice (Array.make 4#usize [r4, r5, r6, r7])).val := by
    rw [to_slice_val]; exact array_make_allP 4#usize _ (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  have he2s : AllP CanonF (Array.to_slice (Array.make 4#usize [r8, r9, AspisV2.aspis_core.field.quintic.Quintic.ZERO, AspisV2.aspis_core.field.quintic.Quintic.ZERO])).val := by
    rw [to_slice_val]; exact array_make_allP 4#usize _ (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact cr8
      · exact cr9
      · exact Quintic_ZERO_canon
      · exact Quintic_ZERO_canon)
  simp only [i90, i50, f90, f50, i91, i51, f91, f51, i92, i52, f92, f52, i93, i53, f93, f53,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_eq_post (pack_base4_eq_canon _ he0s); intro e0 he0
  simp only [i94, i54, f94, f54, i95, i55, f95, f55, i96, i56, f96, f56, i97, i57, f97, f57,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_eq_post (pack_base4_eq_canon _ he1s); intro e1 he1
  simp only [i98, i58, f98, f58, i99, i59, f99, f59, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_eq_post (pack_base4_eq_canon _ he2s); intro e2 he2
  apply bind_same_post (Array.index_usize pk 21#usize) (array_index_allP hpk 21#usize); intro q12 hq12
  apply bind_eq_post (Quintic_mul_eq_canon h_sum z0 hhs hz0); intro q13 hq13
  apply bind_eq_post (Quintic_sub_eq_canon q13 e0 hq13 he0); intro q14 hq14
  apply bind_eq_post (Prepared_mul_eq_canon_rel plow9 plow5 q14 hplow hq14); intro q15 hq15
  apply bind_eq_post (Quintic_add_eq_canon q12 q15 hq12 hq15); intro q16 hq16
  apply bind_same_post (Array.update pk 21#usize q16) (array_update_allP hpk 21#usize hq16); intro pk1 hpk1
  apply bind_same_post (Array.index_usize pk1 22#usize) (array_index_allP hpk1 22#usize); intro q17 hq17
  apply bind_eq_post (Quintic_mul_eq_canon h_sum z1 hhs hz1); intro q18 hq18
  apply bind_eq_post (Quintic_sub_eq_canon q18 e1 hq18 he1); intro q19 hq19
  apply bind_eq_post (Prepared_mul_eq_canon_rel plow9 plow5 q19 hplow hq19); intro q20 hq20
  apply bind_eq_post (Quintic_add_eq_canon q17 q20 hq17 hq20); intro q21 hq21
  apply bind_same_post (Array.update pk1 22#usize q21) (array_update_allP hpk1 22#usize hq21); intro pk2 hpk2
  apply bind_same_post (Array.index_usize pk2 23#usize) (array_index_allP hpk2 23#usize); intro q22 hq22
  apply bind_eq_post (Quintic_mul_eq_canon h_sum z2 hhs hz2); intro q23 hq23
  apply bind_eq_post (Quintic_sub_eq_canon q23 e2 hq23 he2); intro q24 hq24
  apply bind_eq_post (Prepared_mul_eq_canon_rel plow9 plow5 q24 hplow hq24); intro q25 hq25
  apply bind_eq_post (Quintic_add_eq_canon q22 q25 hq22 hq25); intro q26 hq26
  exact ⟨rfl, array_update_allP hpk2 23#usize hq26⟩

private theorem scalar_dot_from_fn_init
    (inst9 : core.ops.function.FnMut Unit Usize AspisV2Pin8.aspis_core.field.quintic.ScalarDot)
    (inst5 : core.ops.function.FnMut Unit Usize AspisV2.aspis_core.field.quintic.ScalarDot)
    (hcall9 : ∀ i : Usize, inst9.call_mut () i =
      (do let sd ← AspisV2Pin8.aspis_core.field.quintic.ScalarDot.new; Result.ok (sd, ())))
    (hcall5 : ∀ i : Usize, inst5.call_mut () i =
      (do let sd ← AspisV2.aspis_core.field.quintic.ScalarDot.new; Result.ok (sd, ()))) :
    ∃ arr9 arr5,
      core.array.from_fn 10#usize inst9 () = Result.ok arr9 ∧
      core.array.from_fn 10#usize inst5 () = Result.ok arr5 ∧
      DotsRel 0 arr9 arr5 := by
  obtain ⟨d0n, d0o, hd0n, hd0o, hd0c, hr0⟩ := ScalarDot_new_rel
  have hd0cv : d0n.count.val = 0 := by rw [hd0c]; rfl
  have hspec9 := core.array.from_fn.spec_stateless 10#usize inst9 ()
    (post := fun _ p => p.2 = () ∧ p.1 = d0n)
    (by intro i _; rw [hcall9 i, hd0n, Aeneas.Std.bind_ok]; exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, rfl⟩)
    (fun _ _ hp => hp.1)
  have hspec5 := core.array.from_fn.spec_stateless 10#usize inst5 ()
    (post := fun _ p => p.2 = () ∧ p.1 = d0o)
    (by intro i _; rw [hcall5 i, hd0o, Aeneas.Std.bind_ok]; exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, rfl⟩)
    (fun _ _ hp => hp.1)
  cases h9 : core.array.from_fn 10#usize inst9 () with
  | vis e k => rw [h9, Aeneas.Std.WP.spec_vis] at hspec9; exact False.elim hspec9
  | div => rw [h9, Aeneas.Std.WP.spec_div] at hspec9; exact False.elim hspec9
  | ret arr9 =>
    cases h5 : core.array.from_fn 10#usize inst5 () with
    | vis e k => rw [h5, Aeneas.Std.WP.spec_vis] at hspec5; exact False.elim hspec5
    | div => rw [h5, Aeneas.Std.WP.spec_div] at hspec5; exact False.elim hspec5
    | ret arr5 =>
      rw [h9, Aeneas.Std.WP.spec_ok] at hspec9
      rw [h5, Aeneas.Std.WP.spec_ok] at hspec5
      refine ⟨arr9, arr5, rfl, rfl, fun k hk => ?_⟩
      have hlt9 : k < arr9.val.length := by rw [arr9.property]; exact hk
      have hlt5 : k < arr5.val.length := by rw [arr5.property]; exact hk
      have hg9 := (hspec9 k hlt9).2
      have hg5 := (hspec5 k hlt5).2
      dsimp only at hg9 hg5
      refine ⟨arr9.val[k], arr5.val[k], List.getElem?_eq_getElem hlt9, List.getElem?_eq_getElem hlt5, ?_, ?_⟩
      · rw [hg9]; omega
      · rw [hg9, hg5]; exact hr0

theorem add_public_digest_lanes_24_eq_canon (packed : Array Q 24#usize)
    (stmt : Stmt24) (z : Array Q 24#usize) (sel : Sel24)
    (hpk : CanonArrF packed) (hstmt : CanonStmtDigests stmt) (hz : CanonArrF z) (hsel : CanonSel24 sel) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 packed stmt z sel =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 packed stmt z sel ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 packed stmt z sel = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  have hloop_rel : ∀ (bs cs : Q)
      (bd9 cd9 : Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize)
      (bd5 cd5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize) (lv : Usize),
      CanonF bs → CanonF cs → lv.val ≤ 20 →
      DotsRel lv.val bd9 bd5 → DotsRel lv.val cd9 cd5 →
      ∃ bs' cs' bd9' bd5' cd9' cd5',
        AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop
          sel.high stmt.transition.live_snapshot.next_pair_index stmt.transition.live_snapshot.frontier
          bs cs bd9 cd9 lv = Result.ok (bs', cs', bd9', cd9') ∧
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop
          sel.high stmt.transition.live_snapshot.next_pair_index stmt.transition.live_snapshot.frontier
          bs cs bd5 cd5 lv = Result.ok (bs', cs', bd5', cd5') ∧
        CanonF bs' ∧ CanonF cs' ∧ DotsRel 20 bd9' bd5' ∧ DotsRel 20 cd9' cd5' := by
    intro bs cs bd9 cd9 bd5 cd5 lv hbs hcs hlv hbd hcd
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop
    have hres := loop_wf_rel_ok
      (meas := fun s : Q × Q × Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize ×
          Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize × Usize => 20 - s.2.2.2.2.val)
      (Rel := fun s1 s2 => s1.1 = s2.1 ∧ s1.2.1 = s2.2.1 ∧ s1.2.2.2.2 = s2.2.2.2.2 ∧
        CanonF s1.1 ∧ CanonF s1.2.1 ∧ s1.2.2.2.2.val ≤ 20 ∧
        DotsRel s1.2.2.2.2.val s1.2.2.1 s2.2.2.1 ∧ DotsRel s1.2.2.2.2.val s1.2.2.2.1 s2.2.2.2.1)
      (Post := fun r1 r2 => r1.1 = r2.1 ∧ r1.2.1 = r2.2.1 ∧
        CanonF r1.1 ∧ CanonF r1.2.1 ∧ DotsRel 20 r1.2.2.1 r2.2.2.1 ∧ DotsRel 20 r1.2.2.2 r2.2.2.2)
      (fun s => AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body
        sel.high stmt.transition.live_snapshot.next_pair_index stmt.transition.live_snapshot.frontier
        s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
      (fun s => AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body
        sel.high stmt.transition.live_snapshot.next_pair_index stmt.transition.live_snapshot.frontier
        s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
      (by
        rintro ⟨b9, c9, bd9c, cd9c, lvc⟩ ⟨b5, c5, bd5c, cd5c, lv5⟩ ⟨rfl, rfl, rfl, hb9, hc9, hlvc, hbdc, hcdc⟩
        dsimp only at hb9 hc9 hlvc hbdc hcdc
        unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body
          AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop.body
        rw [eq_aspis_statement_poseidon24_PAIR_EMPTY_ROOTS_24]
        by_cases hlt : lvc.val < 20
        · have hcond : lvc < 20#usize := hlt
          have h34 : (Std.Usize.wrapping_add 34#usize lvc).val = 34 + lvc.val :=
            usize_add_val_of_lt 34#usize lvc (by change 34 + lvc.val ≤ Usize.max; omega)
          have hlen_hi : (Std.Usize.wrapping_add 34#usize lvc).val < sel.high.val.length := by
            rw [sel.high.property]; change (Std.Usize.wrapping_add 34#usize lvc).val < 64; omega
          let h := sel.high.val[(Std.Usize.wrapping_add 34#usize lvc).val]'hlen_hi
          have hh_eq : Array.index_usize sel.high (Std.Usize.wrapping_add 34#usize lvc) = Result.ok h :=
            array_index_of_lt sel.high _ hlen_hi
          have ch : CanonF h := array_index_allP hsel.1 _ h hh_eq
          have hlv1 : (Std.Usize.wrapping_add lvc 1#usize).val = lvc.val + 1 :=
            usize_add_val_of_lt lvc 1#usize (by change lvc.val + 1 ≤ Usize.max; omega)
          by_cases hbit : (Std.U64.wrapping_shr stmt.transition.live_snapshot.next_pair_index (UScalar.cast .U32 lvc) &&& 1#u64) = 0#u64
          · obtain ⟨heqb, b2, hb2n, cb2'⟩ := Quintic_add_eq_of_canon b9 h ((canonF_iff_canon5 b9).mp hb9) ((canonF_iff_canon5 h).mp ch)
            have hb2o : AspisV2.aspis_core.field.quintic.Quintic.add b9 h = Result.ok b2 := by rw [← heqb]; exact hb2n
            have cb2 : CanonF b2 := (canonF_iff_canon5 b2).mpr cb2'
            have hper_len : lvc.val < AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val.length := by
              rw [AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.property]; change lvc.val < 21; omega
            let a2 := AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24.val[lvc.val]'hper_len
            have ha2_eq : Array.index_usize AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvc = Result.ok a2 :=
              array_index_of_lt AspisV2.aspis_statement.poseidon24.PAIR_EMPTY_ROOTS_24 lvc hper_len
            have ca2 : CanonDig10 a2 := array_index_allP pair_empty_roots_24_canon lvc a2 ha2_eq
            obtain ⟨bd9', bd5', hp9, hp5, hbd'⟩ := push_digest_rel (by omega) hbdc ch ca2
            left
            refine ⟨(b2, c9, bd9', cd9c, Std.Usize.wrapping_add lvc 1#usize),
              (b2, c9, bd5', cd5c, Std.Usize.wrapping_add lvc 1#usize), ?_, ?_,
              ⟨rfl, rfl, rfl, cb2, hc9, by dsimp; omega, by dsimp; rw [hlv1]; exact hbd',
                by dsimp; rw [hlv1]; intro k hk; obtain ⟨x9, x5, hx9, hx5, hxc, hxr⟩ := hcdc k hk; exact ⟨x9, x5, hx9, hx5, by omega, hxr⟩⟩,
              by dsimp; omega⟩
            · simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
              rw [hh_eq]; simp only [hbit, ↓reduceIte, Aeneas.Std.bind_ok, hb2n, ha2_eq, hp9]; rfl
            · simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
              rw [hh_eq]; simp only [hbit, ↓reduceIte, Aeneas.Std.bind_ok, hb2o, ha2_eq, hp5]; rfl
          · obtain ⟨heqc, c2, hc2n, cc2'⟩ := Quintic_add_eq_of_canon c9 h ((canonF_iff_canon5 c9).mp hc9) ((canonF_iff_canon5 h).mp ch)
            have hc2o : AspisV2.aspis_core.field.quintic.Quintic.add c9 h = Result.ok c2 := by rw [← heqc]; exact hc2n
            have cc2 : CanonF c2 := (canonF_iff_canon5 c2).mpr cc2'
            have hf_len : lvc.val < stmt.transition.live_snapshot.frontier.val.length := by
              rw [stmt.transition.live_snapshot.frontier.property]; change lvc.val < 20; exact hlt
            let a2 := stmt.transition.live_snapshot.frontier.val[lvc.val]'hf_len
            have ha2_eq : Array.index_usize stmt.transition.live_snapshot.frontier lvc = Result.ok a2 :=
              array_index_of_lt stmt.transition.live_snapshot.frontier lvc hf_len
            have ca2 : CanonDig10 a2 := array_index_allP hstmt.2.2.2 lvc a2 ha2_eq
            obtain ⟨cd9', cd5', hp9, hp5, hcd'⟩ := push_digest_rel (by omega) hcdc ch ca2
            left
            refine ⟨(b9, c2, bd9c, cd9', Std.Usize.wrapping_add lvc 1#usize),
              (b9, c2, bd5c, cd5', Std.Usize.wrapping_add lvc 1#usize), ?_, ?_,
              ⟨rfl, rfl, rfl, hb9, cc2, by dsimp; omega,
                by dsimp; rw [hlv1]; intro k hk; obtain ⟨x9, x5, hx9, hx5, hxc, hxr⟩ := hbdc k hk; exact ⟨x9, x5, hx9, hx5, by omega, hxr⟩,
                by dsimp; rw [hlv1]; exact hcd'⟩,
              by dsimp; omega⟩
            · simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
              rw [hh_eq]; simp only [hbit, ↓reduceIte, Aeneas.Std.bind_ok, hc2n, ha2_eq, hp9]; rfl
            · simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
              rw [hh_eq]; simp only [hbit, ↓reduceIte, Aeneas.Std.bind_ok, hc2o, ha2_eq, hp5]; rfl
        · have hnot : ¬ (lvc < 20#usize) := hlt
          have hlv20 : lvc.val = 20 := by omega
          right
          refine ⟨(b9, c9, bd9c, cd9c), (b9, c9, bd5c, cd5c), by simp [hnot], by simp [hnot],
            ⟨rfl, rfl, hb9, hc9, hlv20 ▸ hbdc, hlv20 ▸ hcdc⟩⟩)
      (bs, cs, bd9, cd9, lv) (bs, cs, bd5, cd5, lv) ⟨rfl, rfl, rfl, hbs, hcs, hlv, hbd, hcd⟩
    obtain ⟨⟨bs', cs', bd9', cd9'⟩, ⟨bs2, cs2, bd5', cd5'⟩, h9, h5, ⟨rfl, rfl, hbs', hcs', hbd', hcd'⟩⟩ := hres
    exact ⟨bs', cs', bd9', bd5', cd9', cd5', h9, h5, hbs', hcs', hbd', hcd'⟩
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24
  rw [eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_anchor_root,
    eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_nullifier,
    eq_aspis_statement_pool_v1_f5w24_terminal_bounded_append_carry,
    eq_aspis_core_field_quintic_Quintic_ZERO]
  apply bind_same_post (Array.index_usize sel.high 56#usize) (array_index_allP hsel.1 56#usize); intro q hq
  apply bind_same_post (Array.index_usize sel.high 26#usize) (array_index_allP hsel.1 26#usize); intro q1 hq1
  apply bind_eq_post (Quintic_add_eq_canon q q1 hq hq1); intro q2 hq2
  apply bind_same_post (Array.index_usize sel.high 31#usize) (array_index_allP hsel.1 31#usize); intro q3 hq3
  apply bind_eq_post (Quintic_add_eq_canon q2 q3 hq2 hq3); intro q4 hq4
  apply bind_same_post (Array.index_usize sel.high 53#usize) (array_index_allP hsel.1 53#usize); intro q5 hq5
  apply bind_eq_post (Quintic_add_eq_canon q4 q5 hq4 hq5); intro a_sum ha_sum
  obtain ⟨ad9_0, ad5_0, had9_0, had5_0, hrel0⟩ := scalar_dot_from_fn_init
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
    (fun _ => rfl) (fun _ => rfl)
  simp only [had9_0, had5_0, Aeneas.Std.bind_ok]
  have hanc_canon : ∀ a, AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root stmt.payment = Result.ok a → CanonDig10 a := by
    intro a ha; unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.anchor_root at ha
    cases hp : stmt.payment with
    | PrivateTransfer p => rw [hp] at ha; rw [Result.ok.injEq] at ha; subst ha; have := hstmt.1; rw [hp] at this; exact this.1
    | Withdrawal p => rw [hp] at ha; rw [Result.ok.injEq] at ha; subst ha; have := hstmt.1; rw [hp] at this; exact this.1
  have hnul_canon : ∀ a, AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier stmt.payment = Result.ok a → CanonDig10 a := by
    intro a ha; unfold AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier at ha
    cases hp : stmt.payment with
    | PrivateTransfer p => rw [hp] at ha; rw [Result.ok.injEq] at ha; subst ha; have := hstmt.1; rw [hp] at this; exact this.2.1
    | Withdrawal p => rw [hp] at ha; rw [Result.ok.injEq] at ha; subst ha; have := hstmt.1; rw [hp] at this; exact this.2.1
  apply bind_same_post _ hanc_canon; intro anc hanc
  obtain ⟨ad9_1, ad5_1, h9_1, h5_1, hrel1⟩ := push_digest_rel (by decide) hrel0 hq hanc
  simp only [h9_1, h5_1, Aeneas.Std.bind_ok]
  apply bind_same_post _ hnul_canon; intro nul hnul
  obtain ⟨ad9_2, ad5_2, h9_2, h5_2, hrel2⟩ := push_digest_rel (by decide) hrel1 hq1 hnul
  simp only [h9_2, h5_2, Aeneas.Std.bind_ok]
  have hpay := hstmt.1
  have hstep_pay : ∀ (asum1 : Q)
      (ad9_3 : Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize)
      (ad5_3 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize),
      CanonF asum1 → DotsRel 4 ad9_3 ad5_3 →
      ∀ (carry : Usize), ∃ asum2 ad9_5 ad5_5,
        (AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest ad9_3 q5 stmt.transition.candidate_afterstate.next_root >>= fun a_dots4 =>
          if carry < 20#usize then do
            let i ← lift (Std.Usize.wrapping_add 33#usize carry)
            let h ← Array.index_usize sel.high i
            let a_sum3 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.add asum1 h
            let a2 ← Array.index_usize stmt.transition.candidate_afterstate.next_frontier carry
            let a_dots6 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest a_dots4 h a2
            Result.ok (a_sum3, a_dots6)
          else Result.ok (asum1, a_dots4)) = Result.ok (asum2, ad9_5) ∧
        (AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest ad5_3 q5 stmt.transition.candidate_afterstate.next_root >>= fun a_dots4 =>
          if carry < 20#usize then do
            let i ← lift (Std.Usize.wrapping_add 33#usize carry)
            let h ← Array.index_usize sel.high i
            let a_sum3 ← AspisV2.aspis_core.field.quintic.Quintic.add asum1 h
            let a2 ← Array.index_usize stmt.transition.candidate_afterstate.next_frontier carry
            let a_dots6 ← AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.push_digest a_dots4 h a2
            Result.ok (a_sum3, a_dots6)
          else Result.ok (asum1, a_dots4)) = Result.ok (asum2, ad5_5) ∧
        CanonF asum2 ∧ DotsRel 6 ad9_5 ad5_5 := by
    intro asum1 ad9_3 ad5_3 casum1 hrel3 carry
    obtain ⟨ad9_4, ad5_4, h9_4, h5_4, hrel4⟩ := push_digest_rel (by decide) hrel3 hq5 hstmt.2.1
    by_cases hlt : carry.val < 20
    · have hcond : carry < 20#usize := hlt
      have h33 : (Std.Usize.wrapping_add 33#usize carry).val = 33 + carry.val :=
        usize_add_val_of_lt 33#usize carry (by change 33 + carry.val ≤ Usize.max; omega)
      have hlen_hi : (Std.Usize.wrapping_add 33#usize carry).val < sel.high.val.length := by
        rw [sel.high.property]; change (Std.Usize.wrapping_add 33#usize carry).val < 64; omega
      let h := sel.high.val[(Std.Usize.wrapping_add 33#usize carry).val]'hlen_hi
      have hh_eq : Array.index_usize sel.high (Std.Usize.wrapping_add 33#usize carry) = Result.ok h :=
        array_index_of_lt sel.high _ hlen_hi
      have ch : CanonF h := array_index_allP hsel.1 _ h hh_eq
      obtain ⟨heqa, as3, has3n, cas3'⟩ := Quintic_add_eq_of_canon asum1 h ((canonF_iff_canon5 asum1).mp casum1) ((canonF_iff_canon5 h).mp ch)
      have has3o : AspisV2.aspis_core.field.quintic.Quintic.add asum1 h = Result.ok as3 := by rw [← heqa]; exact has3n
      have cas3 : CanonF as3 := (canonF_iff_canon5 as3).mpr cas3'
      have hnf_len : carry.val < stmt.transition.candidate_afterstate.next_frontier.val.length := by
        rw [stmt.transition.candidate_afterstate.next_frontier.property]; change carry.val < 20; exact hlt
      let a2 := stmt.transition.candidate_afterstate.next_frontier.val[carry.val]'hnf_len
      have ha2_eq : Array.index_usize stmt.transition.candidate_afterstate.next_frontier carry = Result.ok a2 :=
        array_index_of_lt stmt.transition.candidate_afterstate.next_frontier carry hnf_len
      have ca2 : CanonDig10 a2 := array_index_allP hstmt.2.2.1 carry a2 ha2_eq
      obtain ⟨ad9_6, ad5_6, h9_6, h5_6, hrel6⟩ := push_digest_rel (by decide) hrel4 ch ca2
      refine ⟨as3, ad9_6, ad5_6, ?_, ?_, cas3, hrel6⟩
      · simp only [h9_4, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, hcond, ↓reduceIte, Aeneas.Std.lift]
        rw [hh_eq]; simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, has3n, ha2_eq, h9_6]
      · simp only [h5_4, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, hcond, ↓reduceIte, Aeneas.Std.lift]
        rw [hh_eq]; simp only [Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok, has3o, ha2_eq, h5_6]
    · have hnot : ¬ (carry < 20#usize) := hlt
      exact ⟨asum1, ad9_4, ad5_4, by simp [h9_4, hnot], by simp [h5_4, hnot], casum1,
        fun k hk => by obtain ⟨x9, x5, hx9, hx5, hxc, hxr⟩ := hrel4 k hk; exact ⟨x9, x5, hx9, hx5, by omega, hxr⟩⟩
  have hfin_all : ∀ (asum2 : Q)
      (ad9_5 : Array AspisV2Pin8.aspis_core.field.quintic.ScalarDot 10#usize)
      (ad5_5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize),
      CanonF asum2 → DotsRel 6 ad9_5 ad5_5 →
      (do
        let q6 ← Array.index_usize sel.low 11#usize
        let packed1 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed q6 asum2 ad9_5 z 0#usize
        let b_dots ← core.array.from_fn 10#usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let c_dots ← core.array.from_fn 10#usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let (b_sum, c_sum, b_dots1, c_dots1) ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop sel.high stmt.transition.live_snapshot.next_pair_index stmt.transition.live_snapshot.frontier AspisV2.aspis_core.field.quintic.Quintic.ZERO AspisV2.aspis_core.field.quintic.Quintic.ZERO b_dots c_dots 0#usize
        let q7 ← Array.index_usize sel.low 0#usize
        let packed2 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed1 q7 b_sum b_dots1 z 10#usize
        let q8 ← Array.index_usize sel.low 12#usize
        AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed2 q8 c_sum c_dots1 z 0#usize) =
      (do
        let q6 ← Array.index_usize sel.low 11#usize
        let packed1 ← AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed q6 asum2 ad5_5 z 0#usize
        let b_dots ← core.array.from_fn 10#usize AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let c_dots ← core.array.from_fn 10#usize AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let (b_sum, c_sum, b_dots1, c_dots1) ← AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop sel.high stmt.transition.live_snapshot.next_pair_index stmt.transition.live_snapshot.frontier AspisV2.aspis_core.field.quintic.Quintic.ZERO AspisV2.aspis_core.field.quintic.Quintic.ZERO b_dots c_dots 0#usize
        let q7 ← Array.index_usize sel.low 0#usize
        let packed2 ← AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed1 q7 b_sum b_dots1 z 10#usize
        let q8 ← Array.index_usize sel.low 12#usize
        AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed2 q8 c_sum c_dots1 z 0#usize) ∧
      ∀ r, (do
        let q6 ← Array.index_usize sel.low 11#usize
        let packed1 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed q6 asum2 ad9_5 z 0#usize
        let b_dots ← core.array.from_fn 10#usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let c_dots ← core.array.from_fn 10#usize AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let (b_sum, c_sum, b_dots1, c_dots1) ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop sel.high stmt.transition.live_snapshot.next_pair_index stmt.transition.live_snapshot.frontier AspisV2.aspis_core.field.quintic.Quintic.ZERO AspisV2.aspis_core.field.quintic.Quintic.ZERO b_dots c_dots 0#usize
        let q7 ← Array.index_usize sel.low 0#usize
        let packed2 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed1 q7 b_sum b_dots1 z 10#usize
        let q8 ← Array.index_usize sel.low 12#usize
        AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed2 q8 c_sum c_dots1 z 0#usize) = Result.ok r → CanonArrF r := by
    intro asum2 ad9_5 ad5_5 casum2 hrel5
    apply bind_same_post (Array.index_usize sel.low 11#usize) (array_index_allP hsel.2 11#usize); intro q6 hq6
    apply bind_eq_post (finish_bucket_rel packed q6 asum2 z 0#usize hpk hq6 casum2 hz hrel5); intro pk1 hpk1
    obtain ⟨bd9_0, bd5_0, hbd9_0, hbd5_0, hbrel0⟩ := scalar_dot_from_fn_init
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
      (fun _ => rfl) (fun _ => rfl)
    obtain ⟨cd9_0, cd5_0, hcd9_0, hcd5_0, hcrel0⟩ := scalar_dot_from_fn_init
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
      (fun _ => rfl) (fun _ => rfl)
    simp only [hbd9_0, hbd5_0, hcd9_0, hcd5_0, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
    obtain ⟨bs', cs', bd9', bd5', cd9', cd5', hlp9, hlp5, cbs', ccs', hbd', hcd'⟩ :=
      hloop_rel _ _ bd9_0 cd9_0 bd5_0 cd5_0 0#usize Quintic_ZERO_canon Quintic_ZERO_canon (by decide) hbrel0 hcrel0
    simp only [hlp9, hlp5, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
    apply bind_same_post (Array.index_usize sel.low 0#usize) (array_index_allP hsel.2 0#usize); intro q7 hq7
    apply bind_eq_post (finish_bucket_rel pk1 q7 bs' z 10#usize hpk1 hq7 cbs' hz hbd'); intro pk2 hpk2
    apply bind_same_post (Array.index_usize sel.low 12#usize) (array_index_allP hsel.2 12#usize); intro q8 hq8
    exact finish_bucket_rel pk2 q8 cs' z 0#usize hpk2 hq8 ccs' hz hcd'
  cases hp : stmt.payment with
  | PrivateTransfer p =>
    rw [hp] at hpay
    dsimp only
    have hlen28 : (28#usize).val < sel.high.val.length := by rw [sel.high.property]; decide
    let q6 := sel.high.val[28]'hlen28
    have hq6_eq : Array.index_usize sel.high 28#usize = Result.ok q6 :=
      array_index_of_lt sel.high 28#usize hlen28
    have cq6 : CanonF q6 := array_index_allP hsel.1 28#usize q6 hq6_eq
    obtain ⟨heqas, as2, has2n, cas2'⟩ := Quintic_add_eq_of_canon a_sum q6 ((canonF_iff_canon5 a_sum).mp ha_sum) ((canonF_iff_canon5 q6).mp cq6)
    have has2o : AspisV2.aspis_core.field.quintic.Quintic.add a_sum q6 = Result.ok as2 := by rw [← heqas]; exact has2n
    have cas2 : CanonF as2 := (canonF_iff_canon5 as2).mpr cas2'
    obtain ⟨ad9_4, ad5_4, h9_4, h5_4, hrel4⟩ := push_digest_rel (by decide) hrel2 cq6 hpay.2.2.1
    obtain ⟨ad9_5, ad5_5, h9_5, h5_5, hrel5⟩ := push_digest_rel (by decide) hrel4 hq3 hpay.2.2.2
    obtain ⟨ad9_6, ad5_6, h9_6, h5_6, hrel6⟩ := push_digest_rel (by decide) hrel5 hq5 hstmt.2.1
    simp only [hq6_eq, has2n, has2o, h9_4, h5_4, h9_5, h5_5, Aeneas.Std.bind_ok]
    apply bind_ok_eq_post h9_6 h5_6
    apply bind_same_triv _; intro carry
    obtain ⟨asum2, ad9_7, ad5_7, hc9, hc5, casum2, hrel7⟩ := hstep_pay as2 ad9_5 ad5_5 cas2 hrel5 carry
    simp only [h9_6, Aeneas.Std.bind_tc_ok] at hc9
    simp only [h5_6, Aeneas.Std.bind_tc_ok] at hc5
    apply bind_ok_eq_post hc9 hc5
    exact hfin_all asum2 ad9_7 ad5_7 casum2 hrel7
  | Withdrawal p =>
    rw [hp] at hpay
    dsimp only
    obtain ⟨ad9_4, ad5_4, h9_4, h5_4, hrel4⟩ := push_digest_rel (by decide) hrel2 hq3 hpay.2.2
    have hrel4' : DotsRel 4 ad9_4 ad5_4 := fun k hk => by
      obtain ⟨x9, x5, hx9, hx5, hxc, hxr⟩ := hrel4 k hk; exact ⟨x9, x5, hx9, hx5, by omega, hxr⟩
    obtain ⟨ad9_5, ad5_5, h9_5, h5_5, hrel5⟩ := push_digest_rel (by decide) hrel4' hq5 hstmt.2.1
    simp only [h9_4, h5_4, Aeneas.Std.bind_ok]
    apply bind_ok_eq_post h9_5 h5_5
    apply bind_same_triv _; intro carry
    obtain ⟨asum2, ad9_7, ad5_7, hc9, hc5, casum2, hrel7⟩ := hstep_pay a_sum ad9_4 ad5_4 ha_sum hrel4' carry
    simp only [h9_5, Aeneas.Std.bind_tc_ok] at hc9
    simp only [h5_5, Aeneas.Std.bind_tc_ok] at hc5
    apply bind_ok_eq_post hc9 hc5
    exact hfin_all asum2 ad9_7 ad5_7 casum2 hrel7

/-! ## Section 4: Copy helpers (`copy_residual_24`, `pattern_values_windowed_24`) -/

theorem copy_residual_24_eq_canon
    (p_val p_wt c_val c_wt : Array Q 2#usize) (helper chi : Q)
    (hpv : CanonArrF p_val) (hpw : CanonArrF p_wt) (hcv : CanonArrF c_val) (hcw : CanonArrF c_wt)
    (hhlp : CanonF helper) (hchi : CanonF chi) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 p_val p_wt c_val c_wt helper chi =
      AspisV2.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 p_val p_wt c_val c_wt helper chi ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24 p_val p_wt c_val c_wt helper chi = Result.ok r →
      CanonF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.copy_residual_24
    AspisV2.aspis_statement.pool_v1.f5w24_copy.copy_residual_24
  apply bind_same_post (Array.index_usize p_val 0#usize) (array_index_allP hpv 0#usize); intro q hq
  apply bind_eq_post (Quintic_sub_eq_canon chi q hchi hq); intro d0 hd0
  apply bind_same_post (Array.index_usize p_val 1#usize) (array_index_allP hpv 1#usize); intro q1 hq1
  apply bind_eq_post (Quintic_sub_eq_canon chi q1 hchi hq1); intro d1 hd1
  apply bind_same_post (Array.index_usize c_val 0#usize) (array_index_allP hcv 0#usize); intro q2 hq2
  apply bind_eq_post (Quintic_sub_eq_canon chi q2 hchi hq2); intro d2 hd2
  apply bind_same_post (Array.index_usize c_val 1#usize) (array_index_allP hcv 1#usize); intro q3 hq3
  apply bind_eq_post (Quintic_sub_eq_canon chi q3 hchi hq3); intro d3 hd3
  apply bind_eq_post (Quintic_mul_eq_canon d0 d1 hd0 hd1); intro pd hpd
  apply bind_eq_post (Quintic_mul_eq_canon d2 d3 hd2 hd3); intro cd hcd
  apply bind_same_post (Array.index_usize p_wt 0#usize) (array_index_allP hpw 0#usize); intro q4 hq4
  apply bind_eq_post (Quintic_mul_eq_canon q4 d1 hq4 hd1); intro q5 hq5
  apply bind_same_post (Array.index_usize p_wt 1#usize) (array_index_allP hpw 1#usize); intro q6 hq6
  apply bind_eq_post (Quintic_mul_eq_canon q6 d0 hq6 hd0); intro q7 hq7
  apply bind_eq_post (Quintic_add_eq_canon q5 q7 hq5 hq7); intro pn hpn
  apply bind_same_post (Array.index_usize c_wt 0#usize) (array_index_allP hcw 0#usize); intro q8 hq8
  apply bind_eq_post (Quintic_mul_eq_canon q8 d3 hq8 hd3); intro q9 hq9
  apply bind_same_post (Array.index_usize c_wt 1#usize) (array_index_allP hcw 1#usize); intro q10 hq10
  apply bind_eq_post (Quintic_mul_eq_canon q10 d2 hq10 hd2); intro q11 hq11
  apply bind_eq_post (Quintic_add_eq_canon q9 q11 hq9 hq11); intro cn hcn
  apply bind_eq_post (Quintic_mul_eq_canon helper cd hhlp hcd); intro q12 hq12
  apply bind_eq_post (Quintic_add_eq_canon q12 cn hq12 hcn); intro q13 hq13
  apply bind_eq_post (Quintic_mul_eq_canon pd q13 hpd hq13); intro q14 hq14
  apply bind_eq_post (Quintic_mul_eq_canon cd pn hcd hpn); intro q15 hq15
  apply bind_eq_post (Quintic_sub_eq_canon q14 q15 hq14 hq15); intro unm hunm
  apply bind_eq_post (Quintic_mul_eq_canon pd cd hpd hcd); intro q16 hq16
  exact Quintic_mul_eq_canon q16 unm hq16 hunm

theorem pattern_values_windowed_24_eq_canon (z : Array Q 24#usize) (lambda : Q)
    (hz : CanonArrF z) (hlam : CanonF lambda) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 z lambda =
      AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 z lambda ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24 z lambda = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  have hloop : ∀ (pl9 : Prep9) (pl5 : Prep) (pows : Array Q 10#usize) (i : Usize),
      PreparedRel pl9 pl5 → CanonArrF pows → 1 ≤ i.val → i.val ≤ 10 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop pl9 pows i =
        AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop pl5 pows i ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop pl9 pows i = Result.ok r →
        CanonArrF r := by
    intro pl9 pl5 pows i hpl hpows hi1 hi10
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop
      AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop
    apply loop_wf_eq_post
      (meas := fun s : Array Q 10#usize × Usize => 10 - s.2.val)
      (I := fun s => CanonArrF s.1 ∧ 1 ≤ s.2.val ∧ s.2.val ≤ 10)
      (Post := CanonArrF)
    · rintro ⟨pw, ic⟩ ⟨hpw, hic1, hic10⟩
      dsimp only at hpw hic1 hic10
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body
        AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop.body
      by_cases hlt : ic.val < 10
      · have hcond : ic < 10#usize := hlt
        simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have hi2 : (Std.Usize.wrapping_add ic 1#usize).val = ic.val + 1 :=
          usize_add_val_of_lt ic 1#usize (by change ic.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize pw _) (array_index_allP hpw _); intro q hq
        apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q hpl hq); intro q1 hq1
        apply bind_same_post (Array.update pw ic q1) (array_update_allP hpw ic hq1); intro a ha
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨ha, by omega, by omega⟩, by omega⟩
      · have hnot : ¬ (ic < 10#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hpw
    · exact ⟨hpows, hi1, hi10⟩
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24
    AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24
  rw [eq_aspis_core_field_quintic_Quintic_ZERO]
  obtain ⟨pl9, pl5, hpl9, hpl5, hpl⟩ := Prepared_new_rel_canon lambda hlam
  simp only [hpl9, hpl5, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.update (Array.repeat 10#usize _) 0#usize lambda)
    (array_update_allP (array_repeat_allP 10#usize Quintic_ZERO_canon) 0#usize hlam)
  intro a ha
  apply bind_eq_post (hloop pl9 pl5 a 1#usize hpl ha (by decide) (by decide)); intro pows hpows
  apply bind_same_post (Array.index_usize z 0#usize) (array_index_allP hz 0#usize); intro q hq
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q hpl hq); intro lz0 hlz0
  apply bind_same_post (Array.index_usize z 1#usize) (array_index_allP hz 1#usize); intro q1 hq1
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q1 hpl hq1); intro lz1 hlz1
  apply bind_same_post (Array.index_usize z 2#usize) (array_index_allP hz 2#usize); intro q2 hq2
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q2 hpl hq2); intro lz2 hlz2
  apply bind_same_post (Array.index_usize z 6#usize) (array_index_allP hz 6#usize); intro q3 hq3
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q3 hpl hq3); intro lz6 hlz6
  apply bind_same_post (Array.index_usize z 10#usize) (array_index_allP hz 10#usize); intro q4 hq4
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q4 hpl hq4); intro lz10 hlz10
  apply bind_same_post (Array.index_usize z 22#usize) (array_index_allP hz 22#usize); intro q5 hq5
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q5 hpl hq5); intro lz22 hlz22
  obtain ⟨d0n, d0o, hd0n, hd0o, hr0⟩ := DenseDot_new_rel
  simp only [hd0n, hd0o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize pows 1#usize) (array_index_allP hpows 1#usize); intro q6 hq6
  apply bind_same_post (Array.index_usize z 3#usize) (array_index_allP hz 3#usize); intro q7 hq7
  obtain ⟨d1n, d1o, hd1n, hd1o, hr1⟩ := DenseDot_push_rel (by decide) hr0 hq6 hq7
  simp only [hd1n, hd1o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize pows 2#usize) (array_index_allP hpows 2#usize); intro q8 hq8
  apply bind_same_post (Array.index_usize z 4#usize) (array_index_allP hz 4#usize); intro q9 hq9
  obtain ⟨d2n, d2o, hd2n, hd2o, hr2⟩ := DenseDot_push_rel (by decide) hr1 hq8 hq9
  simp only [hd2n, hd2o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize pows 3#usize) (array_index_allP hpows 3#usize); intro q10 hq10
  apply bind_same_post (Array.index_usize z 5#usize) (array_index_allP hz 5#usize); intro q11 hq11
  obtain ⟨d3n, d3o, hd3n, hd3o, hr3⟩ := DenseDot_push_rel (by decide) hr2 hq10 hq11
  simp only [hd3n, hd3o, Aeneas.Std.bind_ok]
  obtain ⟨q12, hq12n, hq12o, hq12⟩ := DenseDot_finish_eq hr3
  simp only [hq12n, hq12o, Aeneas.Std.bind_ok]
  apply bind_eq_post (Quintic_add_eq_canon lz2 q12 hlz2 hq12); intro w2_4 hw2_4
  apply bind_same_post (Array.index_usize pows 4#usize) (array_index_allP hpows 4#usize); intro q13 hq13
  obtain ⟨d4n, d4o, hd4n, hd4o, hr4⟩ := DenseDot_push_rel (by decide) hr0 hq13 hq3
  simp only [hd4n, hd4o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize pows 5#usize) (array_index_allP hpows 5#usize); intro q14 hq14
  apply bind_same_post (Array.index_usize z 7#usize) (array_index_allP hz 7#usize); intro q15 hq15
  obtain ⟨d5n, d5o, hd5n, hd5o, hr5⟩ := DenseDot_push_rel (by decide) hr4 hq14 hq15
  simp only [hd5n, hd5o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize pows 6#usize) (array_index_allP hpows 6#usize); intro q16 hq16
  apply bind_same_post (Array.index_usize z 8#usize) (array_index_allP hz 8#usize); intro q17 hq17
  obtain ⟨d6n, d6o, hd6n, hd6o, hr6⟩ := DenseDot_push_rel (by decide) hr5 hq16 hq17
  simp only [hd6n, hd6o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize pows 7#usize) (array_index_allP hpows 7#usize); intro q18 hq18
  apply bind_same_post (Array.index_usize z 9#usize) (array_index_allP hz 9#usize); intro q19 hq19
  obtain ⟨d7n, d7o, hd7n, hd7o, hr7⟩ := DenseDot_push_rel (by decide) hr6 hq18 hq19
  simp only [hd7n, hd7o, Aeneas.Std.bind_ok]
  obtain ⟨w2_tail, hwt_n, hwt_o, hw2_tail⟩ := DenseDot_finish_eq hr7
  simp only [hwt_n, hwt_o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize pows 8#usize) (array_index_allP hpows 8#usize); intro q20 hq20
  apply bind_eq_post (Quintic_mul_eq_canon q20 q4 hq20 hq4); intro t9 ht9
  apply bind_eq_post (Quintic_add_eq_canon w2_4 w2_tail hw2_4 hw2_tail); intro q21 hq21
  apply bind_eq_post (Quintic_add_eq_canon q21 t9 hq21 ht9); intro w2_pref hw2_pref
  apply bind_eq_post (Quintic_add_eq_canon q1 w2_pref hq1 hw2_pref); intro q22 hq22
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q22 hpl hq22); intro w1 hw1
  apply bind_eq_post (Quintic_add_eq_canon q1 w2_4 hq1 hw2_4); intro q23 hq23
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q23 hpl hq23); intro q24 hq24
  apply bind_eq_post (Quintic_add_eq_canon q q24 hq hq24); intro q25 hq25
  apply bind_eq_post (Prepared_mul_eq_canon_rel pl9 pl5 q25 hpl hq25); intro w0_6 hw0_6
  apply bind_eq_post (Quintic_mul_eq_canon q6 w2_tail hq6 hw2_tail); intro q26 hq26
  apply bind_eq_post (Quintic_add_eq_canon w0_6 q26 hw0_6 hq26); intro w0 hw0
  apply bind_same_post (Array.index_usize z 11#usize) (array_index_allP hz 11#usize); intro q27 hq27
  obtain ⟨d8n, d8o, hd8n, hd8o, hr8⟩ := DenseDot_push_rel (by decide) hr0 hq6 hq27
  simp only [hd8n, hd8o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize z 12#usize) (array_index_allP hz 12#usize); intro q28 hq28
  obtain ⟨d9n, d9o, hd9n, hd9o, hr9⟩ := DenseDot_push_rel (by decide) hr8 hq8 hq28
  simp only [hd9n, hd9o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize z 13#usize) (array_index_allP hz 13#usize); intro q29 hq29
  obtain ⟨d10n, d10o, hd10n, hd10o, hr10⟩ := DenseDot_push_rel (by decide) hr9 hq10 hq29
  simp only [hd10n, hd10o, Aeneas.Std.bind_ok]
  obtain ⟨q30, hq30n, hq30o, hq30⟩ := DenseDot_finish_eq hr10
  simp only [hq30n, hq30o, Aeneas.Std.bind_ok]
  apply bind_eq_post (Quintic_add_eq_canon lz10 q30 hlz10 hq30); intro w10_4 hw10_4
  apply bind_same_post (Array.index_usize z 14#usize) (array_index_allP hz 14#usize); intro q31 hq31
  obtain ⟨d11n, d11o, hd11n, hd11o, hr11⟩ := DenseDot_push_rel (by decide) hr0 hq13 hq31
  simp only [hd11n, hd11o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize z 15#usize) (array_index_allP hz 15#usize); intro q32 hq32
  obtain ⟨d12n, d12o, hd12n, hd12o, hr12⟩ := DenseDot_push_rel (by decide) hr11 hq14 hq32
  simp only [hd12n, hd12o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize z 16#usize) (array_index_allP hz 16#usize); intro q33 hq33
  obtain ⟨d13n, d13o, hd13n, hd13o, hr13⟩ := DenseDot_push_rel (by decide) hr12 hq16 hq33
  simp only [hd13n, hd13o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize z 17#usize) (array_index_allP hz 17#usize); intro q34 hq34
  obtain ⟨d14n, d14o, hd14n, hd14o, hr14⟩ := DenseDot_push_rel (by decide) hr13 hq18 hq34
  simp only [hd14n, hd14o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize z 18#usize) (array_index_allP hz 18#usize); intro q35 hq35
  obtain ⟨d15n, d15o, hd15n, hd15o, hr15⟩ := DenseDot_push_rel (by decide) hr14 hq20 hq35
  simp only [hd15n, hd15o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize pows 9#usize) (array_index_allP hpows 9#usize); intro q36 hq36
  apply bind_same_post (Array.index_usize z 19#usize) (array_index_allP hz 19#usize); intro q37 hq37
  obtain ⟨d16n, d16o, hd16n, hd16o, hr16⟩ := DenseDot_push_rel (by decide) hr15 hq36 hq37
  simp only [hd16n, hd16o, Aeneas.Std.bind_ok]
  obtain ⟨q38, hq38n, hq38o, hq38⟩ := DenseDot_finish_eq hr16
  simp only [hq38n, hq38o, Aeneas.Std.bind_ok]
  apply bind_eq_post (Quintic_add_eq_canon w10_4 q38 hw10_4 hq38); intro w10 hw10
  apply bind_same_post (Array.index_usize pows 0#usize) (array_index_allP hpows 0#usize); intro q39 hq39
  apply bind_same_post (Array.index_usize z 20#usize) (array_index_allP hz 20#usize); intro q40 hq40
  obtain ⟨d17n, d17o, hd17n, hd17o, hr17⟩ := DenseDot_push_rel (by decide) hr0 hq39 hq40
  simp only [hd17n, hd17o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize z 21#usize) (array_index_allP hz 21#usize); intro q41 hq41
  obtain ⟨d18n, d18o, hd18n, hd18o, hr18⟩ := DenseDot_push_rel (by decide) hr17 hq6 hq41
  simp only [hd18n, hd18o, Aeneas.Std.bind_ok]
  obtain ⟨d19n, d19o, hd19n, hd19o, hr19⟩ := DenseDot_push_rel (by decide) hr18 hq8 hq5
  simp only [hd19n, hd19o, Aeneas.Std.bind_ok]
  apply bind_same_post (Array.index_usize z 23#usize) (array_index_allP hz 23#usize); intro q42 hq42
  obtain ⟨d20n, d20o, hd20n, hd20o, hr20⟩ := DenseDot_push_rel (by decide) hr19 hq10 hq42
  simp only [hd20n, hd20o, Aeneas.Std.bind_ok]
  obtain ⟨tail4, ht4n, ht4o, htail4⟩ := DenseDot_finish_eq hr20
  simp only [ht4n, ht4o, Aeneas.Std.bind_ok]
  apply bind_eq_post (Quintic_square_eq_canon q36 hq36); intro lam20 hlam20
  obtain ⟨d21n, d21o, hd21n, hd21o, hr21⟩ := DenseDot_push_rel (by decide) hr0 hq36 hw10
  simp only [hd21n, hd21o, Aeneas.Std.bind_ok]
  obtain ⟨d22n, d22o, hd22n, hd22o, hr22⟩ := DenseDot_push_rel (by decide) hr21 hlam20 htail4
  simp only [hd22n, hd22o, Aeneas.Std.bind_ok]
  obtain ⟨q43, hq43n, hq43o, hq43⟩ := DenseDot_finish_eq hr22
  simp only [hq43n, hq43o, Aeneas.Std.bind_ok]
  apply bind_eq_post (Quintic_add_eq_canon w0 q43 hw0 hq43); intro full24 hfull24
  finish_ok'
  exact array_make_allP 12#usize _ (hl := rfl) (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)

/-! ## Section 5: Poseidon24 evaluation (`evaluate_poseidon24_quad_f`) -/

private theorem internal_24_canon :
    AllP CanonM31 AspisV2.aspis_statement.poseidon24.INTERNAL_24.val := by
  have hb : AspisV2.aspis_statement.poseidon24.INTERNAL_24.val.all
      (fun m => decide (m.val < 2147483647)) = true := by
    unfold AspisV2.aspis_statement.poseidon24.INTERNAL_24
    simp only [Array.make_val]
    decide
  intro m hm; show m.val < 2147483647; exact of_decide_eq_true (List.all_eq_true.mp hb m hm)

private theorem ext_initial_24_canon :
    AllP (fun row => AllP CanonM31 row.val) AspisV2.aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val := by
  have hb : AspisV2.aspis_statement.poseidon24.EXTERNAL_INITIAL_24.val.all
      (fun row => row.val.all (fun m => decide (m.val < 2147483647))) = true := by
    unfold AspisV2.aspis_statement.poseidon24.EXTERNAL_INITIAL_24
    simp only [Array.make_val]
    decide
  intro row hrow m hm
  show m.val < 2147483647
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb row hrow) m hm)

private theorem external_linear_lazy_24_f_canon (st : Array Q 24#usize) :
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f st = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f
  refine bind_triv_only _ fun p => ?_
  rcases p with ⟨raw, sums⟩
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1
  apply loop_wf_post_only
    (meas := fun s : Array Q 24#usize × Usize => 24 - s.2.val)
    (I := fun s => s.2.val ≤ 24 ∧ ∀ k < s.2.val, ∀ q, s.1.val[k]? = some q → CanonF q)
    (Post := CanonArrF)
  · rintro ⟨st', idx⟩ ⟨hle, hcov⟩
    dsimp only at hle hcov
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f_loop1.body
    by_cases hlt : idx.val < 24
    · have hcond : idx < 24#usize := hlt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hi1 : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
        usize_add_val_of_lt idx 1#usize (by change idx.val + 1 ≤ Usize.max; omega)
      refine bind_triv_only _ fun _ => ?_
      refine bind_triv_only _ fun _ => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun r0 hr0 => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun r1 hr1 => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun r2 hr2 => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun r3 hr3 => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun r4 hr4 => ?_
      have hlen : idx.val < st'.val.length := by rw [st'.property]; change idx.val < 24; exact hlt
      have hupd : ∀ a, Array.update st' idx (Array.make 5#usize [r0, r1, r2, r3, r4]) = Result.ok a →
          ∀ k < idx.val + 1, ∀ q, a.val[k]? = some q → CanonF q := by
        intro a ha k hk q hq
        unfold Array.update at ha; simp [List.getElem?_eq_getElem hlen] at ha
        subst ha; rw [Array.from_val] at hq
        by_cases hki : k = idx.val
        · subst hki; rw [List.getElem?_set_self hlen] at hq; cases hq
          exact canonF_make5 r0 r1 r2 r3 r4 hr0 hr1 hr2 hr3 hr4
        · rw [List.getElem?_set_ne (Ne.symm hki)] at hq; exact hcov k (by omega) q hq
      refine bind_post_only (Array.update st' idx _) hupd fun a ha => ?_
      intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; dsimp only
      exact ⟨⟨by rw [hi1]; omega, fun k hk => ha k (by rw [hi1] at hk; omega)⟩, by rw [hi1]; omega⟩
    · have hnot : ¬ (idx < 24#usize) := hlt
      simp only [hnot, ↓reduceIte]
      intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf
      exact allP_of_prefix (fun k hk => hcov k (by rw [st'.property] at hk; change k < 24 at hk; omega))
  · exact ⟨by dsimp; decide, fun k hk => by change k < 0 at hk; omega⟩

private theorem allP_u32_to_canonF {q : Q} (h : AllP (fun x : Std.U32 => x.val < 2147483647) q.val) :
    CanonF q := by
  intro k hk
  have hlen : k < q.val.length := by rw [q.property]; exact hk
  have hget : q.val[k]? = some (q.val[k]'hlen) := List.getElem?_eq_getElem hlen
  rw [hget, Option.getD_some]
  exact allP_iff_getElem?.mp h k _ hget

private theorem pack6_call_eq_ok (c : Array Q 24#usize) (hc : CanonArrF c) (g : Usize) (hg : g.val < 6) :
    ∃ q,
      (do
        let i ← lift (Std.Usize.wrapping_mul 4#usize g)
        let i1 ← lift (Std.Usize.wrapping_mul 4#usize g)
        let i2 ← lift (Std.Usize.wrapping_add i1 4#usize)
        let s ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Q)) c { start := i, «end» := i2 }
        let q ← AspisV2Pin8.aspis_core.field.quintic.pack_base4 s
        Result.ok (q, c)) = Result.ok (q, c) ∧
      (do
        let i ← lift (Std.Usize.wrapping_mul 4#usize g)
        let i1 ← lift (Std.Usize.wrapping_mul 4#usize g)
        let i2 ← lift (Std.Usize.wrapping_add i1 4#usize)
        let s ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Q)) c { start := i, «end» := i2 }
        let q ← AspisV2.aspis_core.field.quintic.pack_base4 s
        Result.ok (q, c)) = Result.ok (q, c) ∧
      CanonF q := by
  have hmax := usize_max_ge_32
  have h4g : (Std.Usize.wrapping_mul 4#usize g).val = 4 * g.val :=
    usize_mul_val_of_lt 4#usize g (by change 4 * g.val ≤ Usize.max; omega)
  have h4g4 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize).val = 4 * g.val + 4 := by
    rw [usize_add_val_of_lt _ 4#usize (by rw [h4g]; change 4 * g.val + 4 ≤ Usize.max; omega), h4g]; rfl
  have hcond : Std.Usize.wrapping_mul 4#usize g ≤ Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize ∧
      (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize).val ≤ (Array.to_slice c).length := by
    refine ⟨?_, ?_⟩
    · show (Std.Usize.wrapping_mul 4#usize g).val ≤ _; omega
    · rw [show (Array.to_slice c).length = c.val.length by simp [Slice.length, to_slice_val], c.property]
      change (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize).val ≤ 24; omega
  let sl : Slice Q := Slice.from (List.slice (Std.Usize.wrapping_mul 4#usize g).val
      (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize).val (Array.to_slice c).val)
      (by simp [List.slice, to_slice_val, c.property]; omega)
  have hsl_eq : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Q)) c
      { start := Std.Usize.wrapping_mul 4#usize g, «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize } = Result.ok sl := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Slice.subslice, hcond, ↓reduceIte]; rfl
  have hsl_canon : AllP CanonF sl.val := array_index_range_allP hc _ _ sl hsl_eq
  have hslen : 4 ≤ sl.val.length := by
    dsimp only [sl]; rw [slice_from_val, to_slice_val]
    simp only [List.slice, List.length_take, List.length_drop, c.property, h4g, h4g4]
    change 4 ≤ min (4 * g.val + 4 - 4 * g.val) (24 - 4 * g.val); omega
  have hidx (k : Usize) (hk : k.val < 4) : ∃ q, Slice.index_usize sl k = Result.ok q ∧ SolmathFields.Correct.Canon5 q := by
    have hl : k.val < sl.val.length := by omega
    have hix : Slice.index_usize sl k = Result.ok (sl.val[k.val]'hl) := by
      unfold Slice.index_usize; simp [List.getElem?_eq_getElem hl]
    exact ⟨sl.val[k.val]'hl, hix, (canonF_iff_canon5 _).mp (slice_index_allP hsl_canon k _ hix)⟩
  obtain ⟨q0, hq0, cq0⟩ := hidx 0#usize (by decide)
  obtain ⟨q1, hq1, cq1⟩ := hidx 1#usize (by decide)
  obtain ⟨q2, hq2, cq2⟩ := hidx 2#usize (by decide)
  obtain ⟨q3, hq3, cq3⟩ := hidx 3#usize (by decide)
  obtain ⟨heq, r, hr, cr⟩ := Quintic_pack_base4_eq_of_canon sl q0 q1 q2 q3 hq0 hq1 hq2 hq3 cq0 cq1 cq2 cq3
  refine ⟨r, ?_, ?_, (canonF_iff_canon5 r).mpr cr⟩
  · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, hsl_eq, hr]
  · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, hsl_eq, ← heq, hr]

private theorem internal_linear_lazy_24_f_eq_canon (st : Array Q 24#usize) (hst : CanonArrF st) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f st =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f st ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f st = Result.ok r →
      CanonArrF r := by
  have heq : AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f st =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f st := by
    apply V2.NKRefine.Pin9VerifierLoops.internal_linear_lazy_24_f_eq_of_lane0_lt
    intro q0 hq0 k hk
    exact allP_iff_getElem?.mp hst 0 q0 hq0 k hk
  refine ⟨heq, ?_⟩
  have hmax := usize_max_ge_32
  have hzero : AllP (fun x : Std.U32 => x.val < 2147483647) (Array.repeat 5#usize 0#u32).val :=
    array_repeat_allP 5#usize (by decide)
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine bind_triv_only _ fun sums1 => ?_
  refine bind_triv_only _ fun q => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r0 hr0 => ?_
  refine bind_post_only _ (array_update_allP hzero 0#usize hr0) fun o1 ho1 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r1 hr1 => ?_
  refine bind_post_only _ (array_update_allP ho1 1#usize hr1) fun o2 ho2 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r2 hr2 => ?_
  refine bind_post_only _ (array_update_allP ho2 2#usize hr2) fun o3 ho3 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r3 hr3 => ?_
  refine bind_post_only _ (array_update_allP ho3 3#usize hr3) fun o4 ho4 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r4 hr4 => ?_
  refine bind_post_only _ (array_update_allP ho4 4#usize hr4) fun o5 ho5 => ?_
  refine bind_post_only _ (array_update_allP hst 0#usize (allP_u32_to_canonF ho5)) fun a ha => ?_
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1
  apply loop_wf_post_only
    (meas := fun s : Array Q 24#usize × Usize => 24 - s.2.val)
    (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ 24)
    (Post := CanonArrF)
  · rintro ⟨st', lane⟩ ⟨hst', hle⟩
    dsimp only at hst' hle
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.internal_linear_lazy_24_f_loop1.body
    by_cases hlt : lane.val < 24
    · have hcond : lane < 24#usize := hlt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hl1 : (Std.Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
        usize_add_val_of_lt lane 1#usize (by change lane.val + 1 ≤ Usize.max; omega)
      refine bind_triv_only _ fun _ => ?_
      refine bind_triv_only _ fun _ => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun w0 hw0 => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun w1 hw1 => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun w2 hw2 => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun w3 hw3 => ?_
      refine bind_triv_only _ fun _ => ?_; refine bind_triv_only _ fun _ => ?_
      refine bind_post_only _ (red1_pin9_canon _) fun w4 hw4 => ?_
      refine bind_post_only (Array.update st' lane _)
        (array_update_allP hst' lane (canonF_make5 w0 w1 w2 w3 w4 hw0 hw1 hw2 hw3 hw4)) fun a1 ha1 => ?_
      intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; dsimp only; exact ⟨⟨ha1, by rw [hl1]; omega⟩, by rw [hl1]; omega⟩
    · have hnot : ¬ (lane < 24#usize) := hlt
      simp only [hnot, ↓reduceIte]
      intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; exact hst'
  · exact ⟨ha, by dsimp; decide⟩

private theorem external_linear_packed_24_f_eq_canon (st : Array Q 24#usize) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f st =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f st ∧
    ∀ p, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f st = Result.ok p →
      CanonArrF p.1 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f
  rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]
  apply bind_same_post _ (fun st1 hst1 => external_linear_lazy_24_f_canon st st1
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]; exact hst1))
  intro st1 hst1
  apply bind_eq_post (array_from_fn_eq_allP 6#usize
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic st1
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic st1
    CanonF (fun i hi => pack6_call_eq_ok st1 hst1 i hi))
  intro arr harr; finish_ok'; exact harr

private theorem eval_double_24_f_eq_canon (z : Array Q 24#usize) (dw : Array Q 3#usize)
    (hz : CanonArrF z) (hdw : CanonArrF dw) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f z dw =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f z dw ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f z dw = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f
  rw [eq_aspis_statement_poseidon24_INTERNAL_24]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_triv _; intro _
  apply bind_same_triv _; intro _
  apply bind_same_triv _; intro _
  apply bind_same_post (Array.index_usize _ 16#usize) (array_index_allP internal_24_canon 16#usize); intro i hi
  apply bind_same_post (Array.index_usize _ 18#usize) (array_index_allP internal_24_canon 18#usize); intro i1 hi1
  apply bind_same_post (Array.index_usize _ 20#usize) (array_index_allP internal_24_canon 20#usize); intro i2 hi2
  have hw1 : AllP (fun m : M31 => m.val < 2147483647) (Array.to_slice (Array.make 3#usize [i, i1, i2])).val := by
    rw [to_slice_val]
    exact array_make_allP 3#usize [i, i1, i2] (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  have hdw_s : AllP CanonF (Array.to_slice dw).val := by rw [to_slice_val]; exact hdw
  apply bind_eq_post (m31_dot_eq_canon (Array.to_slice dw) _ hdw_s hw1
    (by simp [to_slice_val, dw.property]) (by simp [to_slice_val, dw.property]))
  intro ce hce
  apply bind_same_triv _; intro _
  apply bind_same_triv _; intro _
  apply bind_same_triv _; intro _
  apply bind_same_post (Array.index_usize _ 17#usize) (array_index_allP internal_24_canon 17#usize); intro i3 hi3
  apply bind_same_post (Array.index_usize _ 19#usize) (array_index_allP internal_24_canon 19#usize); intro i4 hi4
  apply bind_same_post (Array.index_usize _ 21#usize) (array_index_allP internal_24_canon 21#usize); intro i5 hi5
  have hw2 : AllP (fun m : M31 => m.val < 2147483647) (Array.to_slice (Array.make 3#usize [i3, i4, i5])).val := by
    rw [to_slice_val]
    exact array_make_allP 3#usize [i3, i4, i5] (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (m31_dot_eq_canon (Array.to_slice dw) _ hdw_s hw2
    (by simp [to_slice_val, dw.property]) (by simp [to_slice_val, dw.property]))
  intro co hco
  apply bind_same_post (Array.index_usize z 0#usize) (array_index_allP hz 0#usize); intro q hq
  apply bind_eq_post (Quintic_add_eq_canon q ce hq hce); intro q1 hq1
  apply bind_eq_post (Quintic_pow5_eq_canon q1 hq1); intro q2 hq2
  apply bind_same_post (Array.update z 0#usize q2) (array_update_allP hz 0#usize hq2); intro z1 hz1
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z1 hz1); intro z2 hz2
  apply bind_same_post (Array.index_usize z2 0#usize) (array_index_allP hz2 0#usize); intro q3 hq3
  apply bind_eq_post (Quintic_add_eq_canon q3 co hq3 hco); intro q4 hq4
  apply bind_eq_post (Quintic_pow5_eq_canon q4 hq4); intro q5 hq5
  apply bind_same_post (Array.update z2 0#usize q5) (array_update_allP hz2 0#usize hq5); intro z3 hz3
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z3 hz3); intro z4 hz4
  exact array_from_fn_eq_allP 6#usize
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic z4
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic z4
    CanonF (fun idx hidx => pack6_call_eq_ok z4 hz4 idx hidx)

private theorem eval_full_24_f_eq_canon (z : Array Q 24#usize) (fw : Array Q 3#usize)
    (hz : CanonArrF z) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f z fw =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f z fw ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f z fw = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  have hloop0 : ∀ (st : Array Q 24#usize) (lane : Usize), CanonArrF st → lane.val ≤ 24 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 fw st lane =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 fw st lane ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0 fw st lane = Result.ok r →
        CanonArrF r := by
    intro st lane hst hl
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0
    apply loop_wf_eq_post
      (meas := fun s : Array Q 24#usize × Usize => 24 - s.2.val)
      (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ 24)
      (Post := CanonArrF)
    · rintro ⟨st', lc⟩ ⟨hst', hlc⟩
      dsimp only at hst' hlc
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop0.body
      rw [eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24, eq_aspis_statement_poseidon24_EXTERNAL_FINAL_24,
        eq_add_dot3_m31]
      by_cases hlt : lc.val < 24
      · have hcond : lc < 24#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hl1 : (Std.Usize.wrapping_add lc 1#usize).val = lc.val + 1 :=
          usize_add_val_of_lt lc 1#usize (by change lc.val + 1 ≤ Usize.max; omega)
        apply bind_same_triv _; intro q
        apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
        apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
        apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
        apply bind_same_post _ (fun q1 hq1 => add_dot3_m31_canon _ _ _ _ _ q1
          (by rw [eq_add_dot3_m31]; exact hq1))
        intro q1 hq1
        apply bind_eq_post (Quintic_pow5_eq_canon q1 hq1); intro q2 hq2
        apply bind_same_post (Array.update st' lc q2) (array_update_allP hst' lc hq2); intro a3 ha3
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨ha3, by omega⟩, by omega⟩
      · have hnot : ¬ (lc < 24#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hst'
    · exact ⟨hst, hl⟩
  have hloop1 : ∀ (st : Array Q 24#usize) (lane : Usize), CanonArrF st → lane.val ≤ 24 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 fw st lane =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 fw st lane ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1 fw st lane = Result.ok r →
        CanonArrF r := by
    intro st lane hst hl
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1
    apply loop_wf_eq_post
      (meas := fun s : Array Q 24#usize × Usize => 24 - s.2.val)
      (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ 24)
      (Post := CanonArrF)
    · rintro ⟨st', lc⟩ ⟨hst', hlc⟩
      dsimp only at hst' hlc
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f_loop1.body
      rw [eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24, eq_aspis_statement_poseidon24_EXTERNAL_FINAL_24,
        eq_add_dot3_m31]
      by_cases hlt : lc.val < 24
      · have hcond : lc < 24#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hl1 : (Std.Usize.wrapping_add lc 1#usize).val = lc.val + 1 :=
          usize_add_val_of_lt lc 1#usize (by change lc.val + 1 ≤ Usize.max; omega)
        apply bind_same_triv _; intro q
        apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
        apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
        apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
        apply bind_same_post _ (fun q1 hq1 => add_dot3_m31_canon _ _ _ _ _ q1
          (by rw [eq_add_dot3_m31]; exact hq1))
        intro q1 hq1
        apply bind_eq_post (Quintic_pow5_eq_canon q1 hq1); intro q2 hq2
        apply bind_same_post (Array.update st' lc q2) (array_update_allP hst' lc hq2); intro a3 ha3
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨ha3, by omega⟩, by omega⟩
      · have hnot : ¬ (lc < 24#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hst'
    · exact ⟨hst, hl⟩
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_full_24_f
  rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]
  apply bind_eq_post (hloop0 z 0#usize hz (by decide)); intro st _
  apply bind_same_post _ (fun st1 hst1 => external_linear_lazy_24_f_canon st st1
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]; exact hst1))
  intro st1 hst1
  apply bind_eq_post (hloop1 st1 0#usize hst1 (by decide)); intro st2 _
  apply bind_eq_post (external_linear_packed_24_f_eq_canon st2)
  rintro ⟨a, _⟩ ha
  finish_ok'; exact ha

private theorem eval_leading_24_f_eq_canon (z xor12_z : Array Q 24#usize) (hz : CanonArrF z) (hxz : CanonArrF xor12_z) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f z xor12_z =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f z xor12_z ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f z xor12_z = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  have hloop1 : ∀ (st : Array Q 24#usize) (lane : Usize), CanonArrF st → lane.val ≤ 24 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 st lane =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 st lane ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1 st lane = Result.ok r →
        CanonArrF r := by
    intro st lane hst hl
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1
    apply loop_wf_eq_post
      (meas := fun s : Array Q 24#usize × Usize => 24 - s.2.val)
      (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ 24)
      (Post := CanonArrF)
    · rintro ⟨st', lc⟩ ⟨hst', hlc⟩
      dsimp only at hst' hlc
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop1.body
      rw [eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
      by_cases hlt : lc.val < 24
      · have hcond : lc < 24#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hl1 : (Std.Usize.wrapping_add lc 1#usize).val = lc.val + 1 :=
          usize_add_val_of_lt lc 1#usize (by change lc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize st' lc) (array_index_allP hst' lc); intro q hq
        apply bind_same_post (Array.index_usize _ 0#usize) (array_index_allP ext_initial_24_canon 0#usize); intro row hrow
        apply bind_same_post (Array.index_usize row lc) (array_index_allP hrow lc); intro c hc
        apply bind_eq_post (Quintic_add_m31_eq_canon q c hq hc)
        intro q1 hq1
        apply bind_eq_post (Quintic_pow5_eq_canon q1 hq1); intro q2 hq2
        apply bind_same_post (Array.update st' lc q2) (array_update_allP hst' lc hq2); intro a1 ha1
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨ha1, by omega⟩, by omega⟩
      · have hnot : ¬ (lc < 24#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hst'
    · exact ⟨hst, hl⟩
  have hloop2 : ∀ (st : Array Q 24#usize) (lane : Usize), CanonArrF st → lane.val ≤ 24 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 st lane =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 st lane ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2 st lane = Result.ok r →
        CanonArrF r := by
    intro st lane hst hl
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2
    apply loop_wf_eq_post
      (meas := fun s : Array Q 24#usize × Usize => 24 - s.2.val)
      (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ 24)
      (Post := CanonArrF)
    · rintro ⟨st', lc⟩ ⟨hst', hlc⟩
      dsimp only at hst' hlc
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop2.body
      rw [eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24]
      by_cases hlt : lc.val < 24
      · have hcond : lc < 24#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hl1 : (Std.Usize.wrapping_add lc 1#usize).val = lc.val + 1 :=
          usize_add_val_of_lt lc 1#usize (by change lc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize st' lc) (array_index_allP hst' lc); intro q hq
        apply bind_same_post (Array.index_usize _ 1#usize) (array_index_allP ext_initial_24_canon 1#usize); intro row hrow
        apply bind_same_post (Array.index_usize row lc) (array_index_allP hrow lc); intro c hc
        apply bind_eq_post (Quintic_add_m31_eq_canon q c hq hc)
        intro q1 hq1
        apply bind_eq_post (Quintic_pow5_eq_canon q1 hq1); intro q2 hq2
        apply bind_same_post (Array.update st' lc q2) (array_update_allP hst' lc hq2); intro a1 ha1
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨ha1, by omega⟩, by omega⟩
      · have hnot : ¬ (lc < 24#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hst'
    · exact ⟨hst, hl⟩
  have hloop0 :
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 xor12_z z 0#usize =
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 xor12_z z 0#usize ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0 xor12_z z 0#usize = Result.ok r →
        CanonArrF r := by
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0
    apply loop_wf_eq_post
      (meas := fun s : Array Q 24#usize × Usize => AspisV2.aspis_statement.poseidon24.POSEIDON24_RATE.val - s.2.val)
      (I := fun s => CanonArrF s.1)
      (Post := CanonArrF)
    · rintro ⟨st', lc⟩ hst'
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f_loop0.body
      rw [eq_aspis_statement_poseidon24_POSEIDON24_RATE]
      by_cases hlt : lc.val < AspisV2.aspis_statement.poseidon24.POSEIDON24_RATE.val
      · have hcond : lc < AspisV2.aspis_statement.poseidon24.POSEIDON24_RATE := hlt
        simp only [hcond, ↓reduceIte]
        have hrle := usize_val_le_max AspisV2.aspis_statement.poseidon24.POSEIDON24_RATE
        have hl1 : (Std.Usize.wrapping_add lc 1#usize).val = lc.val + 1 :=
          usize_add_val_of_lt lc 1#usize (by change lc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize st' lc) (array_index_allP hst' lc); intro q hq
        apply bind_same_post (Array.index_usize xor12_z lc) (array_index_allP hxz lc); intro q1 hq1
        apply bind_eq_post (Quintic_add_eq_canon q q1 hq hq1); intro q2 hq2
        apply bind_same_post (Array.update st' lc q2) (array_update_allP hst' lc hq2); intro a ha
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨ha, by rw [hl1]; omega⟩
      · have hnot : ¬ (lc < AspisV2.aspis_statement.poseidon24.POSEIDON24_RATE) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hst'
    · exact hz
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f
  rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]
  apply bind_eq_post hloop0; intro st _
  apply bind_same_post _ (fun st1 hst1 => external_linear_lazy_24_f_canon st st1
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]; exact hst1))
  intro st1 hst1
  apply bind_eq_post (hloop1 st1 0#usize hst1 (by decide)); intro st2 _
  apply bind_same_post _ (fun st3 hst3 => external_linear_lazy_24_f_canon st2 st3
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]; exact hst3))
  intro st3 hst3
  apply bind_eq_post (hloop2 st3 0#usize hst3 (by decide)); intro st4 _
  apply bind_eq_post (external_linear_packed_24_f_eq_canon st4)
  rintro ⟨a, _⟩ ha
  finish_ok'; exact ha

private theorem eval_quad_24_f_eq_canon (z : Array Q 24#usize) (aux : Array Q 3#usize) (qw : Array Q 4#usize)
    (hz : CanonArrF z) (haux : CanonArrF aux) (hqw : CanonArrF qw) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f z aux qw =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f z aux qw ∧
    ∀ p, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f z aux qw = Result.ok p →
      CanonArrF p.1 ∧ CanonF p.2 := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f
  rw [eq_aspis_statement_poseidon24_INTERNAL_24,
    eq_aspis_core_field_quintic_Quintic_ZERO]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
  apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
  apply bind_same_post (Array.index_usize _ 0#usize) (array_index_allP internal_24_canon 0#usize); intro i0 hi0
  apply bind_same_post (Array.index_usize _ 4#usize) (array_index_allP internal_24_canon 4#usize); intro i1 hi1
  apply bind_same_post (Array.index_usize _ 8#usize) (array_index_allP internal_24_canon 8#usize); intro i2 hi2
  apply bind_same_post (Array.index_usize _ 12#usize) (array_index_allP internal_24_canon 12#usize); intro i3 hi3
  have hqw_s : AllP CanonF (Array.to_slice qw).val := by rw [to_slice_val]; exact hqw
  have hw0 : AllP (fun m : M31 => m.val < 2147483647) (Array.to_slice (Array.make 4#usize [i0, i1, i2, i3])).val := by
    rw [to_slice_val]
    exact array_make_allP 4#usize [i0, i1, i2, i3] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (m31_dot_eq_canon (Array.to_slice qw) _ hqw_s hw0 (by simp [to_slice_val, qw.property]) (by simp [to_slice_val, qw.property])); intro c0 hc0
  apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
  apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
  apply bind_same_post (Array.index_usize _ 1#usize) (array_index_allP internal_24_canon 1#usize); intro i4 hi4
  apply bind_same_post (Array.index_usize _ 5#usize) (array_index_allP internal_24_canon 5#usize); intro i5 hi5
  apply bind_same_post (Array.index_usize _ 9#usize) (array_index_allP internal_24_canon 9#usize); intro i6 hi6
  apply bind_same_post (Array.index_usize _ 13#usize) (array_index_allP internal_24_canon 13#usize); intro i7 hi7
  have hw1 : AllP (fun m : M31 => m.val < 2147483647) (Array.to_slice (Array.make 4#usize [i4, i5, i6, i7])).val := by
    rw [to_slice_val]
    exact array_make_allP 4#usize [i4, i5, i6, i7] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (m31_dot_eq_canon (Array.to_slice qw) _ hqw_s hw1 (by simp [to_slice_val, qw.property]) (by simp [to_slice_val, qw.property])); intro c1 hc1
  apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
  apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
  apply bind_same_post (Array.index_usize _ 2#usize) (array_index_allP internal_24_canon 2#usize); intro i8 hi8
  apply bind_same_post (Array.index_usize _ 6#usize) (array_index_allP internal_24_canon 6#usize); intro i9 hi9
  apply bind_same_post (Array.index_usize _ 10#usize) (array_index_allP internal_24_canon 10#usize); intro i10 hi10
  apply bind_same_post (Array.index_usize _ 14#usize) (array_index_allP internal_24_canon 14#usize); intro i11 hi11
  have hw2 : AllP (fun m : M31 => m.val < 2147483647) (Array.to_slice (Array.make 4#usize [i8, i9, i10, i11])).val := by
    rw [to_slice_val]
    exact array_make_allP 4#usize [i8, i9, i10, i11] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (m31_dot_eq_canon (Array.to_slice qw) _ hqw_s hw2 (by simp [to_slice_val, qw.property]) (by simp [to_slice_val, qw.property])); intro c2 hc2
  apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
  apply bind_same_triv _; intro _; apply bind_same_triv _; intro _
  apply bind_same_post (Array.index_usize _ 3#usize) (array_index_allP internal_24_canon 3#usize); intro i12 hi12
  apply bind_same_post (Array.index_usize _ 7#usize) (array_index_allP internal_24_canon 7#usize); intro i13 hi13
  apply bind_same_post (Array.index_usize _ 11#usize) (array_index_allP internal_24_canon 11#usize); intro i14 hi14
  apply bind_same_post (Array.index_usize _ 15#usize) (array_index_allP internal_24_canon 15#usize); intro i15 hi15
  have hw3 : AllP (fun m : M31 => m.val < 2147483647) (Array.to_slice (Array.make 4#usize [i12, i13, i14, i15])).val := by
    rw [to_slice_val]
    exact array_make_allP 4#usize [i12, i13, i14, i15] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (m31_dot_eq_canon (Array.to_slice qw) _ hqw_s hw3 (by simp [to_slice_val, qw.property]) (by simp [to_slice_val, qw.property])); intro c3 hc3
  apply bind_same_post (Array.index_usize z 0#usize) (array_index_allP hz 0#usize); intro q hq
  apply bind_eq_post (Quintic_add_eq_canon q c0 hq hc0); intro q1 hq1
  apply bind_eq_post (Quintic_pow5_eq_canon q1 hq1); intro q2 hq2
  apply bind_same_post (Array.update z 0#usize q2) (array_update_allP hz 0#usize hq2); intro z1 hz1
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z1 hz1); intro z2 hz2
  apply bind_same_post (Array.index_usize aux 0#usize) (array_index_allP haux 0#usize); intro q3 hq3
  apply bind_same_post (Array.index_usize z2 0#usize) (array_index_allP hz2 0#usize); intro q4 hq4
  apply bind_eq_post (Quintic_sub_eq_canon q3 q4 hq3 hq4); intro ru1 hru1
  apply bind_eq_post (Quintic_add_eq_canon q3 c1 hq3 hc1); intro q5 hq5
  apply bind_eq_post (Quintic_pow5_eq_canon q5 hq5); intro q6 hq6
  apply bind_same_post (Array.update z2 0#usize q6) (array_update_allP hz2 0#usize hq6); intro z3 hz3
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z3 hz3); intro z4 hz4
  apply bind_same_post (Array.index_usize aux 1#usize) (array_index_allP haux 1#usize); intro q7 hq7
  apply bind_same_post (Array.index_usize z4 0#usize) (array_index_allP hz4 0#usize); intro q8 hq8
  apply bind_eq_post (Quintic_sub_eq_canon q7 q8 hq7 hq8); intro ru2 hru2
  apply bind_eq_post (Quintic_add_eq_canon q7 c2 hq7 hc2); intro q9 hq9
  apply bind_eq_post (Quintic_pow5_eq_canon q9 hq9); intro q10 hq10
  apply bind_same_post (Array.update z4 0#usize q10) (array_update_allP hz4 0#usize hq10); intro z5 hz5
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z5 hz5); intro z6 hz6
  apply bind_same_post (Array.index_usize aux 2#usize) (array_index_allP haux 2#usize); intro q11 hq11
  apply bind_same_post (Array.index_usize z6 0#usize) (array_index_allP hz6 0#usize); intro q12 hq12
  apply bind_eq_post (Quintic_sub_eq_canon q11 q12 hq11 hq12); intro ru3 hru3
  apply bind_eq_post (Quintic_add_eq_canon q11 c3 hq11 hc3); intro q13 hq13
  apply bind_eq_post (Quintic_pow5_eq_canon q13 hq13); intro q14 hq14
  apply bind_same_post (Array.update z6 0#usize q14) (array_update_allP hz6 0#usize hq14); intro z7 hz7
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z7 hz7); intro z8 hz8
  apply bind_eq_post (array_from_fn_eq_allP 6#usize
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic z8
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic z8
    CanonF (fun idx hidx => pack6_call_eq_ok z8 hz8 idx hidx))
  intro ps hps
  have hpas : AllP CanonF (Array.to_slice (Array.make 4#usize [ru1, ru2, ru3, AspisV2.aspis_core.field.quintic.Quintic.ZERO])).val := by
    rw [to_slice_val]; exact array_make_allP 4#usize _ (hl := rfl) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hru1
      · exact hru2
      · exact hru3
      · exact Quintic_ZERO_canon)
  apply bind_eq_post (pack_base4_eq_canon _ hpas); intro pa hpa
  finish_ok'; exact ⟨hps, hpa⟩

theorem evaluate_poseidon24_quad_f_eq_canon (openings : QuadOpen) (selectors : PosSel)
    (ho : CanonQuadOpen openings) (hs : CanonPosSel selectors) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f openings selectors =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f openings selectors ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f openings selectors = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  have hloop : ∀ (leading full quad dbl : Array Q 6#usize) (weights : Array Q 4#usize) (blk9 : Prep9) (blk5 : Prep)
      (out : Array Q 7#usize) (g : Usize),
      CanonArrF leading → CanonArrF full → CanonArrF quad → CanonArrF dbl →
      CanonArrF weights → PreparedRel blk9 blk5 → CanonArrF out → g.val ≤ 6 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
        openings.succ_z leading full quad dbl weights blk9 out g =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
        openings.succ_z leading full quad dbl weights blk5 out g ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
        openings.succ_z leading full quad dbl weights blk9 out g = Result.ok r → CanonArrF r := by
    intro leading full quad dbl weights blk9 blk5 out g hl hf hqd hdb hw hblk hout hg
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
    apply loop_wf_eq_post
      (meas := fun s : Array Q 7#usize × Usize => 6 - s.2.val)
      (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ 6)
      (Post := CanonArrF)
    · rintro ⟨oc, gc⟩ ⟨hoc, hgc⟩
      dsimp only at hoc hgc
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body
        AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop.body
      by_cases hlt : gc.val < 6
      · have hcond : gc < 6#usize := hlt
        simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have hg1 : (Std.Usize.wrapping_add gc 1#usize).val = gc.val + 1 :=
          usize_add_val_of_lt gc 1#usize (by change gc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post _ (array_index_range_allP ho.2.1 _ _); intro s1 hs1
        apply bind_eq_post (pack_base4_eq_canon s1 hs1)
        intro tgt htgt
        apply bind_same_post (Array.index_usize leading gc) (array_index_allP hl gc); intro q hq
        apply bind_eq_post (Quintic_sub_eq_canon tgt q htgt hq); intro q1 hq1
        apply bind_same_post (Array.index_usize full gc) (array_index_allP hf gc); intro q2 hq2
        apply bind_eq_post (Quintic_sub_eq_canon tgt q2 htgt hq2); intro q3 hq3
        apply bind_same_post (Array.index_usize quad gc) (array_index_allP hqd gc); intro q4 hq4
        apply bind_eq_post (Quintic_sub_eq_canon tgt q4 htgt hq4); intro q5 hq5
        apply bind_same_post (Array.index_usize dbl gc) (array_index_allP hdb gc); intro q6 hq6
        apply bind_eq_post (Quintic_sub_eq_canon tgt q6 htgt hq6); intro q7 hq7
        have hdiffs : CanonArrF (Array.make 4#usize [q1, q3, q5, q7]) :=
          array_make_allP 4#usize [q1, q3, q5, q7] (hl := rfl) (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        apply bind_eq_post (sum_products4_eq_canon weights _ hw hdiffs); intro q8 hq8
        apply bind_eq_post (Prepared_mul_eq_canon_rel blk9 blk5 q8 hblk hq8); intro q9 hq9
        apply bind_same_post (Array.update oc gc q9) (array_update_allP hoc gc hq9); intro a1 ha1
        finish_ok'; exact ⟨⟨ha1, by omega⟩, by omega⟩
      · have hnot : ¬ (gc < 6#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok'; exact hoc
    · exact ⟨hout, hg⟩
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f
  rw [eq_aspis_core_field_quintic_Quintic_ZERO]
  apply bind_same_post (Array.index_usize selectors.local 0#usize) (array_index_allP hs.2 0#usize); intro llow hllow
  apply bind_same_post (Array.index_usize selectors.local 1#usize) (array_index_allP hs.2 1#usize); intro q hq
  apply bind_same_post (Array.index_usize selectors.local 9#usize) (array_index_allP hs.2 9#usize); intro q1 hq1
  apply bind_eq_post (Quintic_add_eq_canon q q1 hq hq1); intro q2 hq2
  apply bind_same_post (Array.index_usize selectors.local 10#usize) (array_index_allP hs.2 10#usize); intro q3 hq3
  apply bind_eq_post (Quintic_add_eq_canon q2 q3 hq2 hq3); intro flow hflow
  apply bind_same_post (Array.index_usize selectors.local 2#usize) (array_index_allP hs.2 2#usize); intro q4 hq4
  apply bind_same_post (Array.index_usize selectors.local 3#usize) (array_index_allP hs.2 3#usize); intro q5 hq5
  apply bind_eq_post (Quintic_add_eq_canon q4 q5 hq4 hq5); intro q6 hq6
  apply bind_same_post (Array.index_usize selectors.local 4#usize) (array_index_allP hs.2 4#usize); intro q7 hq7
  apply bind_eq_post (Quintic_add_eq_canon q6 q7 hq6 hq7); intro q8 hq8
  apply bind_same_post (Array.index_usize selectors.local 5#usize) (array_index_allP hs.2 5#usize); intro q9 hq9
  apply bind_eq_post (Quintic_add_eq_canon q8 q9 hq8 hq9); intro qlow hqlow
  apply bind_same_post (Array.index_usize selectors.local 6#usize) (array_index_allP hs.2 6#usize); intro q10 hq10
  apply bind_same_post (Array.index_usize selectors.local 7#usize) (array_index_allP hs.2 7#usize); intro q11 hq11
  apply bind_eq_post (Quintic_add_eq_canon q10 q11 hq10 hq11); intro q12 hq12
  apply bind_same_post (Array.index_usize selectors.local 8#usize) (array_index_allP hs.2 8#usize); intro q13 hq13
  apply bind_eq_post (Quintic_add_eq_canon q12 q13 hq12 hq13); intro dlow hdlow
  apply bind_eq_post (eval_leading_24_f_eq_canon openings.z openings.xor12_z ho.1 ho.2.2.1); intro leading hleading
  apply bind_eq_post (eval_full_24_f_eq_canon openings.z _ ho.1); intro full hfull
  have hqw : CanonArrF (Array.make 4#usize [q4, q5, q7, q9]) :=
    array_make_allP 4#usize [q4, q5, q7, q9] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (eval_quad_24_f_eq_canon openings.z openings.aux _ ho.1 ho.2.2.2 hqw)
  rintro ⟨quad, qaux⟩ ⟨hquad, hqaux⟩
  have hdw : CanonArrF (Array.make 3#usize [q10, q11, q13]) :=
    array_make_allP 3#usize [q10, q11, q13] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (eval_double_24_f_eq_canon openings.z _ ho.1 hdw); intro dbl hdbl
  obtain ⟨blk9, blk5, hblk9, hblk5, hblk⟩ := Prepared_new_rel_canon selectors.block hs.1
  simp only [hblk9, hblk5, Aeneas.Std.bind_ok]
  have hwts : CanonArrF (Array.make 4#usize [llow, flow, qlow, dlow]) :=
    array_make_allP 4#usize [llow, flow, qlow, dlow] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (hloop leading full quad dbl _ blk9 blk5 (Array.repeat 7#usize _) 0#usize
    hleading hfull hquad hdbl hwts hblk (array_repeat_allP 7#usize Quintic_ZERO_canon) (by decide))
  intro out1 hout1
  apply bind_eq_post (Quintic_mul_eq_canon qlow qaux hqlow hqaux); intro q14 hq14
  apply bind_eq_post (Prepared_mul_eq_canon_rel blk9 blk5 q14 hblk hq14); intro q15 hq15
  exact ⟨rfl, array_update_allP hout1 6#usize hq15⟩

/-! ## Section 6: Equality & Terminal loops -/

theorem equality_value_24_eq_canon (left right : Array Q 10#usize)
    (hl : CanonArrF left) (hr : CanonArrF right) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 left right =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 left right ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24 left right = Result.ok r →
      CanonF r := by
  have hmax := usize_max_ge_32
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24
  rw [eq_aspis_core_field_quintic_Quintic_ONE]
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop
  apply loop_wf_eq_post
    (meas := fun s : Q × Usize => 10 - s.2.val)
    (I := fun s => CanonF s.1 ∧ s.2.val ≤ 10)
    (Post := CanonF)
  · rintro ⟨acc, i⟩ ⟨hacc, hi⟩
    dsimp only at hacc hi
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.equality_value_24_loop.body
    rw [eq_aspis_core_field_quintic_Quintic_ONE]
    by_cases hlt : i.val < 10
    · have hcond : i < 10#usize := hlt
      simp only [hcond, ↓reduceIte]
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val_of_lt i 1#usize (by change i.val + 1 ≤ Usize.max; omega)
      apply bind_same_post (Array.index_usize left i) (array_index_allP hl i); intro q hq
      apply bind_same_post (Array.index_usize right i) (array_index_allP hr i); intro q1 hq1
      apply bind_eq_post (Quintic_mul_eq_canon q q1 hq hq1); intro p hp
      apply bind_eq_post (Quintic_sub_eq_canon _ q Quintic_ONE_canon hq); intro q2 hq2
      apply bind_eq_post (Quintic_sub_eq_canon q2 q1 hq2 hq1); intro q3 hq3
      apply bind_eq_post (Quintic_add_eq_canon p p hp hp); intro q4 hq4
      apply bind_eq_post (Quintic_add_eq_canon q3 q4 hq3 hq4); intro term hterm
      apply bind_eq_post (Quintic_mul_eq_canon acc term hacc hterm); intro acc1 hacc1
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      finish_ok; exact ⟨⟨hacc1, by omega⟩, by omega⟩
    · have hnot : ¬ (i < 10#usize) := hlt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hacc
  · exact ⟨Quintic_ONE_canon, by decide⟩

theorem terminal_f5w24_loop1_eq_canon (semantic : Array Q 24#usize) (p_theta9 : Prep9) (p_theta5 : Prep)
    (comp : Q) (i : Usize) (hsem : CanonArrF semantic) (hp : PreparedRel p_theta9 p_theta5) (hc : CanonF comp) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 semantic p_theta9 comp i =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 semantic p_theta5 comp i ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 semantic p_theta9 comp i = Result.ok r →
      CanonF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1
  apply loop_wf_eq_post
    (meas := fun s : Q × Usize => s.2.val)
    (I := fun s => CanonF s.1)
    (Post := CanonF)
  · rintro ⟨cp, ic⟩ hcp
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1.body
    by_cases hgt : ic.val > 0
    · have hcond : ic > 0#usize := hgt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hi1 : (Std.Usize.wrapping_sub ic 1#usize).val = ic.val - 1 :=
        usize_sub_val_of_le ic 1#usize (by change 1 ≤ ic.val; omega)
      apply bind_same_post (Array.index_usize semantic _) (array_index_allP hsem _); intro q hq
      apply bind_eq_post (Prepared_mul_add_eq_canon_rel p_theta9 p_theta5 cp q hp hcp hq); intro cp1 hcp1
      finish_ok; exact ⟨hcp1, by omega⟩
    · have hnot : ¬ (ic > 0#usize) := hgt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hcp
  · exact hc

theorem terminal_f5w24_loop2_eq_canon (poseidon : Array Q 7#usize) (p_theta9 : Prep9) (p_theta5 : Prep)
    (comp : Q) (i : Usize) (hpos : CanonArrF poseidon) (hp : PreparedRel p_theta9 p_theta5) (hc : CanonF comp) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 poseidon p_theta9 comp i =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 poseidon p_theta5 comp i ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 poseidon p_theta9 comp i = Result.ok r →
      CanonF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2
  apply loop_wf_eq_post
    (meas := fun s : Q × Usize => s.2.val)
    (I := fun s => CanonF s.1)
    (Post := CanonF)
  · rintro ⟨cp, ic⟩ hcp
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2.body
    by_cases hgt : ic.val > 0
    · have hcond : ic > 0#usize := hgt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hi1 : (Std.Usize.wrapping_sub ic 1#usize).val = ic.val - 1 :=
        usize_sub_val_of_le ic 1#usize (by change 1 ≤ ic.val; omega)
      apply bind_same_post (Array.index_usize poseidon _) (array_index_allP hpos _); intro q hq
      apply bind_eq_post (Prepared_mul_add_eq_canon_rel p_theta9 p_theta5 cp q hp hcp hq); intro cp1 hcp1
      finish_ok; exact ⟨hcp1, by omega⟩
    · have hnot : ¬ (ic > 0#usize) := hgt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hcp
  · exact hc

#print axioms Selectors24_row_eq_canon
#print axioms Selectors24_boxed_at_point_eq_canon
#print axioms add_path_lanes_24_eq_canon
#print axioms add_value_lanes_24_eq_canon
#print axioms add_occupancy_lanes_24_eq_canon
#print axioms add_public_digest_lanes_24_eq_canon
#print axioms copy_residual_24_eq_canon
#print axioms pattern_values_windowed_24_eq_canon
#print axioms evaluate_poseidon24_quad_f_eq_canon
#print axioms equality_value_24_eq_canon
#print axioms terminal_f5w24_loop1_eq_canon
#print axioms terminal_f5w24_loop2_eq_canon

end V2.NKRefine.FoldpinStatement
