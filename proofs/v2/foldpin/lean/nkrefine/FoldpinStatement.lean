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
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.red1 x = Result.ok r → r.val < 2147483647 := by
  intro r hr
  obtain ⟨r', hr', _, hlt⟩ := red1_pin9_ok x
  rw [hr', Result.ok.injEq] at hr; subst hr; exact hlt

theorem red_u64_pin9_canon (x : Std.U64) :
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.red_u64 x = Result.ok r → r.val < 2147483647 := by
  intro r hr
  unfold AspisV2Pin8.aspis_core.field.quintic.red_u64 at hr
  exact red1_pin9_canon x r hr

private theorem canonF_make5 (r0 r1 r2 r3 r4 : Std.U32)
    (h0 : r0.val < 2147483647) (h1 : r1.val < 2147483647) (h2 : r2.val < 2147483647)
    (h3 : r3.val < 2147483647) (h4 : r4.val < 2147483647) :
    CanonF (Array.make 5#usize [r0, r1, r2, r3, r4]) := by
  intro k hk
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4

private theorem bind_ok_eq_post {α β : Type} {m1 m2 : Result α} {a1 a2 : α}
    {k1 k2 : α → Result β} {Q : β → Prop}
    (h1 : m1 = Result.ok a1) (h2 : m2 = Result.ok a2)
    (hk : k1 a1 = k2 a2 ∧ ∀ y, k1 a1 = Result.ok y → Q y) :
    (m1 >>= k1) = (m2 >>= k2) ∧ ∀ y, (m1 >>= k1) = Result.ok y → Q y := by
  rw [h1, h2]; simp only [Aeneas.Std.bind_tc_ok]; exact hk

private theorem arr5_update_ok_stmt {α : Type} (a : Array α 5#usize) (i : Usize) (hi : i.val < 5) (v : α) :
    ∃ a', Array.update a i v = Result.ok a' := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, a.property]),
    by unfold Array.update; simp [List.getElem?_eq_getElem hlen]⟩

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

theorem pack_base4_canon (s : Slice Q) :
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.pack_base4 s = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_core.field.quintic.pack_base4
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine bind_triv_only _ fun q => ?_
  refine bind_triv_only _ fun q1 => ?_
  refine bind_triv_only _ fun q2 => ?_
  refine bind_triv_only _ fun q3 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r0 hr0 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r1 hr1 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r2 hr2 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r3 hr3 => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_triv_only _ fun _ => ?_
  refine bind_post_only _ (red1_pin9_canon _) fun r4 hr4 => ?_
  intro res hres; rw [Result.ok.injEq] at hres; subst hres
  exact canonF_make5 r0 r1 r2 r3 r4 hr0 hr1 hr2 hr3 hr4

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

theorem Quintic_add_m31_canon (a : Q) (c : Std.U32) (ha : CanonF a) (hc : c.val < 2147483647) :
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 a c = Result.ok r → CanonF r := by
  intro r hr
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 at hr
  obtain ⟨a0, h0, g0⟩ := arr5_idx_ok a 0#usize (by decide)
  obtain ⟨a1, h1, g1⟩ := arr5_idx_ok a 1#usize (by decide)
  obtain ⟨a2, h2, g2⟩ := arr5_idx_ok a 2#usize (by decide)
  obtain ⟨a3, h3, g3⟩ := arr5_idx_ok a 3#usize (by decide)
  obtain ⟨a4, h4, g4⟩ := arr5_idx_ok a 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at g0 g1 g2 g3 g4
  have ca0 : a0.val < 2147483647 := by have := ha 0 (by decide); rw [g0] at this; exact this
  have ca1 : a1.val < 2147483647 := by have := ha 1 (by decide); rw [g1] at this; exact this
  have ca2 : a2.val < 2147483647 := by have := ha 2 (by decide); rw [g2] at this; exact this
  have ca3 : a3.val < 2147483647 := by have := ha 3 (by decide); rw [g3] at this; exact this
  have ca4 : a4.val < 2147483647 := by have := ha 4 (by decide); rw [g4] at this; exact this
  simp only [h0, h1, h2, h3, h4, Aeneas.Std.lift, Aeneas.Std.bind_ok] at hr
  set s := Std.U32.wrapping_add a0 c
  have hs : s.val = a0.val + c.val := by
    dsimp only [s]; rw [Std.U32.wrapping_add_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt (by change a0.val + c.val < 4294967296; omega)
  have hp : AspisV2Pin8.aspis_core.field.quintic.P_U32.val = 2147483647 := by
    rw [eq_aspis_core_field_quintic_P_U32]; exact p_u32_val
  split_ifs at hr with hge
  · simp only [Aeneas.Std.bind_ok, Result.ok.injEq] at hr; subst hr
    have hl0 : (Std.U32.wrapping_sub s AspisV2Pin8.aspis_core.field.quintic.P_U32).val < 2147483647 := by
      have hge' : 2147483647 ≤ s.val := by rw [← hp]; exact hge
      rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hp]
      change (s.val + (4294967296 - 2147483647)) % 4294967296 < 2147483647
      omega
    exact canonF_make5 _ a1 a2 a3 a4 hl0 ca1 ca2 ca3 ca4
  · simp only [Aeneas.Std.bind_ok, Result.ok.injEq] at hr; subst hr
    have hl0 : s.val < 2147483647 := by rw [← hp]; exact lt_of_not_ge hge
    exact canonF_make5 s a1 a2 a3 a4 hl0 ca1 ca2 ca3 ca4

theorem Quintic_pow5_eq_canon (a : Q) (ha : CanonF a) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 a =
      AspisV2.aspis_core.field.quintic.Quintic.pow5 a ∧
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 a = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5
    AspisV2.aspis_core.field.quintic.Quintic.pow5
  apply bind_eq_post (Quintic_square_eq_canon a ha); intro s hs
  apply bind_eq_post (Quintic_square_eq_canon s hs); intro q hq
  exact Quintic_mul_eq_canon q a hq ha

theorem lift_m31_canon (v : M31) (hv : v.val < 2147483647) :
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31 v = Result.ok r → CanonF r := by
  intro r hr
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.lift_m31
    AspisV2Pin8.aspis_core.field.quintic.Quintic.from_m31 at hr
  rw [Result.ok.injEq] at hr; subst hr
  exact canonF_make5 v 0#u32 0#u32 0#u32 0#u32 hv (by decide) (by decide) (by decide) (by decide)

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
  have hinner : ∀ (x : Prep) (out : Array Q N) (idx : Usize),
      CanonPrep x → CanonArrF out →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 out x idx =
        AspisV2.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 out x idx ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.Selectors24.expand_loop0_loop0 out x idx = Result.ok r →
        CanonArrF r := by
    intro x out idx hx hout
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
        apply bind_eq_post (Prepared_mul_eq_canon x parent hx hp); intro right hright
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
      apply bind_eq_post (Prepared_new_eq_canon q hq); intro x hx
      apply bind_eq_post (hinner x o len hx ho); intro o1 ho1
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

theorem sum_high_canon (sel : Sel24) (ranges : Slice (core.ops.range.Range Usize)) (hsel : CanonSel24 sel) :
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high sel ranges = Result.ok r → CanonF r := by
  have hinner : ∀ (i : Usize) (acc : Q) (b : Usize), CanonF acc →
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0 sel acc i b = Result.ok r →
        r.1 = sel ∧ CanonF r.2 := by
    intro i acc b hacc
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0
    apply loop_wf_post_only
      (meas := fun s : Q × Usize => i.val - s.2.val)
      (I := fun s => CanonF s.1)
      (Post := fun r : Sel24 × Q => r.1 = sel ∧ CanonF r.2)
    · rintro ⟨ac, bc⟩ hac
      unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0_loop0.body
      by_cases hlt : bc.val < i.val
      · have hcond : bc < i := hlt
        simp only [hcond, ↓reduceIte]
        have hile := usize_val_le_max i
        have hb1 : (Std.Usize.wrapping_add bc 1#usize).val = bc.val + 1 :=
          usize_add_val_of_lt bc 1#usize (by change bc.val + 1 ≤ Usize.max; omega)
        refine bind_post_only (Array.index_usize sel.high bc) (array_index_allP hsel.1 bc) fun q hq => ?_
        refine bind_post_only _ (Quintic_add_eq_canon ac q hac hq).2 fun ac1 hac1 => ?_
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; dsimp only; exact ⟨hac1, by rw [hb1]; omega⟩
      · have hnot : ¬ (bc < i) := hlt
        simp only [hnot, ↓reduceIte]
        intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; exact ⟨rfl, hac⟩
    · exact hacc
  intro r hr
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high at hr
  rw [eq_aspis_core_field_quintic_Quintic_ZERO] at hr
  refine bind_triv_only _ (fun iter => ?_) r hr
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0
  apply loop_wf_post_only
    (meas := fun s : core.slice.iter.Iter (core.ops.range.Range Usize) × Sel24 × Q => s.1.slice.val.length - s.1.i)
    (I := fun s => s.2.1 = sel ∧ CanonF s.2.2)
    (Post := CanonF)
  · rintro ⟨it, s', ac⟩ ⟨hs', hac⟩
    dsimp only at hs' hac; subst s'
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.sum_high_loop0.body
      core.slice.iter.IteratorSliceIter.next
    by_cases hlt : it.i < (Slice.len it.slice).val
    · simp only [hlt, ↓reduceDIte, Aeneas.Std.bind_ok]
      refine bind_post_only _ (hinner _ ac _ hac) fun p hp => ?_
      rcases p with ⟨s1, ac1⟩; rcases hp with ⟨hs1, hac1⟩
      intro cf hcf
      change Result.ok (ControlFlow.cont ({ slice := it.slice, i := it.i + 1 }, s1, ac1)) = Result.ok cf at hcf
      rw [Result.ok.injEq] at hcf; subst hcf
      dsimp only
      have hlen : (Slice.len it.slice).val = it.slice.val.length := Slice.len_val it.slice
      exact ⟨⟨hs1, hac1⟩, by omega⟩
    · simp only [hlt, ↓reduceDIte, Aeneas.Std.bind_ok]
      intro cf hcf
      change Result.ok (ControlFlow.done ac) = Result.ok cf at hcf
      rw [Result.ok.injEq] at hcf; subst hcf; exact hac
  · exact ⟨rfl, Quintic_ZERO_canon⟩

theorem add_preweighted_canon (packed : Array Q 24#usize) (offset : Usize) (vals : Slice Q)
    (hpk : CanonArrF packed) :
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted packed offset vals = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop
  apply loop_wf_post_only
    (meas := fun s : Array Q 24#usize × Usize => vals.val.length - s.2.val)
    (I := fun s => CanonArrF s.1 ∧ s.2.val ≤ vals.val.length)
    (Post := CanonArrF)
  · rintro ⟨pk, i⟩ ⟨hpkc, hile⟩
    dsimp only at hpkc hile
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_loop.body
    by_cases hlt : i.val < vals.val.length
    · have hcond : i < Slice.len vals := by show i.val < (Slice.len vals).val; rw [Slice.len_val]; exact hlt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hmax : vals.val.length ≤ Usize.max := by
        have := usize_val_le_max (Slice.len vals); rw [Slice.len_val] at this; exact this
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val_of_lt i 1#usize (by change i.val + 1 ≤ Usize.max; omega)
      refine bind_triv_only _ fun _ => ?_
      refine bind_triv_only _ fun p1 => ?_
      refine bind_post_only (Array.index_usize pk _) (array_index_allP hpkc _) fun q1 hq1 => ?_
      refine bind_post_only _ (pack_base4_canon _) fun q2 hq2 => ?_
      refine bind_post_only _ (Quintic_add_eq_canon q1 q2 hq1 hq2).2 fun q3 hq3 => ?_
      refine bind_post_only (Array.update pk _ q3) (array_update_allP hpkc _ hq3) fun a ha => ?_
      intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; dsimp only; exact ⟨⟨ha, by rw [hi1]; omega⟩, by rw [hi1]; omega⟩
    · have hnot : ¬ (i < Slice.len vals) := by show ¬ (i.val < (Slice.len vals).val); rw [Slice.len_val]; exact hlt
      simp only [hnot, ↓reduceIte]
      intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; exact hpkc
  · exact ⟨hpk, by change 0 ≤ vals.val.length; omega⟩

theorem add_preweighted_shared_eq_canon (packed : Array Q 24#usize) (offset : Usize)
    (vals : Slice Q) (selector : Q) (hpk : CanonArrF packed) (hsel : CanonF selector) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared packed offset vals selector =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared packed offset vals selector ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_preweighted_shared packed offset vals selector = Result.ok r →
      CanonArrF r := by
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
      eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted_shared_loop0_loop0,
      eq_aspis_core_field_quintic_pack_base4]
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
      apply bind_same_triv _; intro p1
      apply bind_same_post (Array.index_usize pk _) (array_index_allP hpkc _); intro q hq
      apply bind_same_post _ (fun q1 hq1 => pack_base4_canon _ q1 (by rw [eq_aspis_core_field_quintic_pack_base4]; exact hq1))
      intro q1 hq1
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
    (hpk : CanonArrF packed) (hz : CanonArrF openings.z) (hsel : CanonSel24 sel) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 packed openings sel =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 packed openings sel ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24 packed openings sel = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_path_lanes_24
  rw [eq_aspis_statement_pool_v1_f5w24_terminal_sum_high,
    eq_aspis_core_field_quintic_Quintic_ONE,
    eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted,
    eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic,
    eq_aspis_statement_pool_v1_f5w24_terminal_add_path_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_post _ (fun q hq => sum_high_canon sel _ hsel q (by rw [eq_aspis_statement_pool_v1_f5w24_terminal_sum_high]; exact hq))
  intro q hq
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
  apply bind_same_post _ (fun pk1 hpk1 => add_preweighted_canon packed 24#usize _ hpk pk1
    (by rw [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted]; exact hpk1))
  intro pk1 hpk1
  apply bind_same_triv _; intro l
  apply bind_same_triv _; intro r
  apply bind_eq_post (add_preweighted_shared_eq_canon pk1 25#usize _ left hpk1 hleft); intro pk2 hpk2
  exact add_preweighted_shared_eq_canon pk2 35#usize _ right hpk2 hright

theorem reconstruct_10_24_canon (v : Array Q 24#usize) (hv : CanonArrF v) :
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24 v = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24
  refine bind_post_only (Array.index_usize v 9#usize) (array_index_allP hv 9#usize) fun acc hacc => ?_
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop
  apply loop_wf_post_only
    (meas := fun s : Q × Usize => s.2.val)
    (I := fun s => CanonF s.1)
    (Post := CanonF)
  · rintro ⟨ac, ic⟩ hac
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.reconstruct_10_24_loop.body
    by_cases hgt : ic.val > 0
    · have hcond : ic > 0#usize := hgt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hi1 : (Std.Usize.wrapping_sub ic 1#usize).val = ic.val - 1 :=
        usize_sub_val_of_le ic 1#usize (by change 1 ≤ ic.val; omega)
      refine bind_post_only _ (Quintic_add_eq_canon ac ac hac hac).2 fun q hq => ?_
      refine bind_post_only (Array.index_usize v _) (array_index_allP hv _) fun q1 hq1 => ?_
      refine bind_post_only _ (Quintic_add_eq_canon q q1 hq hq1).2 fun ac1 hac1 => ?_
      intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; dsimp only; exact ⟨hac1, by rw [hi1]; omega⟩
    · have hnot : ¬ (ic > 0#usize) := hgt
      simp only [hnot, ↓reduceIte]
      intro cf hcf; rw [Result.ok.injEq] at hcf; subst hcf; exact hac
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
    eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24,
    eq_aspis_statement_pool_v1_f5w24_terminal_lift_m31,
    eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted]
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
  apply bind_same_post _ (fun q6 hq6 => reconstruct_10_24_canon openings.z hz q6
    (by rw [eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24]; exact hq6))
  intro q6 hq6
  apply bind_same_post _ (fun q7 hq7 => reconstruct_10_24_canon openings.succ_z hsz q7
    (by rw [eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24]; exact hq7))
  intro q7 hq7
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_eq_post (Quintic_mul_m31_eq_canon q7 _ hq7 (by decide)); intro q8 hq8
  apply bind_eq_post (Quintic_add_eq_canon q6 q8 hq6 hq8); intro q9 hq9
  apply bind_same_post _ (fun q10 hq10 => reconstruct_10_24_canon openings.xor12_z hxz q10
    (by rw [eq_aspis_statement_pool_v1_f5w24_terminal_reconstruct_10_24]; exact hq10))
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
  apply bind_eq_post (add_preweighted_shared_eq_canon packed 48#usize _ rsel hpk hrsel); intro pk1 hpk1
  apply bind_eq_post (Selectors24_row_eq_canon sel _ hsel); intro csel hcsel
  apply bind_eq_post (hloop1 rng4 (Array.repeat 31#usize _) _ 0#usize hrng4
    (array_repeat_allP 31#usize Quintic_ZERO_canon) Quintic_ZERO_canon (by decide))
  rintro ⟨part1, prec⟩ ⟨hpart1, hprec⟩
  apply bind_same_post (Array.index_usize openings.z 2#usize) (array_index_allP hz 2#usize); intro q16 hq16
  apply bind_eq_post (Quintic_sub_eq_canon q16 prec hq16 hprec); intro q17 hq17
  apply bind_same_post (Array.update part1 30#usize q17) (array_update_allP hpart1 30#usize hq17); intro part2 hpart2
  apply bind_eq_post (add_preweighted_shared_eq_canon pk1 48#usize _ csel hpk1 hcsel); intro pk2 hpk2
  apply bind_same_post (Array.index_usize openings.z 0#usize) (array_index_allP hz 0#usize); intro q18 hq18
  apply bind_same_post (Array.index_usize openings.z 1#usize) (array_index_allP hz 1#usize); intro q19 hq19
  apply bind_eq_post (Quintic_sub_eq_canon q18 q19 hq18 hq19); intro q20 hq20
  apply bind_eq_post (Quintic_sub_eq_canon q20 q16 hq20 hq16); intro q21 hq21
  apply bind_eq_post (Quintic_mul_eq_canon csel q21 hcsel hq21); intro q22 hq22
  apply bind_same_post (Array.index_usize openings.succ_z 0#usize) (array_index_allP hsz 0#usize); intro q23 hq23
  apply bind_same_post (Array.index_usize openings.succ_z 1#usize) (array_index_allP hsz 1#usize); intro q24 hq24
  apply bind_eq_post (Quintic_sub_eq_canon q23 q24 hq23 hq24); intro q25 hq25
  apply bind_same_post _ (fun q26 hq26 => lift_m31_canon fee hfee q26
    (by rw [eq_aspis_statement_pool_v1_f5w24_terminal_lift_m31]; exact hq26))
  intro q26 hq26
  apply bind_eq_post (Quintic_sub_eq_canon q25 q26 hq25 hq26); intro q27 hq27
  apply bind_eq_post (Quintic_mul_eq_canon csel q27 hcsel hq27); intro q28 hq28
  exact ⟨rfl, fun r hr => add_preweighted_canon pk2 81#usize _ hpk2 r
    (by rw [eq_aspis_statement_pool_v1_f5w24_terminal_add_preweighted]; exact hr)⟩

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
  exact add_preweighted_shared_eq_canon packed 0#usize _ inp hpk hinp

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

private def DotsRel (n : ℕ) (d9 d5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize) : Prop :=
  ∀ i < 10, ∃ s9 s5, d9.val[i]? = some s9 ∧ d5.val[i]? = some s5 ∧
    s9.count.val ≤ n ∧ ScalarDotRel s9 s5

private theorem push_digest_rel {n : ℕ} (hn : n + 1 < 4294967296)
    {d9 d5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize}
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
    (meas := fun s : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize × Usize => 10 - s.2.val)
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
      obtain ⟨s9', s5', hp9, hp5, hsr'⟩ := ScalarDot_push_rel hsr (by omega) hh cm
      have hcnt' : s9'.count.val ≤ n + 1 := by
        unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push at hp9
        obtain ⟨x0, hx0, _⟩ := arr5_idx_ok h 0#usize (by decide)
        obtain ⟨x1, hx1, _⟩ := arr5_idx_ok h 1#usize (by decide)
        obtain ⟨x2, hx2, _⟩ := arr5_idx_ok h 2#usize (by decide)
        obtain ⟨x3, hx3, _⟩ := arr5_idx_ok h 3#usize (by decide)
        obtain ⟨x4, hx4, _⟩ := arr5_idx_ok h 4#usize (by decide)
        simp only [hx0, hx1, hx2, hx3, hx4, Aeneas.Std.lift, Aeneas.Std.bind_ok] at hp9
        obtain ⟨v0, hv0, _⟩ := arr5_idx_ok s9.sums 0#usize (by decide)
        rw [hv0] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        obtain ⟨b1, hb1⟩ := arr5_update_ok_stmt s9.sums 0#usize (by decide) _; rw [hb1] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        obtain ⟨v1, hv1, _⟩ := arr5_idx_ok b1 1#usize (by decide); rw [hv1] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        obtain ⟨b2, hb2⟩ := arr5_update_ok_stmt b1 1#usize (by decide) _; rw [hb2] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        obtain ⟨v2, hv2, _⟩ := arr5_idx_ok b2 2#usize (by decide); rw [hv2] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        obtain ⟨b3, hb3⟩ := arr5_update_ok_stmt b2 2#usize (by decide) _; rw [hb3] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        obtain ⟨v3, hv3, _⟩ := arr5_idx_ok b3 3#usize (by decide); rw [hv3] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        obtain ⟨b4, hb4⟩ := arr5_update_ok_stmt b3 3#usize (by decide) _; rw [hb4] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        obtain ⟨v4, hv4, _⟩ := arr5_idx_ok b4 4#usize (by decide); rw [hv4] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        have hm4 : ∃ p, Array.index_mut_usize b4 4#usize = Result.ok p := by
          have hl : (4#usize).val < b4.val.length := by rw [b4.property]; decide
          exact ⟨(b4.val[4]'hl, b4.set 4#usize), by unfold Array.index_mut_usize; rw [array_index_of_lt b4 4#usize hl]; simp only [Aeneas.Std.bind_tc_ok]; rfl⟩
        obtain ⟨⟨_, bk⟩, hbk⟩ := hm4; rw [hbk] at hp9; simp only [Aeneas.Std.bind_ok] at hp9
        have hc1 : (Std.Usize.wrapping_add s9.count 1#usize).val = s9.count.val + 1 :=
          usize_add_val_of_lt s9.count 1#usize (by change s9.count.val + 1 ≤ Usize.max; omega)
        split_ifs at hp9
        · let c4 := bk (Std.U64.wrapping_add v4 (Std.U64.wrapping_mul (UScalar.cast .U64 x4) (UScalar.cast .U64 m)))
          change (do
            let i27 ← Array.index_usize c4 0#usize
            let i28 ← AspisV2Pin8.aspis_core.field.quintic.fold_m31 i27
            let a5 ← Array.update c4 0#usize i28
            let i29 ← Array.index_usize a5 1#usize
            let i30 ← AspisV2Pin8.aspis_core.field.quintic.fold_m31 i29
            let a6 ← Array.update a5 1#usize i30
            let i31 ← Array.index_usize a6 2#usize
            let i32 ← AspisV2Pin8.aspis_core.field.quintic.fold_m31 i31
            let a7 ← Array.update a6 2#usize i32
            let i33 ← Array.index_usize a7 3#usize
            let i34 ← AspisV2Pin8.aspis_core.field.quintic.fold_m31 i33
            let a8 ← Array.update a7 3#usize i34
            let i35 ← Array.index_usize a8 4#usize
            let i36 ← AspisV2Pin8.aspis_core.field.quintic.fold_m31 i35
            let a9 ← Array.update a8 4#usize i36
            Result.ok { sums := a9, count := Std.Usize.wrapping_add s9.count 1#usize }) = Result.ok s9' at hp9
          obtain ⟨w0, hw0, _⟩ := arr5_idx_ok c4 0#usize (by decide)
          obtain ⟨f0, hf0, _, _⟩ := fold_m31_foldpin_ok w0
          obtain ⟨c5, hc5⟩ := arr5_update_ok_stmt c4 0#usize (by decide) f0
          obtain ⟨w1, hw1, _⟩ := arr5_idx_ok c5 1#usize (by decide)
          obtain ⟨f1, hf1, _, _⟩ := fold_m31_foldpin_ok w1
          obtain ⟨c6, hc6⟩ := arr5_update_ok_stmt c5 1#usize (by decide) f1
          obtain ⟨w2, hw2, _⟩ := arr5_idx_ok c6 2#usize (by decide)
          obtain ⟨f2, hf2, _, _⟩ := fold_m31_foldpin_ok w2
          obtain ⟨c7, hc7⟩ := arr5_update_ok_stmt c6 2#usize (by decide) f2
          obtain ⟨w3, hw3, _⟩ := arr5_idx_ok c7 3#usize (by decide)
          obtain ⟨f3, hf3, _, _⟩ := fold_m31_foldpin_ok w3
          obtain ⟨c8, hc8⟩ := arr5_update_ok_stmt c7 3#usize (by decide) f3
          obtain ⟨w4, hw4, _⟩ := arr5_idx_ok c8 4#usize (by decide)
          obtain ⟨f4, hf4, _, _⟩ := fold_m31_foldpin_ok w4
          obtain ⟨c9, hc9⟩ := arr5_update_ok_stmt c8 4#usize (by decide) f4
          simp only [hw0, hf0, hc5, hw1, hf1, hc6, hw2, hf2, hc7, hw3, hf3, hc8, hw4, hf4, hc9,
            Aeneas.Std.bind_ok, Result.ok.injEq] at hp9
          subst hp9; dsimp only; omega
        · simp at hp9; subst hp9; dsimp only; omega
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val_of_lt i 1#usize (by change i.val + 1 ≤ Usize.max; omega)
      left
      refine ⟨(a9.set i s9', Std.Usize.wrapping_add i 1#usize),
        (a5.set i s5', Std.Usize.wrapping_add i 1#usize), ?_, ?_, ⟨rfl, by dsimp; omega, ?_⟩, by dsimp; omega⟩
      · simp only [hcond, ↓reduceIte, him9, hdm, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        change (do let sd1 ← AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push s9 h m
                   Result.ok (ControlFlow.cont (a9.set i sd1, Std.Usize.wrapping_add i 1#usize))) = _
        rw [hp9]; exact Aeneas.Std.bind_tc_ok _ _
      · simp only [hcond, ↓reduceIte, him5, hdm, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        change (do let sd1 ← AspisV2.aspis_core.field.quintic.ScalarDot.push s5 h m
                   Result.ok (ControlFlow.cont (a5.set i sd1, Std.Usize.wrapping_add i 1#usize))) = _
        rw [hp5]; exact Aeneas.Std.bind_tc_ok _ _
      · intro k hk
        dsimp only; rw [Array.set_val_eq, Array.set_val_eq]
        by_cases hki : k = i.val
        · subst hki
          refine ⟨s9', s5', List.getElem?_set_self hlen9, List.getElem?_set_self hlen5, ?_, hsr'⟩
          rw [if_pos (by omega)]; exact hcnt'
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
    {n : ℕ} {d9 d5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize}
    (z : Array Q 24#usize) (start : Usize)
    (hpk : CanonArrF pk) (hlow : CanonF low) (hhs : CanonF h_sum) (hd : DotsRel n d9 d5) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket pk low h_sum d9 z start =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket pk low h_sum d5 z start ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket pk low h_sum d9 z start = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket
  rw [eq_aspis_core_field_quintic_pack_base4, eq_aspis_core_field_quintic_Quintic_ZERO]
  apply bind_eq_post (Prepared_new_eq_canon low hlow); intro plow hplow
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_triv _; intro s
  apply bind_same_post _ (fun z0 hz0 => pack_base4_canon _ z0 (by rw [eq_aspis_core_field_quintic_pack_base4]; exact hz0)); intro z0 hz0
  apply bind_same_triv _; intro s1
  apply bind_same_post _ (fun z1 hz1 => pack_base4_canon _ z1 (by rw [eq_aspis_core_field_quintic_pack_base4]; exact hz1)); intro z1 hz1
  apply bind_same_triv _; intro q
  apply bind_same_triv _; intro q1
  apply bind_same_post _ (fun z2 hz2 => pack_base4_canon _ z2 (by rw [eq_aspis_core_field_quintic_pack_base4]; exact hz2)); intro z2 hz2
  have hfin : ∀ (idx : Usize), idx.val < 10 →
      ∃ r, (Array.index_usize d9 idx >>= AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish) = Result.ok r ∧
           (Array.index_usize d5 idx >>= AspisV2.aspis_core.field.quintic.ScalarDot.finish) = Result.ok r := by
    intro idx hidx
    obtain ⟨s9, s5, hs9, hs5, _, hsr⟩ := hd idx.val hidx
    obtain ⟨r, hr9, hr5, _⟩ := ScalarDot_finish_eq hsr
    have hi9 : Array.index_usize d9 idx = Result.ok s9 := array_index_of_getElem? d9 idx hs9
    have hi5 : Array.index_usize d5 idx = Result.ok s5 := array_index_of_getElem? d5 idx hs5
    exact ⟨r, by simp only [hi9, hr9, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok], by simp only [hi5, hr5, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]⟩
  have hidx_fin : ∀ (idx : Usize), idx.val < 10 →
      ∃ s9 s5 r, Array.index_usize d9 idx = Result.ok s9 ∧ Array.index_usize d5 idx = Result.ok s5 ∧
        AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish s9 = Result.ok r ∧
        AspisV2.aspis_core.field.quintic.ScalarDot.finish s5 = Result.ok r := by
    intro idx hidx
    obtain ⟨s9, s5, hs9, hs5, _, hsr⟩ := hd idx.val hidx
    obtain ⟨r, hr9, hr5, _⟩ := ScalarDot_finish_eq hsr
    exact ⟨s9, s5, r, array_index_of_getElem? d9 idx hs9, array_index_of_getElem? d5 idx hs5, hr9, hr5⟩
  obtain ⟨_, _, r0, i90, i50, f90, f50⟩ := hidx_fin 0#usize (by decide)
  obtain ⟨_, _, r1, i91, i51, f91, f51⟩ := hidx_fin 1#usize (by decide)
  obtain ⟨_, _, r2, i92, i52, f92, f52⟩ := hidx_fin 2#usize (by decide)
  obtain ⟨_, _, r3, i93, i53, f93, f53⟩ := hidx_fin 3#usize (by decide)
  obtain ⟨_, _, r4, i94, i54, f94, f54⟩ := hidx_fin 4#usize (by decide)
  obtain ⟨_, _, r5, i95, i55, f95, f55⟩ := hidx_fin 5#usize (by decide)
  obtain ⟨_, _, r6, i96, i56, f96, f56⟩ := hidx_fin 6#usize (by decide)
  obtain ⟨_, _, r7, i97, i57, f97, f57⟩ := hidx_fin 7#usize (by decide)
  obtain ⟨_, _, r8, i98, i58, f98, f58⟩ := hidx_fin 8#usize (by decide)
  obtain ⟨_, _, r9, i99, i59, f99, f59⟩ := hidx_fin 9#usize (by decide)
  simp only [i90, i50, f90, f50, i91, i51, f91, f51, i92, i52, f92, f52, i93, i53, f93, f53,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_post _ (fun e0 he0 => pack_base4_canon _ e0 (by rw [eq_aspis_core_field_quintic_pack_base4]; exact he0)); intro e0 he0
  simp only [i94, i54, f94, f54, i95, i55, f95, f55, i96, i56, f96, f56, i97, i57, f97, f57,
    Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_post _ (fun e1 he1 => pack_base4_canon _ e1 (by rw [eq_aspis_core_field_quintic_pack_base4]; exact he1)); intro e1 he1
  simp only [i98, i58, f98, f58, i99, i59, f99, f59, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_same_post _ (fun e2 he2 => pack_base4_canon _ e2 (by rw [eq_aspis_core_field_quintic_pack_base4]; exact he2)); intro e2 he2
  apply bind_same_post (Array.index_usize pk 21#usize) (array_index_allP hpk 21#usize); intro q12 hq12
  apply bind_eq_post (Quintic_mul_eq_canon h_sum z0 hhs hz0); intro q13 hq13
  apply bind_eq_post (Quintic_sub_eq_canon q13 e0 hq13 he0); intro q14 hq14
  apply bind_eq_post (Prepared_mul_eq_canon plow q14 hplow hq14); intro q15 hq15
  apply bind_eq_post (Quintic_add_eq_canon q12 q15 hq12 hq15); intro q16 hq16
  apply bind_same_post (Array.update pk 21#usize q16) (array_update_allP hpk 21#usize hq16); intro pk1 hpk1
  apply bind_same_post (Array.index_usize pk1 22#usize) (array_index_allP hpk1 22#usize); intro q17 hq17
  apply bind_eq_post (Quintic_mul_eq_canon h_sum z1 hhs hz1); intro q18 hq18
  apply bind_eq_post (Quintic_sub_eq_canon q18 e1 hq18 he1); intro q19 hq19
  apply bind_eq_post (Prepared_mul_eq_canon plow q19 hplow hq19); intro q20 hq20
  apply bind_eq_post (Quintic_add_eq_canon q17 q20 hq17 hq20); intro q21 hq21
  apply bind_same_post (Array.update pk1 22#usize q21) (array_update_allP hpk1 22#usize hq21); intro pk2 hpk2
  apply bind_same_post (Array.index_usize pk2 23#usize) (array_index_allP hpk2 23#usize); intro q22 hq22
  apply bind_eq_post (Quintic_mul_eq_canon h_sum z2 hhs hz2); intro q23 hq23
  apply bind_eq_post (Quintic_sub_eq_canon q23 e2 hq23 he2); intro q24 hq24
  apply bind_eq_post (Prepared_mul_eq_canon plow q24 hplow hq24); intro q25 hq25
  apply bind_eq_post (Quintic_add_eq_canon q22 q25 hq22 hq25); intro q26 hq26
  exact ⟨rfl, array_update_allP hpk2 23#usize hq26⟩

private theorem scalar_dot_from_fn_init
    (inst : core.ops.function.FnMut Unit Usize AspisV2.aspis_core.field.quintic.ScalarDot)
    (hcall : ∀ i : Usize, inst.call_mut () i =
      (do let sd ← AspisV2.aspis_core.field.quintic.ScalarDot.new; Result.ok (sd, ()))) :
    ∃ arr, core.array.from_fn 10#usize inst () = Result.ok arr ∧ DotsRel 0 arr arr := by
  obtain ⟨d0, _, hd0o, hr0⟩ := ScalarDot_new_rel
  have hd0c : d0.count.val = 0 := by
    unfold AspisV2.aspis_core.field.quintic.ScalarDot.new at hd0o
    rw [Result.ok.injEq] at hd0o; subst hd0o; rfl
  have hspec := core.array.from_fn.spec_stateless 10#usize inst ()
    (post := fun _ p => p.2 = () ∧ p.1 = d0)
    (by
      intro i _
      rw [hcall i, hd0o, Aeneas.Std.bind_ok]
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, rfl⟩)
    (fun _ _ hp => hp.1)
  cases h : core.array.from_fn 10#usize inst () with
  | vis e k => rw [h, Aeneas.Std.WP.spec_vis] at hspec; exact False.elim hspec
  | div => rw [h, Aeneas.Std.WP.spec_div] at hspec; exact False.elim hspec
  | ret arr =>
    rw [h, Aeneas.Std.WP.spec_ok] at hspec
    refine ⟨arr, rfl, fun k hk => ?_⟩
    have hlt : k < arr.val.length := by rw [arr.property]; exact hk
    have hget := hspec k hlt
    dsimp only at hget
    refine ⟨arr.val[k], arr.val[k], List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt, ?_, ?_⟩
    · rw [hget.2]; omega
    · rw [hget.2]; exact hr0

theorem add_public_digest_lanes_24_eq_canon (packed : Array Q 24#usize)
    (stmt : Stmt24) (z : Array Q 24#usize) (sel : Sel24)
    (hpk : CanonArrF packed) (hstmt : CanonStmtDigests stmt) (hsel : CanonSel24 sel) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 packed stmt z sel =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 packed stmt z sel ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24 packed stmt z sel = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  have hloop_rel : ∀ (bs cs : Q)
      (bd9 bd5 cd9 cd5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize) (lv : Usize),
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
    intro bs cs bd9 bd5 cd9 cd5 lv hbs hcs hlv hbd hcd
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop
    have hres := loop_wf_rel_ok
      (meas := fun s : Q × Q × Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize ×
          Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize × Usize => 20 - s.2.2.2.2.val)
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
          · obtain ⟨b2, hb2o, cb2⟩ := Quintic_add_canon b9 h hb9 ch
            have hb2n : AspisV2Pin8.aspis_core.field.quintic.Quintic.add b9 h = Result.ok b2 := by
              rw [eq_aspis_core_field_quintic_Quintic_add]; exact hb2o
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
          · obtain ⟨c2, hc2o, cc2⟩ := Quintic_add_canon c9 h hc9 ch
            have hc2n : AspisV2Pin8.aspis_core.field.quintic.Quintic.add c9 h = Result.ok c2 := by
              rw [eq_aspis_core_field_quintic_Quintic_add]; exact hc2o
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
  rw [eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot,
    eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_1_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot,
    eq_aspis_statement_pool_v1_f5w24_terminal_add_public_digest_lanes_24_closure_2_Insts_CoreOpsFunctionFnMutTupleUsizeScalarDot,
    eq_aspis_statement_pool_v1_f5w24_types_PaymentPublic24_anchor_root,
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
  obtain ⟨ad0, had0, hrel0⟩ := scalar_dot_from_fn_init
    AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
    (fun _ => rfl)
  simp only [had0, Aeneas.Std.bind_ok]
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
  have hstep_pay : ∀ (asum1 : Q) (ad9_3 ad5_3 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize),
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
      obtain ⟨as3, has3o, cas3⟩ := Quintic_add_canon asum1 h casum1 ch
      have has3n : AspisV2Pin8.aspis_core.field.quintic.Quintic.add asum1 h = Result.ok as3 := by
        rw [eq_aspis_core_field_quintic_Quintic_add]; exact has3o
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
  have hfin_all : ∀ (asum2 : Q) (ad9_5 ad5_5 : Array AspisV2.aspis_core.field.quintic.ScalarDot 10#usize),
      CanonF asum2 → DotsRel 6 ad9_5 ad5_5 →
      (do
        let q6 ← Array.index_usize sel.low 11#usize
        let packed1 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed q6 asum2 ad9_5 z 0#usize
        let b_dots ← core.array.from_fn 10#usize AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let c_dots ← core.array.from_fn 10#usize AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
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
        let b_dots ← core.array.from_fn 10#usize AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let c_dots ← core.array.from_fn 10#usize AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot ()
        let (b_sum, c_sum, b_dots1, c_dots1) ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24_loop sel.high stmt.transition.live_snapshot.next_pair_index stmt.transition.live_snapshot.frontier AspisV2.aspis_core.field.quintic.Quintic.ZERO AspisV2.aspis_core.field.quintic.Quintic.ZERO b_dots c_dots 0#usize
        let q7 ← Array.index_usize sel.low 0#usize
        let packed2 ← AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed1 q7 b_sum b_dots1 z 10#usize
        let q8 ← Array.index_usize sel.low 12#usize
        AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.finish_bucket packed2 q8 c_sum c_dots1 z 0#usize) = Result.ok r → CanonArrF r := by
    intro asum2 ad9_5 ad5_5 casum2 hrel5
    apply bind_same_post (Array.index_usize sel.low 11#usize) (array_index_allP hsel.2 11#usize); intro q6 hq6
    apply bind_eq_post (finish_bucket_rel packed q6 asum2 z 0#usize hpk hq6 casum2 hrel5); intro pk1 hpk1
    obtain ⟨bd0, hbd0, hbrel0⟩ := scalar_dot_from_fn_init
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
      (fun _ => rfl)
    obtain ⟨cd0, hcd0, hcrel0⟩ := scalar_dot_from_fn_init
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.add_public_digest_lanes_24.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeScalarDot
      (fun _ => rfl)
    simp only [hbd0, hcd0, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
    obtain ⟨bs', cs', bd9', bd5', cd9', cd5', hlp9, hlp5, cbs', ccs', hbd', hcd'⟩ :=
      hloop_rel _ _ bd0 bd0 cd0 cd0 0#usize Quintic_ZERO_canon Quintic_ZERO_canon (by decide) hbrel0 hcrel0
    simp only [hlp9, hlp5, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]
    apply bind_same_post (Array.index_usize sel.low 0#usize) (array_index_allP hsel.2 0#usize); intro q7 hq7
    apply bind_eq_post (finish_bucket_rel pk1 q7 bs' z 10#usize hpk1 hq7 cbs' hbd'); intro pk2 hpk2
    apply bind_same_post (Array.index_usize sel.low 12#usize) (array_index_allP hsel.2 12#usize); intro q8 hq8
    exact finish_bucket_rel pk2 q8 cs' z 0#usize hpk2 hq8 ccs' hcd'
  cases hp : stmt.payment with
  | PrivateTransfer p =>
    rw [hp] at hpay
    dsimp only
    have hlen28 : (28#usize).val < sel.high.val.length := by rw [sel.high.property]; decide
    let q6 := sel.high.val[28]'hlen28
    have hq6_eq : Array.index_usize sel.high 28#usize = Result.ok q6 :=
      array_index_of_lt sel.high 28#usize hlen28
    have cq6 : CanonF q6 := array_index_allP hsel.1 28#usize q6 hq6_eq
    obtain ⟨as2, has2o, cas2⟩ := Quintic_add_canon a_sum q6 ha_sum cq6
    have has2n : AspisV2Pin8.aspis_core.field.quintic.Quintic.add a_sum q6 = Result.ok as2 := by
      rw [eq_aspis_core_field_quintic_Quintic_add]; exact has2o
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
  have hloop : ∀ (pl : Prep) (pows : Array Q 10#usize) (i : Usize),
      CanonPrep pl → CanonArrF pows → 1 ≤ i.val → i.val ≤ 10 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop pl pows i =
        AspisV2.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop pl pows i ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_copy.pattern_values_windowed_24_loop pl pows i = Result.ok r →
        CanonArrF r := by
    intro pl pows i hpl hpows hi1 hi10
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
        apply bind_eq_post (Prepared_mul_eq_canon pl q hpl hq); intro q1 hq1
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
  apply bind_eq_post (Prepared_new_eq_canon lambda hlam); intro pl hpl
  apply bind_same_post (Array.update (Array.repeat 10#usize _) 0#usize lambda)
    (array_update_allP (array_repeat_allP 10#usize Quintic_ZERO_canon) 0#usize hlam)
  intro a ha
  apply bind_eq_post (hloop pl a 1#usize hpl ha (by decide) (by decide)); intro pows hpows
  apply bind_same_post (Array.index_usize z 0#usize) (array_index_allP hz 0#usize); intro q hq
  apply bind_eq_post (Prepared_mul_eq_canon pl q hpl hq); intro lz0 hlz0
  apply bind_same_post (Array.index_usize z 1#usize) (array_index_allP hz 1#usize); intro q1 hq1
  apply bind_eq_post (Prepared_mul_eq_canon pl q1 hpl hq1); intro lz1 hlz1
  apply bind_same_post (Array.index_usize z 2#usize) (array_index_allP hz 2#usize); intro q2 hq2
  apply bind_eq_post (Prepared_mul_eq_canon pl q2 hpl hq2); intro lz2 hlz2
  apply bind_same_post (Array.index_usize z 6#usize) (array_index_allP hz 6#usize); intro q3 hq3
  apply bind_eq_post (Prepared_mul_eq_canon pl q3 hpl hq3); intro lz6 hlz6
  apply bind_same_post (Array.index_usize z 10#usize) (array_index_allP hz 10#usize); intro q4 hq4
  apply bind_eq_post (Prepared_mul_eq_canon pl q4 hpl hq4); intro lz10 hlz10
  apply bind_same_post (Array.index_usize z 22#usize) (array_index_allP hz 22#usize); intro q5 hq5
  apply bind_eq_post (Prepared_mul_eq_canon pl q5 hpl hq5); intro lz22 hlz22
  obtain ⟨d0, hd0n, hd0o, hr0⟩ := DenseDot_new_rel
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
  apply bind_eq_post (Prepared_mul_eq_canon pl q22 hpl hq22); intro w1 hw1
  apply bind_eq_post (Quintic_add_eq_canon q1 w2_4 hq1 hw2_4); intro q23 hq23
  apply bind_eq_post (Prepared_mul_eq_canon pl q23 hpl hq23); intro q24 hq24
  apply bind_eq_post (Quintic_add_eq_canon q q24 hq hq24); intro q25 hq25
  apply bind_eq_post (Prepared_mul_eq_canon pl q25 hpl hq25); intro w0_6 hw0_6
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

private theorem pack_base4_ok_canon (s : Slice Q) (hlen : 4 ≤ s.val.length) :
    ∃ r, AspisV2Pin8.aspis_core.field.quintic.pack_base4 s = Result.ok r ∧ CanonF r := by
  have idx4 (k : Usize) (hk : k.val < 4) : ∃ q, Slice.index_usize s k = Result.ok q := by
    have hl : k.val < s.val.length := by omega
    exact ⟨s.val[k.val]'hl, by unfold Slice.index_usize; simp [List.getElem?_eq_getElem hl]⟩
  unfold AspisV2Pin8.aspis_core.field.quintic.pack_base4
  obtain ⟨q0, hq0⟩ := idx4 0#usize (by decide)
  obtain ⟨q1, hq1⟩ := idx4 1#usize (by decide)
  obtain ⟨q2, hq2⟩ := idx4 2#usize (by decide)
  obtain ⟨q3, hq3⟩ := idx4 3#usize (by decide)
  obtain ⟨_, h00, _⟩ := arr5_idx_ok q0 0#usize (by decide)
  obtain ⟨_, h01, _⟩ := arr5_idx_ok q0 1#usize (by decide)
  obtain ⟨_, h02, _⟩ := arr5_idx_ok q0 2#usize (by decide)
  obtain ⟨_, h03, _⟩ := arr5_idx_ok q0 3#usize (by decide)
  obtain ⟨_, h04, _⟩ := arr5_idx_ok q0 4#usize (by decide)
  obtain ⟨_, h10, _⟩ := arr5_idx_ok q1 0#usize (by decide)
  obtain ⟨_, h11, _⟩ := arr5_idx_ok q1 1#usize (by decide)
  obtain ⟨_, h12, _⟩ := arr5_idx_ok q1 2#usize (by decide)
  obtain ⟨_, h13, _⟩ := arr5_idx_ok q1 3#usize (by decide)
  obtain ⟨_, h14, _⟩ := arr5_idx_ok q1 4#usize (by decide)
  obtain ⟨_, h20, _⟩ := arr5_idx_ok q2 0#usize (by decide)
  obtain ⟨_, h21, _⟩ := arr5_idx_ok q2 1#usize (by decide)
  obtain ⟨_, h22, _⟩ := arr5_idx_ok q2 2#usize (by decide)
  obtain ⟨_, h23, _⟩ := arr5_idx_ok q2 3#usize (by decide)
  obtain ⟨_, h24, _⟩ := arr5_idx_ok q2 4#usize (by decide)
  obtain ⟨_, h30, _⟩ := arr5_idx_ok q3 0#usize (by decide)
  obtain ⟨_, h31, _⟩ := arr5_idx_ok q3 1#usize (by decide)
  obtain ⟨_, h32, _⟩ := arr5_idx_ok q3 2#usize (by decide)
  obtain ⟨_, h33, _⟩ := arr5_idx_ok q3 3#usize (by decide)
  obtain ⟨_, h34, _⟩ := arr5_idx_ok q3 4#usize (by decide)
  simp only [hq0, hq1, hq2, hq3, h00, h01, h02, h03, h04, h10, h11, h12, h13, h14,
    h20, h21, h22, h23, h24, h30, h31, h32, h33, h34, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨r0, hr0, _, cr0⟩ := red1_pin9_ok _
  rw [hr0]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r1, hr1, _, cr1⟩ := red1_pin9_ok _
  rw [hr1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r2, hr2, _, cr2⟩ := red1_pin9_ok _
  rw [hr2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r3, hr3, _, cr3⟩ := red1_pin9_ok _
  rw [hr3]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨r4, hr4, _, cr4⟩ := red1_pin9_ok _
  rw [hr4]; simp only [Aeneas.Std.bind_ok]
  exact ⟨Array.make 5#usize [r0, r1, r2, r3, r4], rfl, canonF_make5 r0 r1 r2 r3 r4 cr0 cr1 cr2 cr3 cr4⟩

private theorem pack6_call_ok (c : Array Q 24#usize) (g : Usize) (hg : g.val < 6) :
    ∃ q, (do
      let i ← lift (Std.Usize.wrapping_mul 4#usize g)
      let i1 ← lift (Std.Usize.wrapping_mul 4#usize g)
      let i2 ← lift (Std.Usize.wrapping_add i1 4#usize)
      let s ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Q)) c { start := i, «end» := i2 }
      let q ← AspisV2.aspis_core.field.quintic.pack_base4 s
      Result.ok (q, c)) = Result.ok (q, c) ∧ CanonF q := by
  have hmax := usize_max_ge_32
  have h4g : (Std.Usize.wrapping_mul 4#usize g).val = 4 * g.val :=
    usize_mul_val_of_lt 4#usize g (by change 4 * g.val ≤ Usize.max; omega)
  have h4g4 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize).val = 4 * g.val + 4 := by
    rw [usize_add_val_of_lt _ 4#usize (by rw [h4g]; change 4 * g.val + 4 ≤ Usize.max; omega), h4g]; rfl
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.subslice]
  have hcond : Std.Usize.wrapping_mul 4#usize g ≤ Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize ∧
      (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize).val ≤ (Array.to_slice c).length := by
    refine ⟨?_, ?_⟩
    · show (Std.Usize.wrapping_mul 4#usize g).val ≤ _; omega
    · rw [show (Array.to_slice c).length = c.val.length by simp [Slice.length, to_slice_val], c.property]
      change (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize).val ≤ 24; omega
  rw [if_pos hcond]; simp only [Aeneas.Std.bind_ok]
  have hslen : 4 ≤ (Slice.from (List.slice (Std.Usize.wrapping_mul 4#usize g).val
      (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize g) 4#usize).val (Array.to_slice c).val)
      (by simp [List.slice, to_slice_val, c.property]; omega)).val.length := by
    rw [slice_from_val, to_slice_val]
    simp only [List.slice, List.length_take, List.length_drop, c.property, h4g, h4g4]
    change 4 ≤ min (4 * g.val + 4 - 4 * g.val) (24 - 4 * g.val); omega
  obtain ⟨r, hr, cr⟩ := pack_base4_ok_canon _ hslen
  rw [eq_aspis_core_field_quintic_pack_base4] at hr
  exact ⟨r, by simp only [hr, Aeneas.Std.bind_ok], cr⟩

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

private theorem external_linear_packed_24_f_canon (st : Array Q 24#usize) :
    ∀ p, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f st = Result.ok p →
      CanonArrF p.1 := by
  intro p hp
  rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f] at hp
  unfold AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f at hp
  refine bind_triv_only _ (Q := fun p => CanonArrF p.1) (fun st1 => ?_) p hp
  refine bind_post_only _ (array_from_fn_allP 6#usize
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
    st1 CanonF (fun i hi => pack6_call_ok st1 i hi)) fun arr harr res hres => ?_
  rw [Result.ok.injEq] at hres; subst hres; exact harr

private theorem eval_double_24_f_eq_canon (z : Array Q 24#usize) (dw : Array Q 3#usize)
    (hz : CanonArrF z) (hdw : CanonArrF dw) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f z dw =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f z dw ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f z dw = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f
  rw [eq_aspis_statement_poseidon24_INTERNAL_24,
    eq_aspis_statement_pool_v1_f5w24_poseidon_eval_double_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic]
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
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z3 hz3); intro z4 _
  exact ⟨rfl, array_from_fn_allP 6#usize
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_double_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
    z4 CanonF (fun idx hidx => pack6_call_ok z4 idx hidx)⟩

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
        eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31]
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
          (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31]; exact hq1))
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
        eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31]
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
          (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_add_dot3_m31]; exact hq1))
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
  rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f,
    eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f]
  apply bind_eq_post (hloop0 z 0#usize hz (by decide)); intro st _
  apply bind_same_post _ (fun st1 hst1 => external_linear_lazy_24_f_canon st st1
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]; exact hst1))
  intro st1 hst1
  apply bind_eq_post (hloop1 st1 0#usize hst1 (by decide)); intro st2 _
  apply bind_same_post _ (fun p hp => external_linear_packed_24_f_canon st2 p
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f]; exact hp))
  rintro ⟨a, _⟩ ha
  finish_ok'; exact ha

private theorem eval_leading_24_f_eq_canon (z xor12_z : Array Q 24#usize) :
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
      rw [eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24, eq_aspis_core_field_quintic_Quintic_add_m31]
      by_cases hlt : lc.val < 24
      · have hcond : lc < 24#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hl1 : (Std.Usize.wrapping_add lc 1#usize).val = lc.val + 1 :=
          usize_add_val_of_lt lc 1#usize (by change lc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize st' lc) (array_index_allP hst' lc); intro q hq
        apply bind_same_post (Array.index_usize _ 0#usize) (array_index_allP ext_initial_24_canon 0#usize); intro row hrow
        apply bind_same_post (Array.index_usize row lc) (array_index_allP hrow lc); intro c hc
        apply bind_same_post _ (fun q1 hq1 => Quintic_add_m31_canon q c hq hc q1
          (by rw [eq_aspis_core_field_quintic_Quintic_add_m31]; exact hq1))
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
      rw [eq_aspis_statement_poseidon24_EXTERNAL_INITIAL_24, eq_aspis_core_field_quintic_Quintic_add_m31]
      by_cases hlt : lc.val < 24
      · have hcond : lc < 24#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hl1 : (Std.Usize.wrapping_add lc 1#usize).val = lc.val + 1 :=
          usize_add_val_of_lt lc 1#usize (by change lc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize st' lc) (array_index_allP hst' lc); intro q hq
        apply bind_same_post (Array.index_usize _ 1#usize) (array_index_allP ext_initial_24_canon 1#usize); intro row hrow
        apply bind_same_post (Array.index_usize row lc) (array_index_allP hrow lc); intro c hc
        apply bind_same_post _ (fun q1 hq1 => Quintic_add_m31_canon q c hq hc q1
          (by rw [eq_aspis_core_field_quintic_Quintic_add_m31]; exact hq1))
        intro q1 hq1
        apply bind_eq_post (Quintic_pow5_eq_canon q1 hq1); intro q2 hq2
        apply bind_same_post (Array.update st' lc q2) (array_update_allP hst' lc hq2); intro a1 ha1
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨ha1, by omega⟩, by omega⟩
      · have hnot : ¬ (lc < 24#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hst'
    · exact ⟨hst, hl⟩
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_leading_24_f
  rw [eq_aspis_statement_pool_v1_f5w24_poseidon_eval_leading_24_f_loop0,
    eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f,
    eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f]
  apply bind_same_triv _; intro st
  apply bind_same_post _ (fun st1 hst1 => external_linear_lazy_24_f_canon st st1
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]; exact hst1))
  intro st1 hst1
  apply bind_eq_post (hloop1 st1 0#usize hst1 (by decide)); intro st2 _
  apply bind_same_post _ (fun st3 hst3 => external_linear_lazy_24_f_canon st2 st3
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_lazy_24_f]; exact hst3))
  intro st3 hst3
  apply bind_eq_post (hloop2 st3 0#usize hst3 (by decide)); intro st4 _
  apply bind_same_post _ (fun p hp => external_linear_packed_24_f_canon st4 p
    (by rw [eq_aspis_statement_pool_v1_f5w24_poseidon_external_linear_packed_24_f]; exact hp))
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
    eq_aspis_statement_pool_v1_f5w24_poseidon_eval_quad_24_f_closure_Insts_CoreOpsFunctionFnMutTupleUsizeQuintic,
    eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_core_field_quintic_pack_base4]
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
  apply bind_eq_post (Quintic_sub_eq_canon q3 q4 hq3 hq4); intro ru1 _
  apply bind_eq_post (Quintic_add_eq_canon q3 c1 hq3 hc1); intro q5 hq5
  apply bind_eq_post (Quintic_pow5_eq_canon q5 hq5); intro q6 hq6
  apply bind_same_post (Array.update z2 0#usize q6) (array_update_allP hz2 0#usize hq6); intro z3 hz3
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z3 hz3); intro z4 hz4
  apply bind_same_post (Array.index_usize aux 1#usize) (array_index_allP haux 1#usize); intro q7 hq7
  apply bind_same_post (Array.index_usize z4 0#usize) (array_index_allP hz4 0#usize); intro q8 hq8
  apply bind_eq_post (Quintic_sub_eq_canon q7 q8 hq7 hq8); intro ru2 _
  apply bind_eq_post (Quintic_add_eq_canon q7 c2 hq7 hc2); intro q9 hq9
  apply bind_eq_post (Quintic_pow5_eq_canon q9 hq9); intro q10 hq10
  apply bind_same_post (Array.update z4 0#usize q10) (array_update_allP hz4 0#usize hq10); intro z5 hz5
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z5 hz5); intro z6 hz6
  apply bind_same_post (Array.index_usize aux 2#usize) (array_index_allP haux 2#usize); intro q11 hq11
  apply bind_same_post (Array.index_usize z6 0#usize) (array_index_allP hz6 0#usize); intro q12 hq12
  apply bind_eq_post (Quintic_sub_eq_canon q11 q12 hq11 hq12); intro ru3 _
  apply bind_eq_post (Quintic_add_eq_canon q11 c3 hq11 hc3); intro q13 hq13
  apply bind_eq_post (Quintic_pow5_eq_canon q13 hq13); intro q14 hq14
  apply bind_same_post (Array.update z6 0#usize q14) (array_update_allP hz6 0#usize hq14); intro z7 hz7
  apply bind_eq_post (internal_linear_lazy_24_f_eq_canon z7 hz7); intro z8 _
  apply bind_same_post _ (array_from_fn_allP 6#usize
    AspisV2.aspis_statement.pool_v1.f5w24_poseidon.eval_quad_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic
    z8 CanonF (fun idx hidx => pack6_call_ok z8 idx hidx))
  intro ps hps
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine ⟨trivial, ?_⟩
  refine bind_post_only _ (fun pa hpa => pack_base4_canon _ pa (by rw [eq_aspis_core_field_quintic_pack_base4]; exact hpa)) fun pa hpa => ?_
  intro res hres; rw [Result.ok.injEq] at hres; subst hres; exact ⟨hps, hpa⟩

theorem evaluate_poseidon24_quad_f_eq_canon (openings : QuadOpen) (selectors : PosSel)
    (ho : CanonQuadOpen openings) (hs : CanonPosSel selectors) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f openings selectors =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f openings selectors ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f openings selectors = Result.ok r →
      CanonArrF r := by
  have hmax := usize_max_ge_32
  have hloop : ∀ (leading full quad dbl : Array Q 6#usize) (weights : Array Q 4#usize) (blk : Prep)
      (out : Array Q 7#usize) (g : Usize),
      CanonArrF leading → CanonArrF full → CanonArrF quad → CanonArrF dbl →
      CanonArrF weights → CanonPrep blk → CanonArrF out → g.val ≤ 6 →
      AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
        openings.succ_z leading full quad dbl weights blk out g =
      AspisV2.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
        openings.succ_z leading full quad dbl weights blk out g ∧
      ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_poseidon.evaluate_poseidon24_quad_f_loop
        openings.succ_z leading full quad dbl weights blk out g = Result.ok r → CanonArrF r := by
    intro leading full quad dbl weights blk out g hl hf hqd hdb hw hblk hout hg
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
      rw [eq_aspis_core_field_quintic_pack_base4]
      by_cases hlt : gc.val < 6
      · have hcond : gc < 6#usize := hlt
        simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have hg1 : (Std.Usize.wrapping_add gc 1#usize).val = gc.val + 1 :=
          usize_add_val_of_lt gc 1#usize (by change gc.val + 1 ≤ Usize.max; omega)
        apply bind_same_triv _; intro s1
        apply bind_same_post _ (fun t ht => pack_base4_canon s1 t (by rw [eq_aspis_core_field_quintic_pack_base4]; exact ht))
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
        apply bind_eq_post (Prepared_mul_eq_canon blk q8 hblk hq8); intro q9 hq9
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
  apply bind_eq_post (eval_leading_24_f_eq_canon openings.z openings.xor12_z); intro leading hleading
  apply bind_eq_post (eval_full_24_f_eq_canon openings.z _ ho.1); intro full hfull
  have hqw : CanonArrF (Array.make 4#usize [q4, q5, q7, q9]) :=
    array_make_allP 4#usize [q4, q5, q7, q9] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (eval_quad_24_f_eq_canon openings.z openings.aux _ ho.1 ho.2.2.2 hqw)
  rintro ⟨quad, qaux⟩ ⟨hquad, hqaux⟩
  have hdw : CanonArrF (Array.make 3#usize [q10, q11, q13]) :=
    array_make_allP 3#usize [q10, q11, q13] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (eval_double_24_f_eq_canon openings.z _ ho.1 hdw); intro dbl hdbl
  apply bind_eq_post (Prepared_new_eq_canon selectors.block hs.1); intro blk hblk
  have hwts : CanonArrF (Array.make 4#usize [llow, flow, qlow, dlow]) :=
    array_make_allP 4#usize [llow, flow, qlow, dlow] (hl := rfl) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  apply bind_eq_post (hloop leading full quad dbl _ blk (Array.repeat 7#usize _) 0#usize
    hleading hfull hquad hdbl hwts hblk (array_repeat_allP 7#usize Quintic_ZERO_canon) (by decide))
  intro out1 hout1
  apply bind_eq_post (Quintic_mul_eq_canon qlow qaux hqlow hqaux); intro q14 hq14
  apply bind_eq_post (Prepared_mul_eq_canon blk q14 hblk hq14); intro q15 hq15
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

theorem terminal_f5w24_loop1_eq_canon (semantic : Array Q 24#usize) (p_theta : Prep)
    (comp : Q) (i : Usize) (hsem : CanonArrF semantic) (hp : CanonPrep p_theta) (hc : CanonF comp) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 semantic p_theta comp i =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 semantic p_theta comp i ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop1 semantic p_theta comp i = Result.ok r →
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
      apply bind_eq_post (Prepared_mul_add_eq_canon p_theta cp q hp hcp hq); intro cp1 hcp1
      finish_ok; exact ⟨hcp1, by omega⟩
    · have hnot : ¬ (ic > 0#usize) := hgt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hcp
  · exact hc

theorem terminal_f5w24_loop2_eq_canon (poseidon : Array Q 7#usize) (p_theta : Prep)
    (comp : Q) (i : Usize) (hpos : CanonArrF poseidon) (hp : CanonPrep p_theta) (hc : CanonF comp) :
    AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 poseidon p_theta comp i =
      AspisV2.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 poseidon p_theta comp i ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24_loop2 poseidon p_theta comp i = Result.ok r →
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
      apply bind_eq_post (Prepared_mul_add_eq_canon p_theta cp q hp hcp hq); intro cp1 hcp1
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
