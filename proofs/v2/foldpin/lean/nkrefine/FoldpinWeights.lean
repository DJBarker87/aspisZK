import nkrefine.VerifierLeafNK
import nkrefine.FoldpinArithExtra

/-!
# FOLDPIN Generic Combinators, Core Canonicality Preservation, and Weights Callers

1. Generic `AllP` predicates and `bind` / `loop` transport lemmas (`bind_eq_post`,
   `bind_same_post`, `bind_same_triv`, `loop_wf_eq_post`, `loop_wf_rel_ok`).
2. `CanonF` / `CanonG` preservation for `Quintic`, `Prepared`, `Decic`,
   `DenseDotGF`, `double_x_f`, `sum_products4`, and `m31_dot`.
3. Canonical-input equality and canonical-output preservation for all affected
   `f5w24_weights` helpers (`powers_f`, `powers_g`, `accum_inactive_and_mask_f_loop`,
   `successor_point_f`, `PointWeightsF5W24.new`, `PointWeightsF5W24.at_table_g_loop0/1/2`).
-/

namespace V2.NKRefine.FoldpinWeights

open Aeneas Aeneas.Std
open V2.NKRefine.VerifierLeaf
open V2.NKRefine.Pin9VerifierArith

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

abbrev Q := AspisV2.aspis_core.field.quintic.Quintic
abbrev D := AspisV2.aspis_core.field.decic.Decic
abbrev Prep := AspisV2.aspis_core.field.quintic.Prepared
abbrev QCP := AspisV2.aspis_core.field.quintic.QuinticCirclePoint
abbrev DDGF := AspisV2.aspis_core.field.decic.DenseDotGF

/-! ## Section 1: Generic predicates and `bind` / `loop` combinators -/

theorem bind_lift {α β : Type} (x : α) (f : α → Result β) : (lift x >>= f) = f x := by
  simp only [Bind.bind, Aeneas.Std.lift, Aeneas.Std.bind_ok]

theorem result_vis_ne_ok {α : Type} {e : RustEffect.Input} {k : RustEffect.Output e → Result α} {x : α}
    (h : Result.vis e k = Result.ok x) : False := by
  have := congrArg Result.match h; simp at this

theorem result_div_ne_ok {α : Type} {x : α} (h : (Result.div : Result α) = Result.ok x) : False := by
  have := congrArg Result.match h; simp at this

def AllP {α : Type} (P : α → Prop) (xs : List α) : Prop :=
  ∀ x ∈ xs, P x

def CanonQCP (p : QCP) : Prop :=
  CanonF p.x ∧ CanonF p.y

def CanonArrF {n : Usize} (a : Array Q n) : Prop :=
  AllP CanonF a.val

def CanonArrG {n : Usize} (a : Array D n) : Prop :=
  AllP CanonG a.val

def CanonMatF {m n : Usize} (a : Array (Array Q m) n) : Prop :=
  AllP (fun row => AllP CanonF row.val) a.val

theorem allP_iff_getElem? {α : Type} {P : α → Prop} {xs : List α} :
    AllP P xs ↔ ∀ (i : ℕ) (x : α), xs[i]? = some x → P x := by
  constructor
  · intro h i x hx
    exact h x (List.mem_of_getElem? hx)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact h i _ (List.getElem?_eq_getElem hi)

theorem allP_of_prefix {α : Type} {P : α → Prop} {xs : List α}
    (h : ∀ i < xs.length, ∀ (x : α), xs[i]? = some x → P x) : AllP P xs := by
  rw [allP_iff_getElem?]
  intro i x hx
  have hi : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hx
    cases hx
  exact h i hi x hx

theorem allP_set {α : Type} {P : α → Prop} {xs : List α} {i : ℕ} {x : α}
    (hxs : AllP P xs) (hx : P x) : AllP P (xs.set i x) := by
  rw [allP_iff_getElem?] at hxs ⊢
  intro k y hy
  by_cases hki : k = i
  · subst hki
    by_cases hlt : k < xs.length
    · rw [List.getElem?_set_self hlt] at hy
      cases hy; exact hx
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hlt)] at hy
      exact hxs k y hy
  · rw [List.getElem?_set_ne (Ne.symm hki)] at hy
    exact hxs k y hy

theorem array_repeat_allP {α : Type} {P : α → Prop} (n : Usize) {x : α} (hx : P x) :
    AllP P (Array.repeat n x).val := by
  intro y hy
  rw [Array.repeat, Array.from_val] at hy
  have := List.eq_of_mem_replicate hy
  subst this
  exact hx

theorem array_make_allP {α : Type} {P : α → Prop} (n : Usize) (l : List α)
    {hl : l.length = n.val} (hP : ∀ x ∈ l, P x) : AllP P (Array.make n l hl).val := by
  intro y hy
  unfold Array.make at hy
  rw [Array.from_val] at hy
  exact hP y hy

theorem array_index_allP {α : Type} {P : α → Prop} {n : Usize} {a : Array α n}
    (ha : AllP P a.val) (i : Usize) :
    ∀ x, Array.index_usize a i = Result.ok x → P x := by
  intro x hx
  unfold Array.index_usize at hx
  cases h : a.val[i.val]? with
  | none => simp [h] at hx
  | some y =>
    simp [h] at hx
    subst hx
    exact allP_iff_getElem?.mp ha i.val y h

theorem array_update_allP {α : Type} {P : α → Prop} {n : Usize} {a : Array α n}
    (ha : AllP P a.val) (i : Usize) {x : α} (hx : P x) :
    ∀ a', Array.update a i x = Result.ok a' → AllP P a'.val := by
  intro a' ha'
  unfold Array.update at ha'
  cases h : a.val[i.val]? with
  | none => simp [h] at ha'
  | some y =>
    simp [h] at ha'
    subst ha'
    rw [Array.from_val]
    exact allP_set ha hx

theorem array_index_mut_allP {α : Type} {P : α → Prop} {n : Usize} {a : Array α n}
    (ha : AllP P a.val) (i : Usize) :
    ∀ p, Array.index_mut_usize a i = Result.ok p →
      P p.1 ∧ ∀ x, P x → AllP P (p.2 x).val := by
  intro p hp
  unfold Array.index_mut_usize Array.index_usize at hp
  cases h : a.val[i.val]? with
  | none => simp [h] at hp
  | some y =>
    simp [h] at hp
    subst hp
    refine ⟨allP_iff_getElem?.mp ha i.val y h, fun x hx => ?_⟩
    rw [Array.set_val_eq]
    exact allP_set ha hx

theorem slice_index_allP {α : Type} {P : α → Prop} {s : Slice α}
    (hs : AllP P s.val) (i : Usize) :
    ∀ x, Slice.index_usize s i = Result.ok x → P x := by
  intro x hx
  unfold Slice.index_usize at hx
  cases h : s.val[i.val]? with
  | none => simp [h] at hx
  | some y =>
    simp [h] at hx
    subst hx
    exact allP_iff_getElem?.mp hs i.val y h

theorem vec_index_allP {α : Type} {P : α → Prop} {v : alloc.vec.Vec α}
    (hv : AllP P v.val) (i : Usize) :
    ∀ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x → P x := by
  intro x hx
  rw [alloc.vec.Vec.index_slice_index] at hx
  unfold alloc.vec.Vec.index_usize at hx
  cases h : v.val[i.val]? with
  | none => simp [h] at hx
  | some y =>
    simp [h] at hx
    subst hx
    exact allP_iff_getElem?.mp hv i.val y h

theorem vec_index_mut_set {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {p : α × (α → alloc.vec.Vec α)}
    (hp : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok p) :
    i.val < v.val.length ∧ v.val[i.val]? = some p.1 ∧
    ∀ x, (p.2 x).val = v.val.set i.val x := by
  rw [alloc.vec.Vec.index_mut_slice_index] at hp
  unfold alloc.vec.Vec.index_mut_usize alloc.vec.Vec.index_usize at hp
  cases h : v.val[i.val]? with
  | none => simp [h] at hp
  | some y =>
    simp [h] at hp
    subst hp
    have hlt : i.val < v.val.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
      cases h
    refine ⟨hlt, rfl, fun x => ?_⟩
    simp [alloc.vec.Vec.set]

theorem usize_max_val : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits]

theorem usize_max_ge_32 : 4294967295 ≤ Usize.max := by
  rw [usize_max_val]
  cases System.Platform.numBits_eq <;> simp_all

theorem usize_val_le_max (a : Usize) : a.val ≤ Usize.max := by
  rw [usize_max_val]
  have ha : a.bv.toNat < 2 ^ System.Platform.numBits := a.hBounds
  change a.bv.toNat ≤ 2 ^ System.Platform.numBits - 1
  omega

theorem usize_add_val_of_lt (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  simp only [Std.Usize.wrapping_add, UScalar.wrapping_add, UScalar.val, BitVec.toNat_add,
    UScalarTy.numBits] at h ⊢
  rw [usize_max_val] at h
  have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  exact Nat.mod_eq_of_lt (by omega)

theorem usize_sub_val_of_le (a b : Usize) (h : b.val ≤ a.val) :
    (Std.Usize.wrapping_sub a b).val = a.val - b.val := by
  simp only [Std.Usize.wrapping_sub, UScalar.wrapping_sub, UScalar.val, BitVec.toNat_sub,
    UScalarTy.numBits] at h ⊢
  have ha : a.bv.toNat < 2 ^ System.Platform.numBits := a.hBounds
  have hb : b.bv.toNat < 2 ^ System.Platform.numBits := b.hBounds
  have h' : b.bv.toNat ≤ a.bv.toNat := h
  have heq : 2 ^ System.Platform.numBits - b.bv.toNat + a.bv.toNat =
      2 ^ System.Platform.numBits + (a.bv.toNat - b.bv.toNat) := by omega
  rw [heq, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem usize_mul_val_of_lt (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  simp only [Std.Usize.wrapping_mul, UScalar.wrapping_mul, UScalar.val, BitVec.toNat_mul,
    UScalarTy.numBits] at h ⊢
  rw [usize_max_val] at h
  have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  exact Nat.mod_eq_of_lt (by omega)

theorem bind_eq_post {α β : Type} {m1 m2 : Result α} {k1 k2 : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hm : m1 = m2 ∧ ∀ x, m1 = Result.ok x → P x)
    (hk : ∀ x, P x → k1 x = k2 x ∧ ∀ y, k1 x = Result.ok y → Q y) :
    (m1 >>= k1) = (m2 >>= k2) ∧ ∀ y, (m1 >>= k1) = Result.ok y → Q y := by
  rw [hm.1]
  cases h : m2 with
  | vis e k =>
    simp only [Bind.bind, Aeneas.Std.bind_vis]
    refine ⟨?_, fun _ hr => False.elim (result_vis_ne_ok hr)⟩
    congr 1; funext r; exact PEmpty.elim r
  | div =>
    simp only [Bind.bind, Aeneas.Std.bind_div]
    exact ⟨trivial, fun _ hr => False.elim (result_div_ne_ok hr)⟩
  | ret x =>
    simp only [Bind.bind, Aeneas.Std.bind_ok]
    exact hk x (hm.2 x (hm.1.trans h))

theorem bind_same_post {α β : Type} (m : Result α) {k1 k2 : α → Result β}
    {P : α → Prop} {Q : β → Prop}
    (hp : ∀ x, m = Result.ok x → P x)
    (hk : ∀ x, P x → k1 x = k2 x ∧ ∀ y, k1 x = Result.ok y → Q y) :
    (m >>= k1) = (m >>= k2) ∧ ∀ y, (m >>= k1) = Result.ok y → Q y :=
  bind_eq_post ⟨rfl, hp⟩ hk

theorem bind_same_triv {α β : Type} (m : Result α) {k1 k2 : α → Result β} {Q : β → Prop}
    (hk : ∀ x, k1 x = k2 x ∧ ∀ y, k1 x = Result.ok y → Q y) :
    (m >>= k1) = (m >>= k2) ∧ ∀ y, (m >>= k1) = Result.ok y → Q y :=
  bind_eq_post ⟨rfl, fun _ _ => trivial⟩ (fun x _ => hk x)

theorem ok_eq_post {α : Type} (x : α) {P : α → Prop} (hx : P x) :
    (Result.ok x = Result.ok x) ∧ ∀ y, Result.ok x = Result.ok y → P y :=
  ⟨rfl, fun y hy => by rw [Result.ok.injEq] at hy; subst hy; exact hx⟩

macro "finish_ok" : tactic =>
  `(tactic| (
    constructor
    · first | rfl | trivial
    intro _cf _hcf
    change Result.ok _ = Result.ok _cf at _hcf
    rw [Result.ok.injEq] at _hcf
    subst _hcf
    dsimp only))

theorem loop_wf_eq_post {S R : Type}
    (meas : S → Nat) (I : S → Prop) (Post : R → Prop)
    (b1 b2 : S → Result (ControlFlow S R))
    (hstep : ∀ s, I s → b1 s = b2 s ∧
      ∀ cf, b1 s = Result.ok cf →
        match cf with
        | .cont s' => I s' ∧ meas s' < meas s
        | .done r => Post r) :
    ∀ s, I s → loop b1 s = loop b2 s ∧ ∀ r, loop b1 s = Result.ok r → Post r := by
  intro s hs
  induction hn : meas s using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rw [loop, loop]
    have ⟨heq, hcf⟩ := hstep s hs
    rw [heq]
    cases hb : b2 s with
    | vis e k =>
      simp only [Aeneas.Std.bind_vis]
      refine ⟨?_, fun _ hr => False.elim (result_vis_ne_ok hr)⟩
      congr 1; funext r; exact PEmpty.elim r
    | div =>
      simp only [Aeneas.Std.bind_div]
      exact ⟨trivial, fun _ hr => False.elim (result_div_ne_ok hr)⟩
    | ret cf =>
      simp only [Aeneas.Std.bind_ok]
      cases cf with
      | done r =>
        exact ⟨rfl, fun r' hr' => by rw [Result.ok.injEq] at hr'; subst hr'; exact hcf (.done r) (heq.trans hb)⟩
      | cont s' =>
        have ⟨hs', hlt⟩ := hcf (.cont s') (heq.trans hb)
        rw [hn] at hlt
        exact ih (meas s') hlt s' hs' rfl

theorem loop_wf_rel_ok {S R : Type}
    (meas : S → Nat) (Rel : S → S → Prop) (Post : R → R → Prop)
    (b1 b2 : S → Result (ControlFlow S R))
    (hstep : ∀ s1 s2, Rel s1 s2 →
      (∃ s1' s2', b1 s1 = Result.ok (.cont s1') ∧ b2 s2 = Result.ok (.cont s2') ∧
        Rel s1' s2' ∧ meas s1' < meas s1) ∨
      (∃ r1 r2, b1 s1 = Result.ok (.done r1) ∧ b2 s2 = Result.ok (.done r2) ∧ Post r1 r2)) :
    ∀ s1 s2, Rel s1 s2 → ∃ r1 r2, loop b1 s1 = Result.ok r1 ∧ loop b2 s2 = Result.ok r2 ∧ Post r1 r2 := by
  intro s1 s2 hr
  induction hn : meas s1 using Nat.strong_induction_on generalizing s1 s2 with
  | h n ih =>
    rcases hstep s1 s2 hr with ⟨s1', s2', h1, h2, hr', hlt⟩ | ⟨r1, r2, h1, h2, hp⟩
    · rw [hn] at hlt
      obtain ⟨r1, r2, hl1, hl2, hp⟩ := ih (meas s1') hlt s1' s2' hr' rfl
      refine ⟨r1, r2, ?_, ?_, hp⟩
      · rw [loop]; simp only [h1, Aeneas.Std.bind_ok]; exact hl1
      · rw [loop]; simp only [h2, Aeneas.Std.bind_ok]; exact hl2
    · refine ⟨r1, r2, ?_, ?_, hp⟩
      · rw [loop]; simp only [h1, Aeneas.Std.bind_ok]
      · rw [loop]; simp only [h2, Aeneas.Std.bind_ok]

/-! ## Section 2: Core field canonicality preservation & small helpers -/

theorem Quintic_ZERO_canon : CanonF AspisV2.aspis_core.field.quintic.Quintic.ZERO := by
  intro k hk
  unfold AspisV2.aspis_core.field.quintic.Quintic.ZERO
  rw [Array.repeat, Array.from_val, List.getElem?_replicate]
  simp [hk]

theorem Quintic_ONE_canon : CanonF AspisV2.aspis_core.field.quintic.Quintic.ONE := by
  intro k hk
  unfold AspisV2.aspis_core.field.quintic.Quintic.ONE
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem Decic_ZERO_canon : CanonG AspisV2.aspis_core.field.decic.Decic.ZERO := by
  unfold CanonG AspisV2.aspis_core.field.decic.Decic.ZERO
  exact ⟨Quintic_ZERO_canon, Quintic_ZERO_canon⟩

theorem Decic_ONE_canon : CanonG AspisV2.aspis_core.field.decic.Decic.ONE := by
  unfold CanonG AspisV2.aspis_core.field.decic.Decic.ONE
  exact ⟨Quintic_ONE_canon, Quintic_ZERO_canon⟩

theorem Quintic_add_eq_canon (a b : Q) (ha : CanonF a) (hb : CanonF b) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.add a b =
      AspisV2.aspis_core.field.quintic.Quintic.add a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Quintic.add a b = Result.ok c → CanonF c := by
  refine ⟨congrFun (congrFun eq_aspis_core_field_quintic_Quintic_add a) b, fun c hc => ?_⟩
  rw [eq_aspis_core_field_quintic_Quintic_add] at hc
  obtain ⟨c', hc', hcc'⟩ := Quintic_add_canon a b ha hb
  rw [hc, Result.ok.injEq] at hc'
  subst hc'; exact hcc'

private theorem Quintic_sub_loop_canon (a b : Q) (ha : CanonF a) (hb : CanonF b)
    (out : Array Std.U32 5#usize) (i : Usize) (hi : i.val ≤ 5)
    (hout : ∀ k < i.val, (out.val[k]?.getD 0#u32).val < 2147483647) :
    ∀ out', AspisV2.aspis_core.field.quintic.Quintic.sub_loop a b out i = Result.ok out' → CanonF out' := by
  have hmax := usize_max_ge_32
  unfold AspisV2.aspis_core.field.quintic.Quintic.sub_loop
  have hlp := loop_wf_eq_post
    (meas := fun s : Q × Q × Array Std.U32 5#usize × Usize => 5 - s.2.2.2.val)
    (I := fun s => s.1 = a ∧ s.2.1 = b ∧ s.2.2.2.val ≤ 5 ∧
      ∀ k < s.2.2.2.val, (s.2.2.1.val[k]?.getD 0#u32).val < 2147483647)
    (Post := CanonF)
    (fun s => AspisV2.aspis_core.field.quintic.Quintic.sub_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => AspisV2.aspis_core.field.quintic.Quintic.sub_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2)
    (by
      rintro ⟨a', b', outc, ic⟩ ⟨ha', hb', hicle, houtc⟩
      dsimp only at ha' hb' hicle houtc
      subst a'; subst b'
      unfold AspisV2.aspis_core.field.quintic.Quintic.sub_loop.body
      by_cases hilt : ic.val < 5
      · have hlt : ic < 5#usize := hilt
        simp only [hlt, ↓reduceIte]
        obtain ⟨av, ha_i, gav⟩ := arr5_idx_ok a ic hilt
        obtain ⟨bv, hb_i, gbv⟩ := arr5_idx_ok b ic hilt
        have hav : av.val < 2147483647 := by have := ha ic.val hilt; rw [gav] at this; exact this
        have hbv : bv.val < 2147483647 := by have := hb ic.val hilt; rw [gbv] at this; exact this
        simp only [ha_i, hb_i, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have hi1 : (Std.Usize.wrapping_add ic 1#usize).val = ic.val + 1 :=
          usize_add_val_of_lt ic 1#usize (by change ic.val + 1 ≤ Usize.max; omega)
        have hlen : ic.val < outc.val.length := by rw [outc.property]; exact hilt
        have hstep_rv : ∀ (rv : Std.U32) (out1 : Array Std.U32 5#usize), rv.val < 2147483647 →
            Array.update outc ic rv = Result.ok out1 →
            (a = a ∧ b = b ∧ (Std.Usize.wrapping_add ic 1#usize).val ≤ 5 ∧
              ∀ k < (Std.Usize.wrapping_add ic 1#usize).val, (out1.val[k]?.getD 0#u32).val < 2147483647) ∧
            5 - (Std.Usize.wrapping_add ic 1#usize).val < 5 - ic.val := by
          intro rv out1 hrv hout1
          unfold Array.update at hout1
          simp [List.getElem?_eq_getElem hlen] at hout1
          subst hout1
          refine ⟨⟨rfl, rfl, by omega, fun k hk => ?_⟩, by omega⟩
          rw [Array.from_val]
          by_cases hki : k = ic.val
          · subst hki; rw [List.getElem?_set_self hlen]; exact hrv
          · rw [List.getElem?_set_ne (Ne.symm hki)]; exact houtc k (by omega)
        by_cases hge : av ≥ bv
        · simp only [hge, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
          have hrv : (Std.U32.wrapping_sub av bv).val < 2147483647 := by
            have hle : bv.val ≤ av.val := hge
            rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def]
            change (av.val + (4294967296 - bv.val)) % 4294967296 < 2147483647
            omega
          refine ⟨trivial, ?_⟩
          exact (bind_same_post (Array.update outc ic _) (fun out1 hout1 => hstep_rv _ out1 hrv hout1)
            (fun out1 hout1 => by finish_ok; exact hout1)).2
        · simp only [hge, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
          have hrv : (Std.U32.wrapping_add av (Std.U32.wrapping_sub AspisV2.aspis_core.field.quintic.P_U32 bv)).val < 2147483647 := by
            have hlt' : av.val < bv.val := by change ¬ (bv.val ≤ av.val) at hge; omega
            have hsub : (Std.U32.wrapping_sub AspisV2.aspis_core.field.quintic.P_U32 bv).val = 2147483647 - bv.val := by
              rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, p_u32_val]
              change (2147483647 + (4294967296 - bv.val)) % 4294967296 = 2147483647 - bv.val
              omega
            rw [Std.U32.wrapping_add_val_eq, UScalar.size_def, hsub]
            change (av.val + (2147483647 - bv.val)) % 4294967296 < 2147483647
            omega
          refine ⟨trivial, ?_⟩
          exact (bind_same_post (Array.update outc ic _) (fun out1 hout1 => hstep_rv _ out1 hrv hout1)
            (fun out1 hout1 => by finish_ok; exact hout1)).2
      · have hnot : ¬ (ic < 5#usize) := hilt
        simp only [hnot, ↓reduceIte]
        finish_ok
        intro k hk; exact houtc k (by omega))
    (a, b, out, i) ⟨rfl, rfl, hi, hout⟩
  exact hlp.2

theorem Quintic_sub_eq_canon (a b : Q) (ha : CanonF a) (hb : CanonF b) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.sub a b =
      AspisV2.aspis_core.field.quintic.Quintic.sub a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Quintic.sub a b = Result.ok c → CanonF c := by
  refine ⟨congrFun (congrFun eq_aspis_core_field_quintic_Quintic_sub a) b, fun c hc => ?_⟩
  rw [eq_aspis_core_field_quintic_Quintic_sub] at hc
  unfold AspisV2.aspis_core.field.quintic.Quintic.sub at hc
  dsimp only at hc
  cases h : AspisV2.aspis_core.field.quintic.Quintic.sub_loop a b (Array.repeat 5#usize 0#u32) 0#usize with
  | vis _ _ => rw [h] at hc; simp only [Aeneas.Std.bind_vis] at hc; exact False.elim (result_vis_ne_ok hc)
  | div => rw [h] at hc; simp only [Aeneas.Std.bind_div] at hc; exact False.elim (result_div_ne_ok hc)
  | ret out' =>
    simp only [h, Aeneas.Std.bind_ok, Result.ok.injEq] at hc
    subst hc
    exact Quintic_sub_loop_canon a b ha hb (Array.repeat 5#usize 0#u32) 0#usize (by decide) (fun k hk => by change k < 0 at hk; omega) out' h

theorem Quintic_double_eq_canon (a : Q) (ha : CanonF a) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.double a =
      AspisV2.aspis_core.field.quintic.Quintic.double a ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Quintic.double a = Result.ok c → CanonF c := by
  refine ⟨congrFun eq_aspis_core_field_quintic_Quintic_double a, fun c hc => ?_⟩
  rw [eq_aspis_core_field_quintic_Quintic_double] at hc
  unfold AspisV2.aspis_core.field.quintic.Quintic.double at hc
  exact (Quintic_add_eq_canon a a ha ha).2 c (by rw [eq_aspis_core_field_quintic_Quintic_add]; exact hc)

theorem Quintic_mul_eq_canon (a b : Q) (ha : CanonF a) (hb : CanonF b) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul a b =
      AspisV2.aspis_core.field.quintic.Quintic.mul a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul a b = Result.ok c → CanonF c := by
  obtain ⟨c', h9, h5, hc'⟩ := Quintic_mul_eq_of_le_p a b ha.lePF hb.lePF
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Quintic_mul_add_eq_canon (a b d : Q) (ha : CanonF a) (hb : CanonF b) (hd : CanonF d) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add a b d =
      AspisV2.aspis_core.field.quintic.Quintic.mul_add a b d ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_add a b d = Result.ok c → CanonF c := by
  obtain ⟨c', h9, h5, hc'⟩ := Quintic_mul_add_eq_of_le_p a b d ha.lePF hb.lePF hd
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Quintic_square_eq_canon (a : Q) (ha : CanonF a) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.square a =
      AspisV2.aspis_core.field.quintic.Quintic.square a ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Quintic.square a = Result.ok c → CanonF c := by
  obtain ⟨c', h9, h5, hc'⟩ := Quintic_square_eq_of_le_p a ha.lePF
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Prepared_new_eq_canon (a : Q) (ha : CanonF a) :
    AspisV2Pin8.aspis_core.field.quintic.Prepared.new a =
      AspisV2.aspis_core.field.quintic.Prepared.new a ∧
    ∀ p, AspisV2Pin8.aspis_core.field.quintic.Prepared.new a = Result.ok p → CanonPrep p := by
  refine ⟨congrFun eq_pin9_Prepared_new a, fun p hp => ?_⟩
  rw [eq_pin9_Prepared_new] at hp
  obtain ⟨p', hp', hcp⟩ := Prepared_new_canon a ha
  rw [hp, Result.ok.injEq] at hp'; subst hp'; exact hcp

theorem Prepared_mul_eq_canon (p : Prep) (b : Q) (hp : CanonPrep p) (hb : CanonF b) :
    AspisV2Pin8.aspis_core.field.quintic.Prepared.mul p b =
      AspisV2.aspis_core.field.quintic.Prepared.mul p b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Prepared.mul p b = Result.ok c → CanonF c := by
  obtain ⟨c', h9, h5, hc'⟩ := Prepared_mul_eq_of_canon p b hp hb
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Prepared_mul_add_eq_canon (p : Prep) (b d : Q) (hp : CanonPrep p) (hb : CanonF b) (hd : CanonF d) :
    AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add p b d =
      AspisV2.aspis_core.field.quintic.Prepared.mul_add p b d ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Prepared.mul_add p b d = Result.ok c → CanonF c := by
  obtain ⟨c', h9, h5, hc'⟩ := Prepared_mul_add_eq_of_canon p b d hp hb hd
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Decic_add_eq_canon (a b : D) (ha : CanonG a) (hb : CanonG b) :
    AspisV2Pin8.aspis_core.field.decic.Decic.add a b =
      AspisV2.aspis_core.field.decic.Decic.add a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.add a b = Result.ok c → CanonG c := by
  refine ⟨congrFun (congrFun eq_aspis_core_field_decic_Decic_add a) b, fun c hc => ?_⟩
  rw [eq_aspis_core_field_decic_Decic_add] at hc
  unfold AspisV2.aspis_core.field.decic.Decic.add at hc
  obtain ⟨lo, hlo, clo⟩ := Quintic_add_canon a.lo b.lo ha.1 hb.1
  obtain ⟨hi, hhi, chi⟩ := Quintic_add_canon a.hi b.hi ha.2 hb.2
  simp only [hlo, hhi, Aeneas.Std.bind_ok, Result.ok.injEq] at hc
  subst hc; exact ⟨clo, chi⟩

theorem Decic_sub_eq_canon (a b : D) (ha : CanonG a) (hb : CanonG b) :
    AspisV2Pin8.aspis_core.field.decic.Decic.sub a b =
      AspisV2.aspis_core.field.decic.Decic.sub a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.sub a b = Result.ok c → CanonG c := by
  refine ⟨congrFun (congrFun eq_aspis_core_field_decic_Decic_sub a) b, fun c hc => ?_⟩
  rw [eq_aspis_core_field_decic_Decic_sub] at hc
  unfold AspisV2.aspis_core.field.decic.Decic.sub at hc
  have hlo := (Quintic_sub_eq_canon a.lo b.lo ha.1 hb.1).2
  have hhi := (Quintic_sub_eq_canon a.hi b.hi ha.2 hb.2).2
  rw [eq_aspis_core_field_quintic_Quintic_sub] at hlo hhi
  cases h1 : AspisV2.aspis_core.field.quintic.Quintic.sub a.lo b.lo with
  | vis _ _ => rw [h1] at hc; simp only [Aeneas.Std.bind_vis] at hc; exact False.elim (result_vis_ne_ok hc)
  | div => rw [h1] at hc; simp only [Aeneas.Std.bind_div] at hc; exact False.elim (result_div_ne_ok hc)
  | ret lo =>
    simp only [h1, Aeneas.Std.bind_ok] at hc
    cases h2 : AspisV2.aspis_core.field.quintic.Quintic.sub a.hi b.hi with
    | vis _ _ => rw [h2] at hc; simp only [Aeneas.Std.bind_vis] at hc; exact False.elim (result_vis_ne_ok hc)
    | div => rw [h2] at hc; simp only [Aeneas.Std.bind_div] at hc; exact False.elim (result_div_ne_ok hc)
    | ret hi =>
      simp only [h2, Aeneas.Std.bind_ok, Result.ok.injEq] at hc
      subst hc; exact ⟨hlo lo h1, hhi hi h2⟩

theorem Decic_add_f_eq_canon (a : D) (b : Q) (ha : CanonG a) (hb : CanonF b) :
    AspisV2Pin8.aspis_core.field.decic.Decic.add_f a b =
      AspisV2.aspis_core.field.decic.Decic.add_f a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.add_f a b = Result.ok c → CanonG c := by
  refine ⟨congrFun (congrFun eq_aspis_core_field_decic_Decic_add_f a) b, fun c hc => ?_⟩
  rw [eq_aspis_core_field_decic_Decic_add_f] at hc
  unfold AspisV2.aspis_core.field.decic.Decic.add_f at hc
  obtain ⟨lo, hlo, clo⟩ := Quintic_add_canon a.lo b ha.1 hb
  simp only [hlo, Aeneas.Std.bind_ok, Result.ok.injEq] at hc
  subst hc; exact ⟨clo, ha.2⟩

theorem Decic_sub_f_eq_canon (a : D) (b : Q) (ha : CanonG a) (hb : CanonF b) :
    AspisV2Pin8.aspis_core.field.decic.Decic.sub_f a b =
      AspisV2.aspis_core.field.decic.Decic.sub_f a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.sub_f a b = Result.ok c → CanonG c := by
  refine ⟨congrFun (congrFun eq_aspis_core_field_decic_Decic_sub_f a) b, fun c hc => ?_⟩
  rw [eq_aspis_core_field_decic_Decic_sub_f] at hc
  unfold AspisV2.aspis_core.field.decic.Decic.sub_f at hc
  have hlo := (Quintic_sub_eq_canon a.lo b ha.1 hb).2
  rw [eq_aspis_core_field_quintic_Quintic_sub] at hlo
  cases h1 : AspisV2.aspis_core.field.quintic.Quintic.sub a.lo b with
  | vis _ _ => rw [h1] at hc; simp only [Aeneas.Std.bind_vis] at hc; exact False.elim (result_vis_ne_ok hc)
  | div => rw [h1] at hc; simp only [Aeneas.Std.bind_div] at hc; exact False.elim (result_div_ne_ok hc)
  | ret lo =>
    simp only [h1, Aeneas.Std.bind_ok, Result.ok.injEq] at hc
    subst hc; exact ⟨hlo lo h1, ha.2⟩

theorem Decic_mul_eq_canon (a b : D) (ha : CanonG a) (hb : CanonG b) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul a b =
      AspisV2.aspis_core.field.decic.Decic.mul a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.mul a b = Result.ok c → CanonG c := by
  obtain ⟨c', h9, h5, hc'⟩ := Decic_mul_eq_of_canon a b ha hb
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Decic_mul_add_eq_canon (a b d : D) (ha : CanonG a) (hb : CanonG b) (hd : CanonG d) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_add a b d =
      AspisV2.aspis_core.field.decic.Decic.mul_add a b d ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.mul_add a b d = Result.ok c → CanonG c := by
  obtain ⟨c', h9, h5, hc'⟩ := Decic_mul_add_eq_of_canon a b d ha hb hd
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Decic_mul_f_eq_canon (a : D) (b : Q) (ha : CanonG a) (hb : CanonF b) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_f a b =
      AspisV2.aspis_core.field.decic.Decic.mul_f a b ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.mul_f a b = Result.ok c → CanonG c := by
  obtain ⟨c', h9, h5, hc'⟩ := Decic_mul_f_eq_of_canon a b ha hb
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Decic_mul_f_add_eq_canon (a : D) (b : Q) (d : D) (ha : CanonG a) (hb : CanonF b) (hd : CanonG d) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add a b d =
      AspisV2.aspis_core.field.decic.Decic.mul_f_add a b d ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add a b d = Result.ok c → CanonG c := by
  obtain ⟨c', h9, h5, hc'⟩ := Decic_mul_f_add_eq_of_canon a b d ha hb hd
  exact ⟨h9.trans h5.symm, fun c hc => by rw [h9, Result.ok.injEq] at hc; subst hc; exact hc'⟩

theorem Quintic_mul_m31_eq_canon (a : Q) (m : AspisV2.aspis_core.field.M31)
    (ha : CanonF a) (hm : m.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 a m =
      AspisV2.aspis_core.field.quintic.Quintic.mul_m31 a m ∧
    ∀ c, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 a m = Result.ok c → CanonF c := by
  have heq : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 a m =
      AspisV2.aspis_core.field.quintic.Quintic.mul_m31 a m := by
    apply Quintic_mul_m31_eq_of_lt a m
    intro k hk
    have hak := ha k hk
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hak) (Nat.le_of_lt hm)) (by decide)
  refine ⟨heq, fun c hc => ?_⟩
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 at hc
  obtain ⟨a0, h0, _⟩ := arr5_idx_ok a 0#usize (by decide)
  obtain ⟨a1, h1, _⟩ := arr5_idx_ok a 1#usize (by decide)
  obtain ⟨a2, h2, _⟩ := arr5_idx_ok a 2#usize (by decide)
  obtain ⟨a3, h3, _⟩ := arr5_idx_ok a 3#usize (by decide)
  obtain ⟨a4, h4, _⟩ := arr5_idx_ok a 4#usize (by decide)
  simp only [h0, h1, h2, h3, h4, Aeneas.Std.lift, Aeneas.Std.bind_ok] at hc
  obtain ⟨r0, hr0, _, hr0v⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 m))
  obtain ⟨r1, hr1, _, hr1v⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 m))
  obtain ⟨r2, hr2, _, hr2v⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 m))
  obtain ⟨r3, hr3, _, hr3v⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 m))
  obtain ⟨r4, hr4, _, hr4v⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 m))
  rw [hr0, hr1, hr2, hr3, hr4] at hc
  simp only [Aeneas.Std.bind_ok, Result.ok.injEq] at hc
  subst hc
  intro k hk
  match k, hk with
  | 0, _ => exact hr0v | 1, _ => exact hr1v | 2, _ => exact hr2v | 3, _ => exact hr3v | 4, _ => exact hr4v

theorem Decic_mul_m31_eq_canon (a : D) (m : AspisV2.aspis_core.field.M31)
    (ha : CanonG a) (hm : m.val < 2147483647) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 a m =
      AspisV2.aspis_core.field.decic.Decic.mul_m31 a m ∧
    ∀ c, AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 a m = Result.ok c → CanonG c := by
  have heq : AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 a m =
      AspisV2.aspis_core.field.decic.Decic.mul_m31 a m := by
    apply Decic_mul_m31_eq_of_lt a m
    · intro k hk; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (ha.1 k hk)) (Nat.le_of_lt hm)) (by decide)
    · intro k hk; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (ha.2 k hk)) (Nat.le_of_lt hm)) (by decide)
  refine ⟨heq, fun c hc => ?_⟩
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 at hc
  have hlo := (Quintic_mul_m31_eq_canon a.lo m ha.1 hm).2
  have hhi := (Quintic_mul_m31_eq_canon a.hi m ha.2 hm).2
  cases h1 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 a.lo m with
  | vis e k => rw [h1] at hc; simp only [Aeneas.Std.bind_vis] at hc; exact False.elim (result_vis_ne_ok hc)
  | div => rw [h1] at hc; simp only [Aeneas.Std.bind_div] at hc; exact False.elim (result_div_ne_ok hc)
  | ret qlo =>
    simp only [h1, Aeneas.Std.bind_ok] at hc
    cases h2 : AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 a.hi m with
    | vis e k => rw [h2] at hc; simp only [Aeneas.Std.bind_vis] at hc; exact False.elim (result_vis_ne_ok hc)
    | div => rw [h2] at hc; simp only [Aeneas.Std.bind_div] at hc; exact False.elim (result_div_ne_ok hc)
    | ret qhi =>
      simp only [h2, Aeneas.Std.bind_ok, Result.ok.injEq] at hc
      subst hc
      exact ⟨hlo qlo h1, hhi qhi h2⟩

def DenseDotGFRel (n : ℕ) (d9 d5 : DDGF) : Prop :=
  DenseDotRel n d9.lo d5.lo ∧ DenseDotRel n d9.hi d5.hi

theorem DenseDotGF_new_rel :
    ∃ d,
      AspisV2Pin8.aspis_core.field.decic.DenseDotGF.new = Result.ok d ∧
      AspisV2.aspis_core.field.decic.DenseDotGF.new = Result.ok d ∧
      DenseDotGFRel 0 d d := by
  obtain ⟨dd, h9, h5, hr⟩ := DenseDot_new_rel
  refine ⟨{ lo := dd, hi := dd }, ?_, ?_, ⟨hr, hr⟩⟩
  · unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.new; simp [h9]
  · unfold AspisV2.aspis_core.field.decic.DenseDotGF.new; simp [h5]

theorem DenseDotGF_push_rel {n : ℕ} (hn : n < 1000000) {d9 d5 : DDGF}
    (hr : DenseDotGFRel n d9 d5) {g : D} {f : Q} (hg : CanonG g) (hf : CanonF f) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_core.field.decic.DenseDotGF.push d9 g f = Result.ok d9' ∧
      AspisV2.aspis_core.field.decic.DenseDotGF.push d5 g f = Result.ok d5' ∧
      DenseDotGFRel (n + 1) d9' d5' := by
  obtain ⟨lo9, lo5, hlo9, hlo5, hrl⟩ := DenseDot_push_rel hn hr.1 hg.1 hf
  obtain ⟨hi9, hi5, hhi9, hhi5, hrh⟩ := DenseDot_push_rel hn hr.2 hg.2 hf
  refine ⟨{ lo := lo9, hi := hi9 }, { lo := lo5, hi := hi5 }, ?_, ?_, ⟨hrl, hrh⟩⟩
  · unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.push; simp [hlo9, hhi9]
  · unfold AspisV2.aspis_core.field.decic.DenseDotGF.push; simp [hlo5, hhi5]

theorem DenseDotGF_finish_eq {n : ℕ} {d9 d5 : DDGF} (hr : DenseDotGFRel n d9 d5) :
    ∃ r,
      AspisV2Pin8.aspis_core.field.decic.DenseDotGF.finish d9 = Result.ok r ∧
      AspisV2.aspis_core.field.decic.DenseDotGF.finish d5 = Result.ok r ∧
      CanonG r := by
  obtain ⟨lo, hlo9, hlo5, clo⟩ := DenseDot_finish_eq hr.1
  obtain ⟨hi, hhi9, hhi5, chi⟩ := DenseDot_finish_eq hr.2
  refine ⟨{ lo := lo, hi := hi }, ?_, ?_, ⟨clo, chi⟩⟩
  · unfold AspisV2Pin8.aspis_core.field.decic.DenseDotGF.finish; simp [hlo9, hhi9]
  · unfold AspisV2.aspis_core.field.decic.DenseDotGF.finish; simp [hlo5, hhi5]

theorem double_x_f_eq_canon (x : Q) (hx : CanonF x) :
    AspisV2Pin8.aspis_core.field.quintic.double_x_f x =
      AspisV2.aspis_core.field.quintic.double_x_f x ∧
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.double_x_f x = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_core.field.quintic.double_x_f AspisV2.aspis_core.field.quintic.double_x_f
  apply bind_eq_post (Quintic_square_eq_canon x hx); intro s hs
  apply bind_eq_post (Quintic_add_eq_canon s s hs hs); intro q hq
  rw [eq_aspis_core_field_quintic_Quintic_ONE]
  exact Quintic_sub_eq_canon q _ hq Quintic_ONE_canon

theorem sum_products4_eq_canon (x y : Array Q 4#usize) (hx : CanonArrF x) (hy : CanonArrF y) :
    AspisV2Pin8.aspis_core.field.quintic.sum_products4 x y =
      AspisV2.aspis_core.field.quintic.sum_products4 x y ∧
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.sum_products4 x y = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_core.field.quintic.sum_products4 AspisV2.aspis_core.field.quintic.sum_products4
  obtain ⟨d0, hd0n, hd0o, hr0⟩ := DenseDot_new_rel
  simp only [hd0n, hd0o, Aeneas.Std.bind_ok]
  have idx4 (a : Array Q 4#usize) (ha : CanonArrF a) (k : Usize) (hk : k.val < 4) :
      ∃ q, Array.index_usize a k = Result.ok q ∧ CanonF q := by
    have hlt : k.val < a.val.length := by rw [a.property]; exact hk
    have hix : Array.index_usize a k = Result.ok (a.val[k.val]'hlt) := by
      unfold Array.index_usize; simp [List.getElem?_eq_getElem hlt]
    exact ⟨a.val[k.val]'hlt, hix, array_index_allP ha k _ hix⟩
  obtain ⟨x0, hx0, cx0⟩ := idx4 x hx 0#usize (by decide)
  obtain ⟨y0, hy0, cy0⟩ := idx4 y hy 0#usize (by decide)
  obtain ⟨x1, hx1, cx1⟩ := idx4 x hx 1#usize (by decide)
  obtain ⟨y1, hy1, cy1⟩ := idx4 y hy 1#usize (by decide)
  obtain ⟨x2, hx2, cx2⟩ := idx4 x hx 2#usize (by decide)
  obtain ⟨y2, hy2, cy2⟩ := idx4 y hy 2#usize (by decide)
  obtain ⟨x3, hx3, cx3⟩ := idx4 x hx 3#usize (by decide)
  obtain ⟨y3, hy3, cy3⟩ := idx4 y hy 3#usize (by decide)
  obtain ⟨d1n, d1o, hd1n, hd1o, hr1⟩ := DenseDot_push_rel (by decide) hr0 cx0 cy0
  obtain ⟨d2n, d2o, hd2n, hd2o, hr2⟩ := DenseDot_push_rel (by decide) hr1 cx1 cy1
  obtain ⟨d3n, d3o, hd3n, hd3o, hr3⟩ := DenseDot_push_rel (by decide) hr2 cx2 cy2
  obtain ⟨d4n, d4o, hd4n, hd4o, hr4⟩ := DenseDot_push_rel (by decide) hr3 cx3 cy3
  obtain ⟨r, hrn, hro, cr⟩ := DenseDot_finish_eq hr4
  simp only [hx0, hy0, hx1, hy1, hx2, hy2, hx3, hy3, hd1n, hd1o, hd2n, hd2o, hd3n, hd3o, hd4n, hd4o,
    hrn, hro, Aeneas.Std.bind_ok]
  exact ⟨trivial, fun r' hr' => by rw [Result.ok.injEq] at hr'; subst hr'; exact cr⟩

private theorem arr5_update_ok {α : Type} (a : Array α 5#usize) (i : Usize) (hi : i.val < 5) (v : α) :
    ∃ a', Array.update a i v = Result.ok a' := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, a.property]),
    by unfold Array.update; simp [List.getElem?_eq_getElem hlen]⟩

private theorem arr5_index_mut_ok {α : Type} (a : Array α 5#usize) (i : Usize) (hi : i.val < 5) :
    ∃ p, Array.index_mut_usize a i = Result.ok p := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  unfold Array.index_mut_usize Array.index_usize
  simp [List.getElem?_eq_getElem hlen]

private theorem ScalarDot_push_count
    {s9 s9' : AspisV2.aspis_core.field.quintic.ScalarDot}
    {x : Q} {y : AspisV2.aspis_core.field.M31}
    (h : AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push s9 x y = Result.ok s9') :
    s9'.count = Std.Usize.wrapping_add s9.count 1#usize := by
  unfold AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push at h
  obtain ⟨x0, hx0, _⟩ := arr5_idx_ok x 0#usize (by decide)
  obtain ⟨x1, hx1, _⟩ := arr5_idx_ok x 1#usize (by decide)
  obtain ⟨x2, hx2, _⟩ := arr5_idx_ok x 2#usize (by decide)
  obtain ⟨x3, hx3, _⟩ := arr5_idx_ok x 3#usize (by decide)
  obtain ⟨x4, hx4, _⟩ := arr5_idx_ok x 4#usize (by decide)
  simp only [hx0, hx1, hx2, hx3, hx4, Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
  obtain ⟨v0, hv0, _⟩ := arr5_idx_ok s9.sums 0#usize (by decide)
  rw [hv0] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨a1, ha1⟩ := arr5_update_ok s9.sums 0#usize (by decide) (Std.U64.wrapping_add v0 (Std.U64.wrapping_mul (UScalar.cast .U64 x0) (UScalar.cast .U64 y)))
  rw [ha1] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨v1, hv1, _⟩ := arr5_idx_ok a1 1#usize (by decide)
  rw [hv1] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨a2, ha2⟩ := arr5_update_ok a1 1#usize (by decide) (Std.U64.wrapping_add v1 (Std.U64.wrapping_mul (UScalar.cast .U64 x1) (UScalar.cast .U64 y)))
  rw [ha2] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨v2, hv2, _⟩ := arr5_idx_ok a2 2#usize (by decide)
  rw [hv2] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨a3, ha3⟩ := arr5_update_ok a2 2#usize (by decide) (Std.U64.wrapping_add v2 (Std.U64.wrapping_mul (UScalar.cast .U64 x2) (UScalar.cast .U64 y)))
  rw [ha3] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨v3, hv3, _⟩ := arr5_idx_ok a3 3#usize (by decide)
  rw [hv3] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨a4, ha4⟩ := arr5_update_ok a3 3#usize (by decide) (Std.U64.wrapping_add v3 (Std.U64.wrapping_mul (UScalar.cast .U64 x3) (UScalar.cast .U64 y)))
  rw [ha4] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨v4, hv4, _⟩ := arr5_idx_ok a4 4#usize (by decide)
  rw [hv4] at h; simp only [Aeneas.Std.bind_ok] at h
  obtain ⟨⟨_, back⟩, hm4⟩ := arr5_index_mut_ok a4 4#usize (by decide)
  rw [hm4] at h; simp only [Aeneas.Std.bind_ok] at h
  split_ifs at h
  · let b4 := back (Std.U64.wrapping_add v4 (Std.U64.wrapping_mul (UScalar.cast .U64 x4) (UScalar.cast .U64 y)))
    change (do
      let i27 ← Array.index_usize b4 0#usize
      let i28 ← AspisV2Pin8.aspis_core.field.quintic.fold_m31 i27
      let a5 ← Array.update b4 0#usize i28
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
      Result.ok { sums := a9, count := Std.Usize.wrapping_add s9.count 1#usize }) = Result.ok s9' at h
    obtain ⟨w0, hw0, _⟩ := arr5_idx_ok b4 0#usize (by decide)
    obtain ⟨f0, hf0, _, _⟩ := fold_m31_foldpin_ok w0
    obtain ⟨b5, hb5⟩ := arr5_update_ok b4 0#usize (by decide) f0
    obtain ⟨w1, hw1, _⟩ := arr5_idx_ok b5 1#usize (by decide)
    obtain ⟨f1, hf1, _, _⟩ := fold_m31_foldpin_ok w1
    obtain ⟨b6, hb6⟩ := arr5_update_ok b5 1#usize (by decide) f1
    obtain ⟨w2, hw2, _⟩ := arr5_idx_ok b6 2#usize (by decide)
    obtain ⟨f2, hf2, _, _⟩ := fold_m31_foldpin_ok w2
    obtain ⟨b7, hb7⟩ := arr5_update_ok b6 2#usize (by decide) f2
    obtain ⟨w3, hw3, _⟩ := arr5_idx_ok b7 3#usize (by decide)
    obtain ⟨f3, hf3, _, _⟩ := fold_m31_foldpin_ok w3
    obtain ⟨b8, hb8⟩ := arr5_update_ok b7 3#usize (by decide) f3
    obtain ⟨w4, hw4, _⟩ := arr5_idx_ok b8 4#usize (by decide)
    obtain ⟨f4, hf4, _, _⟩ := fold_m31_foldpin_ok w4
    obtain ⟨b9, hb9⟩ := arr5_update_ok b8 4#usize (by decide) f4
    simp only [hw0, hf0, hb5, hw1, hf1, hb6, hw2, hf2, hb7, hw3, hf3, hb8, hw4, hf4, hb9,
      Aeneas.Std.bind_ok, Result.ok.injEq] at h
    subst h; rfl
  · simp at h; subst h; rfl

theorem m31_dot_eq_canon (x : Slice Q) (w : Slice AspisV2.aspis_core.field.M31)
    (hx : AllP CanonF x.val) (hw : AllP (fun m : AspisV2.aspis_core.field.M31 => m.val < 2147483647) w.val)
    (hlen : x.val.length ≤ w.val.length) (hsmall : x.val.length < 4294967296) :
    AspisV2Pin8.aspis_core.field.quintic.m31_dot x w =
      AspisV2.aspis_core.field.quintic.m31_dot x w ∧
    ∀ r, AspisV2Pin8.aspis_core.field.quintic.m31_dot x w = Result.ok r → CanonF r := by
  unfold AspisV2Pin8.aspis_core.field.quintic.m31_dot AspisV2.aspis_core.field.quintic.m31_dot
  obtain ⟨d0, hd0n, hd0o, hr0⟩ := ScalarDot_new_rel
  have hd0c : d0.count.val = 0 := by
    unfold AspisV2.aspis_core.field.quintic.ScalarDot.new at hd0o
    rw [Result.ok.injEq] at hd0o; subst hd0o; rfl
  simp only [hd0n, hd0o, Aeneas.Std.bind_ok]
  have hloop : ∀ (d9 d5 : AspisV2.aspis_core.field.quintic.ScalarDot) (i : Usize),
      i.val ≤ x.val.length → d9.count.val = i.val → ScalarDotRel d9 d5 →
      ∃ d9' d5',
        AspisV2Pin8.aspis_core.field.quintic.m31_dot_loop x w d9 i = Result.ok d9' ∧
        AspisV2.aspis_core.field.quintic.m31_dot_loop x w d5 i = Result.ok d5' ∧
        ScalarDotRel d9' d5' := by
    intro d9 d5 i hi hc hr
    unfold AspisV2Pin8.aspis_core.field.quintic.m31_dot_loop AspisV2.aspis_core.field.quintic.m31_dot_loop
    apply loop_wf_rel_ok
      (meas := fun s : AspisV2.aspis_core.field.quintic.ScalarDot × Usize => x.val.length - s.2.val)
      (Rel := fun s1 s2 => s1.2 = s2.2 ∧ s1.2.val ≤ x.val.length ∧ s1.1.count.val = s1.2.val ∧ ScalarDotRel s1.1 s2.1)
      (Post := fun r1 r2 => ScalarDotRel r1 r2)
    · rintro ⟨s9, j⟩ ⟨s5, j2⟩ ⟨rfl, hjle, hjc, hrel⟩
      dsimp only at hjle hjc
      unfold AspisV2Pin8.aspis_core.field.quintic.m31_dot_loop.body
        AspisV2.aspis_core.field.quintic.m31_dot_loop.body
      by_cases hjlt : j.val < x.val.length
      · have hcond : j < Slice.len x := by
          show j.val < (Slice.len x).val; rw [Slice.len_val]; exact hjlt
        have hxj : Slice.index_usize x j = Result.ok (x.val[j.val]'hjlt) := by
          unfold Slice.index_usize; simp [List.getElem?_eq_getElem hjlt]
        have cq : CanonF (x.val[j.val]'hjlt) := slice_index_allP hx j _ hxj
        have hltw : j.val < w.val.length := by omega
        have hwj : Slice.index_usize w j = Result.ok (w.val[j.val]'hltw) := by
          unfold Slice.index_usize; simp [List.getElem?_eq_getElem hltw]
        have cm : (w.val[j.val]'hltw).val < 2147483647 := slice_index_allP hw j _ hwj
        have hs9lt : s9.count.val + 1 < 4294967296 := by rw [hjc]; omega
        obtain ⟨s9', s5', hs9', hs5', hrel'⟩ := ScalarDot_push_rel hrel hs9lt cq cm
        have hmax := usize_max_ge_32
        have hs9c : s9'.count.val = j.val + 1 := by
          rw [ScalarDot_push_count hs9', usize_add_val_of_lt s9.count 1#usize (by rw [hjc]; change j.val + 1 ≤ Usize.max; omega), hjc]; rfl
        have hj1 : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
          usize_add_val_of_lt j 1#usize (by change j.val + 1 ≤ Usize.max; omega)
        left
        refine ⟨(s9', Std.Usize.wrapping_add j 1#usize), (s5', Std.Usize.wrapping_add j 1#usize), ?_, ?_,
          ⟨rfl, by dsimp; omega, by dsimp; omega, hrel'⟩, by dsimp; omega⟩
        · simp only [hcond, ↓reduceIte, hxj, hwj, hs9', Aeneas.Std.lift, Aeneas.Std.bind_ok]
        · simp only [hcond, ↓reduceIte, hxj, hwj, hs5', Aeneas.Std.lift, Aeneas.Std.bind_ok]
      · have hnot : ¬ (j < Slice.len x) := by
          show ¬ (j.val < (Slice.len x).val); rw [Slice.len_val]; exact hjlt
        right
        exact ⟨s9, s5, by simp [hnot], by simp [hnot], hrel⟩
    · exact ⟨rfl, hi, hc, hr⟩
  obtain ⟨d9', d5', hl9, hl5, hr'⟩ := hloop d0 d0 0#usize (by change 0 ≤ x.val.length; omega) hd0c hr0
  obtain ⟨r, hrn, hro, cr⟩ := ScalarDot_finish_eq hr'
  simp only [hl9, hl5, hrn, hro, Aeneas.Std.bind_ok]
  exact ⟨trivial, fun r' h => by rw [Result.ok.injEq] at h; subst h; exact cr⟩

/-! ## Section 3: Weights helpers (`powers_f`, `powers_g`, `accum_inactive`, `PointWeightsF5W24`) -/

theorem powers_f_eq_canon (N : Usize) (x : Q) (hx : CanonF x) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f N x =
      AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f N x ∧
    ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f N x = Result.ok r → CanonArrF r := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f
    AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f
  rw [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_ONE]
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f_loop
    AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f_loop
  apply loop_wf_eq_post
    (meas := fun s : Array Q N × Q × Usize => N.val - s.2.2.val)
    (I := fun s => CanonArrF s.1 ∧ CanonF s.2.1 ∧ s.2.2.val ≤ N.val)
    (Post := CanonArrF)
  · rintro ⟨out, p, i⟩ ⟨hout, hp, hile⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_f_loop.body
      AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_f_loop.body
    by_cases hlt : i.val < N.val
    · have hcond : i < N := hlt
      simp only [hcond, ↓reduceIte]
      have hNle : N.val ≤ Usize.max := usize_val_le_max N
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val_of_lt i 1#usize (by change i.val + 1 ≤ Usize.max; omega)
      apply bind_same_post (Array.index_mut_usize out i) (array_index_mut_allP hout i)
      rintro ⟨_, back⟩ ⟨_, hback⟩
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      split_ifs with heqN heq1
      · finish_ok; exact hback p hp
      · finish_ok; exact ⟨⟨hback p hp, hx, by omega⟩, by omega⟩
      · apply bind_eq_post (Quintic_mul_eq_canon p x hp hx); intro x1 hx1
        finish_ok; exact ⟨⟨hback p hp, hx1, by omega⟩, by omega⟩
    · have hnot : ¬ (i < N) := hlt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hout
  · exact ⟨array_repeat_allP N Quintic_ZERO_canon, Quintic_ONE_canon, by change 0 ≤ N.val; omega⟩

theorem powers_g_eq_canon (N : Usize) (x : D) (hx : CanonG x) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g N x =
      AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g N x ∧
    ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g N x = Result.ok r → CanonArrG r := by
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g
    AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g
  rw [eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_core_field_decic_Decic_ONE]
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g_loop
    AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g_loop
  apply loop_wf_eq_post
    (meas := fun s : Array D N × D × Usize => N.val - s.2.2.val)
    (I := fun s => CanonArrG s.1 ∧ CanonG s.2.1 ∧ s.2.2.val ≤ N.val)
    (Post := CanonArrG)
  · rintro ⟨out, p, i⟩ ⟨hout, hp, hile⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.powers_g_loop.body
      AspisV2.aspis_r1_cost_probe.f5w24_weights.powers_g_loop.body
    by_cases hlt : i.val < N.val
    · have hcond : i < N := hlt
      simp only [hcond, ↓reduceIte]
      have hNle : N.val ≤ Usize.max := usize_val_le_max N
      have hi1 : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        usize_add_val_of_lt i 1#usize (by change i.val + 1 ≤ Usize.max; omega)
      apply bind_same_post (Array.index_mut_usize out i) (array_index_mut_allP hout i)
      rintro ⟨_, back⟩ ⟨_, hback⟩
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      split_ifs with heqN heq1
      · finish_ok; exact hback p hp
      · finish_ok; exact ⟨⟨hback p hp, hx, by omega⟩, by omega⟩
      · apply bind_eq_post (Decic_mul_eq_canon p x hp hx); intro x1 hx1
        finish_ok; exact ⟨⟨hback p hp, hx1, by omega⟩, by omega⟩
    · have hnot : ¬ (i < N) := hlt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hout
  · exact ⟨array_repeat_allP N Decic_ZERO_canon, Decic_ONE_canon, by change 0 ≤ N.val; omega⟩

macro "mat4_add_cell" m:term:max r:term:max c:term:max d:term:max hm:term:max hd:term:max m1:ident hm1:ident : tactic =>
  `(tactic| (
    apply bind_same_post (Array.index_usize $m $r) (array_index_allP $hm $r); intro _a _ha;
    apply bind_same_post (Array.index_usize _a $c) (array_index_allP _ha $c); intro _q _hq;
    apply bind_eq_post (Quintic_add_eq_canon _q $d _hq $hd); intro _q1 _hq1;
    apply bind_same_post (Array.index_mut_usize $m $r) (array_index_mut_allP $hm $r);
    rintro ⟨_a1, _back⟩ ⟨_ha1, _hback⟩;
    apply bind_same_post (Array.update _a1 $c _q1) (array_update_allP _ha1 $c _hq1); intro _a2 _ha2;
    try dsimp only;
    generalize _heq : _back _a2 = $m1;
    have $hm1 : CanonMatF $m1 := _heq ▸ _hback _a2 _ha2;
    clear _heq))

macro "mat4_mul_add_cell" m:term:max r:term:max c:term:max u:term:max v:term:max hm:term:max hu:term:max hv:term:max m1:ident hm1:ident : tactic =>
  `(tactic| (
    apply bind_same_post (Array.index_usize $m $r) (array_index_allP $hm $r); intro _a _ha;
    apply bind_same_post (Array.index_usize _a $c) (array_index_allP _ha $c); intro _q _hq;
    apply bind_eq_post (Quintic_mul_eq_canon $u $v $hu $hv); intro _prod _hprod;
    apply bind_eq_post (Quintic_add_eq_canon _q _prod _hq _hprod); intro _q1 _hq1;
    apply bind_same_post (Array.index_mut_usize $m $r) (array_index_mut_allP $hm $r);
    rintro ⟨_a1, _back⟩ ⟨_ha1, _hback⟩;
    apply bind_same_post (Array.update _a1 $c _q1) (array_update_allP _ha1 $c _hq1); intro _a2 _ha2;
    try dsimp only;
    generalize _heq : _back _a2 = $m1;
    have $hm1 : CanonMatF $m1 := _heq ▸ _hback _a2 _ha2;
    clear _heq))

theorem accum_inactive_and_mask_f_loop_eq_canon
    (m : Array (Array Q 4#usize) 4#usize) (point : Array Q 10#usize)
    (eq : Array Q 64#usize) (k4 : Q) (i : Usize)
    (hm : CanonMatF m) (hpt : CanonArrF point) (heq : CanonArrF eq)
    (hk4 : CanonF k4) (hi : i.val ≤ 10) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop m point eq k4 i =
      AspisV2.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop m point eq k4 i ∧
    ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop m point eq k4 i = Result.ok r →
      CanonMatF r := by
  have hmax := usize_max_ge_32
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop
    AspisV2.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop
  apply loop_wf_eq_post
    (meas := fun s : Array (Array Q 4#usize) 4#usize × Usize => 10 - s.2.val)
    (I := fun s => CanonMatF s.1 ∧ s.2.val ≤ 10)
    (Post := CanonMatF)
  · rintro ⟨m, j⟩ ⟨hmj, hjle⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop.body
      AspisV2.aspis_r1_cost_probe.f5w24_weights.accum_inactive_and_mask_f_loop.body
    by_cases hlt : j.val < 10
    · have hcond : j < 10#usize := hlt
      simp only [hcond, ↓reduceIte]
      have hj1 : (Std.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
        usize_add_val_of_lt j 1#usize (by change j.val + 1 ≤ Usize.max; omega)
      apply bind_same_post (Array.index_usize point j) (array_index_allP hpt j); intro x hx
      apply bind_eq_post (Quintic_square_eq_canon x hx); intro x2 hx2
      apply bind_eq_post (Quintic_square_eq_canon x2 hx2); intro x4 hx4
      apply bind_eq_post (Quintic_square_eq_canon x4 hx4); intro x8 hx8
      apply bind_eq_post (Quintic_mul_eq_canon x4 x8 hx4 hx8); intro x12 hx12
      apply bind_same_triv _; intro slot
      apply bind_same_post (Array.index_usize eq slot) (array_index_allP heq slot); intro q hq
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      apply bind_same_post (Array.index_usize eq _) (array_index_allP heq _); intro q1 hq1
      apply bind_eq_post (Quintic_mul_eq_canon x12 x2 hx12 hx2); intro q2 hq2
      apply bind_eq_post (Quintic_mul_eq_canon q1 q2 hq1 hq2); intro q3 hq3
      apply bind_eq_post (Quintic_add_eq_canon q q3 hq hq3); intro q4 hq4
      apply bind_eq_post (Quintic_mul_eq_canon q4 k4 hq4 hk4); intro p0 hp0
      apply bind_eq_post (Quintic_mul_eq_canon p0 x hp0 hx); intro p1 hp1
      apply bind_eq_post (Quintic_mul_eq_canon p1 x hp1 hx); intro p2 hp2
      apply bind_eq_post (Quintic_mul_eq_canon p2 x hp2 hx); intro p3 hp3
      mat4_add_cell m 0#usize 0#usize p0 hmj hp0 m1 hm1
      mat4_add_cell m1 1#usize 0#usize p1 hm1 hp1 m2 hm2
      mat4_add_cell m2 2#usize 0#usize p2 hm2 hp2 m3 hm3
      mat4_add_cell m3 3#usize 0#usize p3 hm3 hp3 m4 hm4
      mat4_mul_add_cell m4 0#usize 1#usize p0 x4 hm4 hp0 hx4 m5 hm5
      mat4_mul_add_cell m5 1#usize 1#usize p1 x4 hm5 hp1 hx4 m6 hm6
      mat4_mul_add_cell m6 2#usize 1#usize p2 x4 hm6 hp2 hx4 m7 hm7
      mat4_mul_add_cell m7 3#usize 1#usize p3 x4 hm7 hp3 hx4 m8 hm8
      mat4_mul_add_cell m8 0#usize 2#usize p0 x8 hm8 hp0 hx8 m9 hm9
      mat4_mul_add_cell m9 1#usize 2#usize p1 x8 hm9 hp1 hx8 m10 hm10
      mat4_mul_add_cell m10 2#usize 2#usize p2 x8 hm10 hp2 hx8 m11 hm11
      mat4_mul_add_cell m11 3#usize 2#usize p3 x8 hm11 hp3 hx8 m12 hm12
      mat4_mul_add_cell m12 0#usize 3#usize p0 x12 hm12 hp0 hx12 m13 hm13
      apply bind_same_post (Array.index_usize m13 1#usize) (array_index_allP hm13 1#usize); intro a39 ha39
      apply bind_same_post (Array.index_usize a39 3#usize) (array_index_allP ha39 3#usize); intro q40 hq40
      apply bind_eq_post (Quintic_mul_eq_canon p1 x12 hp1 hx12); intro q41 hq41
      apply bind_eq_post (Quintic_add_eq_canon q40 q41 hq40 hq41); intro q42 hq42
      apply bind_same_post (Array.index_mut_usize m13 1#usize) (array_index_mut_allP hm13 1#usize)
      rintro ⟨a40, back13⟩ ⟨ha40, hback13⟩
      apply bind_same_post (Array.update a40 3#usize q42) (array_update_allP ha40 3#usize hq42); intro a41 ha41
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      finish_ok; exact ⟨⟨hback13 a41 ha41, by omega⟩, by omega⟩
    · have hnot : ¬ (j < 10#usize) := hlt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hmj
  · exact ⟨hm, hi⟩

theorem successor_point_f_eq_canon (point : Array Q 10#usize) (hpt : CanonArrF point) :
    AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f point =
      AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f point ∧
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f point = Result.ok r →
      CanonArrF r := by
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f
    AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f
  rw [eq_aspis_core_field_quintic_Quintic_ONE]
  unfold AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop
    AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop
  apply loop_wf_eq_post
    (meas := fun s : Array Q 10#usize × Q × Usize => s.2.2.val)
    (I := fun s => CanonArrF s.1 ∧ CanonF s.2.1 ∧ s.2.2.val ≤ 10)
    (Post := CanonArrF)
  · rintro ⟨succ, carry, coord⟩ ⟨hsucc, hcarry, hle⟩
    dsimp only at hsucc hcarry hle
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body
      AspisV2.aspis_statement.pool_v1.f5_poseidon.successor_point_f_loop.body
    by_cases hgt : coord.val > 0
    · have hcond : coord > 0#usize := hgt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hc1 : (Std.Usize.wrapping_sub coord 1#usize).val = coord.val - 1 :=
        usize_sub_val_of_le coord 1#usize (by change 1 ≤ coord.val; omega)
      apply bind_same_post (Array.index_usize point _) (array_index_allP hpt _); intro bit hbit
      apply bind_eq_post (Quintic_mul_eq_canon bit carry hbit hcarry); intro bc hbc
      apply bind_eq_post (Quintic_add_eq_canon bit carry hbit hcarry); intro q hq
      apply bind_eq_post (Quintic_add_eq_canon bc bc hbc hbc); intro q1 hq1
      apply bind_eq_post (Quintic_sub_eq_canon q q1 hq hq1); intro q2 hq2
      apply bind_same_post (Array.update succ _ q2) (array_update_allP hsucc _ hq2); intro a ha
      finish_ok; exact ⟨⟨ha, hbc, by omega⟩, by omega⟩
    · have hnot : ¬ (coord > 0#usize) := hgt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hsucc
  · exact ⟨hpt, Quintic_ONE_canon, by dsimp; decide⟩

theorem xor12_point_f_canon (point : Array Q 10#usize) (hpt : CanonArrF point) :
    ∀ r, AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.xor12_point_f point = Result.ok r →
      CanonArrF r := by
  intro r hr
  have hmain : AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.xor12_point_f point =
      AspisV2.aspis_statement.pool_v1.f5_poseidon.xor12_point_f point ∧
      ∀ r', AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.xor12_point_f point = Result.ok r' →
        CanonArrF r' := by
    unfold AspisV2Pin8.aspis_statement.pool_v1.f5_poseidon.xor12_point_f
      AspisV2.aspis_statement.pool_v1.f5_poseidon.xor12_point_f
    rw [eq_aspis_core_field_quintic_Quintic_ONE]
    apply bind_same_post (Array.index_usize point 7#usize) (array_index_allP hpt 7#usize); intro q hq
    apply bind_eq_post (Quintic_sub_eq_canon _ q Quintic_ONE_canon hq); intro q1 hq1
    apply bind_same_post (Array.update point 7#usize q1) (array_update_allP hpt 7#usize hq1); intro pt1 hpt1
    apply bind_same_post (Array.index_usize pt1 6#usize) (array_index_allP hpt1 6#usize); intro q2 hq2
    apply bind_eq_post (Quintic_sub_eq_canon _ q2 Quintic_ONE_canon hq2); intro q3 hq3
    exact ⟨rfl, array_update_allP hpt1 6#usize hq3⟩
  exact hmain.2 r hr

/-- Canonicality invariant for `PointWeightsF5W24`: `wide_factors` has all 60 entries canonical
    and all 3 points in `points` have 10 canonical coordinates. -/
def CanonPointWeights (pw : AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24) : Prop :=
  pw.wide_factors.val.length = 60 ∧ AllP CanonF pw.wide_factors.val ∧
  AllP (fun pt => CanonArrF pt) pw.points.val

theorem PointWeightsF5W24_new_eq_canon
    (alpha : Array Q 10#usize) (z : Array QCP 3#usize)
    (ha : CanonArrF alpha) (hz : AllP CanonQCP z.val) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new alpha z =
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new alpha z ∧
    ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new alpha z =
        Result.ok (core.result.Result.Ok r) →
      CanonPointWeights r := by
  have hmax := usize_max_ge_32
  have hinner : ∀ (base : Usize) (wf : alloc.vec.Vec Q) (x : Q) (d : Usize),
      base.val ≤ 40 → wf.val.length = 60 → CanonF x → 1 ≤ d.val → d.val ≤ 5 →
      (∀ idx < base.val + 4 * d.val, ∀ q, wf.val[idx]? = some q → CanonF q) →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 wf base x d =
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 wf base x d ∧
      ∀ wf', AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0 wf base x d = Result.ok wf' →
        wf'.val.length = 60 ∧ ∀ idx < base.val + 20, ∀ q, wf'.val[idx]? = some q → CanonF q := by
    intro base wf x d hbase hlen hx hd1 hd5 hcov
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0
    apply loop_wf_eq_post
      (meas := fun s : alloc.vec.Vec Q × Q × Usize => 5 - s.2.2.val)
      (I := fun s => s.1.val.length = 60 ∧ CanonF s.2.1 ∧ 1 ≤ s.2.2.val ∧ s.2.2.val ≤ 5 ∧
        ∀ idx < base.val + 4 * s.2.2.val, ∀ q, s.1.val[idx]? = some q → CanonF q)
      (Post := fun wf' : alloc.vec.Vec Q => wf'.val.length = 60 ∧ ∀ idx < base.val + 20, ∀ q, wf'.val[idx]? = some q → CanonF q)
    · rintro ⟨w, xc, dc⟩ ⟨hwl, hxc, hdc1, hdc5, hwc⟩
      dsimp only at hwl hxc hdc1 hdc5 hwc
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0_loop0.body
      rw [eq_aspis_core_field_quintic_Quintic_ONE]
      by_cases hlt : dc.val < 5
      · have hcond : dc < 5#usize := hlt
        simp only [hcond, ↓reduceIte]
        have h4d : (Std.Usize.wrapping_mul 4#usize dc).val = 4 * dc.val :=
          usize_mul_val_of_lt 4#usize dc (by change 4 * dc.val ≤ Usize.max; omega)
        let off := Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize dc)
        have hoff : off.val = base.val + 4 * dc.val := by
          dsimp only [off]; rw [usize_add_val_of_lt base (Std.Usize.wrapping_mul 4#usize dc) (by rw [h4d]; omega), h4d]
        have hoff1 : (Std.Usize.wrapping_add off 1#usize).val = base.val + 4 * dc.val + 1 := by
          rw [usize_add_val_of_lt off 1#usize (by change off.val + 1 ≤ Usize.max; omega), hoff]; rfl
        have hoff2 : (Std.Usize.wrapping_add off 2#usize).val = base.val + 4 * dc.val + 2 := by
          rw [usize_add_val_of_lt off 2#usize (by change off.val + 2 ≤ Usize.max; omega), hoff]; rfl
        have hoff3 : (Std.Usize.wrapping_add off 3#usize).val = base.val + 4 * dc.val + 3 := by
          rw [usize_add_val_of_lt off 3#usize (by change off.val + 3 ≤ Usize.max; omega), hoff]; rfl
        have hd1' : (Std.Usize.wrapping_add dc 1#usize).val = dc.val + 1 :=
          usize_add_val_of_lt dc 1#usize (by change dc.val + 1 ≤ Usize.max; omega)
        apply bind_eq_post (double_x_f_eq_canon xc hxc); intro y hy
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_same_post _ (fun p hp => vec_index_mut_set hp); rintro ⟨_, b0⟩ ⟨_, _, hb0⟩
        apply bind_same_post _ (fun p hp => vec_index_mut_set hp); rintro ⟨_, b1⟩ ⟨_, _, hb1⟩
        apply bind_same_post _ (fun p hp => vec_index_mut_set hp); rintro ⟨_, b2⟩ ⟨_, _, hb2⟩
        apply bind_eq_post (Quintic_mul_eq_canon xc y hxc hy); intro q hq
        apply bind_same_post _ (fun p hp => vec_index_mut_set hp); rintro ⟨_, b3⟩ ⟨_, _, hb3⟩
        apply bind_eq_post (double_x_f_eq_canon y hy); intro x1 hx1
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok
        refine ⟨⟨?_, hx1, by omega, by omega, ?_⟩, by omega⟩
        · rw [hb3, hb2, hb1, hb0]; simp [hwl]
        · intro idx hidx r hr
          rw [hb3, hb2, hb1, hb0] at hr
          dsimp only [off] at hoff hoff1 hoff2 hoff3
          have hidx_eq : idx = (Std.Usize.wrapping_add (Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize dc)) 3#usize).val ∨
              idx = (Std.Usize.wrapping_add (Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize dc)) 2#usize).val ∨
              idx = (Std.Usize.wrapping_add (Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize dc)) 1#usize).val ∨
              idx = (Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize dc)).val ∨ idx < base.val + 4 * dc.val := by omega
          rcases hidx_eq with h3 | h2 | h1 | h0 | hlt0
          · subst h3; rw [List.getElem?_set_self (by simp only [List.length_set, hwl]; omega)] at hr; cases hr; exact hq
          · subst h2
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp only [List.length_set, hwl]; omega)] at hr
            cases hr; exact hy
          · subst h1
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by simp only [List.length_set, hwl]; omega)] at hr
            cases hr; exact hxc
          · subst h0
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp only [List.length_set, hwl]; omega)] at hr
            cases hr; exact Quintic_ONE_canon
          · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hr
            exact hwc idx hlt0 r hr
      · have hnot : ¬ (dc < 5#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact ⟨hwl, fun idx hidx => hwc idx (by omega)⟩
    · exact ⟨hlen, hx, hd1, hd5, hcov⟩
  have houter : ∀ (wf : alloc.vec.Vec Q) (k : Usize),
      wf.val.length = 60 → k.val ≤ 3 →
      (∀ idx < 20 * k.val, ∀ q, wf.val[idx]? = some q → CanonF q) →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0 z wf k =
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0 z wf k ∧
      ∀ wf', AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0 z wf k = Result.ok wf' →
        wf'.val.length = 60 ∧ AllP CanonF wf'.val := by
    intro wf k hlen hk hcov
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0
    apply loop_wf_eq_post
      (meas := fun s : alloc.vec.Vec Q × Usize => 3 - s.2.val)
      (I := fun s => s.1.val.length = 60 ∧ s.2.val ≤ 3 ∧
        ∀ idx < 20 * s.2.val, ∀ q, s.1.val[idx]? = some q → CanonF q)
      (Post := fun wf' : alloc.vec.Vec Q => wf'.val.length = 60 ∧ AllP CanonF wf'.val)
    · rintro ⟨w, kc⟩ ⟨hwl, hkcle, hwc⟩
      dsimp only at hwl hkcle hwc
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0.body
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new_loop0.body
      rw [eq_aspis_core_field_quintic_Quintic_ONE]
      by_cases hlt : kc.val < 3
      · have hcond : kc < 3#usize := hlt
        simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        let base := Std.Usize.wrapping_mul 20#usize kc
        have hbase : base.val = 20 * kc.val :=
          usize_mul_val_of_lt 20#usize kc (by change 20 * kc.val ≤ Usize.max; omega)
        have hb1v : (Std.Usize.wrapping_add base 1#usize).val = 20 * kc.val + 1 := by
          rw [usize_add_val_of_lt base 1#usize (by change base.val + 1 ≤ Usize.max; omega), hbase]; rfl
        have hb2v : (Std.Usize.wrapping_add base 2#usize).val = 20 * kc.val + 2 := by
          rw [usize_add_val_of_lt base 2#usize (by change base.val + 2 ≤ Usize.max; omega), hbase]; rfl
        have hb3v : (Std.Usize.wrapping_add base 3#usize).val = 20 * kc.val + 3 := by
          rw [usize_add_val_of_lt base 3#usize (by change base.val + 3 ≤ Usize.max; omega), hbase]; rfl
        have hk1 : (Std.Usize.wrapping_add kc 1#usize).val = kc.val + 1 :=
          usize_add_val_of_lt kc 1#usize (by change kc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post _ (fun p hp => vec_index_mut_set hp); rintro ⟨_, b0⟩ ⟨_, _, hb0⟩
        apply bind_same_post (Array.index_usize z kc) (array_index_allP hz kc); intro qcp hqcp
        apply bind_same_post _ (fun p hp => vec_index_mut_set hp); rintro ⟨_, b1⟩ ⟨_, _, hb1⟩
        apply bind_same_post _ (fun p hp => vec_index_mut_set hp); rintro ⟨_, b2⟩ ⟨_, _, hb2⟩
        apply bind_eq_post (Quintic_mul_eq_canon qcp.x qcp.y hqcp.1 hqcp.2); intro q hq
        apply bind_same_post _ (fun p hp => vec_index_mut_set hp); rintro ⟨_, b3⟩ ⟨_, _, hb3⟩
        apply bind_eq_post (double_x_f_eq_canon qcp.x hqcp.1); intro x hx
        have hw4_len : (b3 q).val.length = 60 := by rw [hb3, hb2, hb1, hb0]; simp [hwl]
        have hw4_cov : ∀ idx < base.val + 4 * (1#usize).val, ∀ r, (b3 q).val[idx]? = some r → CanonF r := by
          intro idx hidx r hr
          rw [hb3, hb2, hb1, hb0] at hr
          dsimp only [base] at hbase hb1v hb2v hb3v hidx
          have hcases : idx = (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 20#usize kc) 3#usize).val ∨
              idx = (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 20#usize kc) 2#usize).val ∨
              idx = (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 20#usize kc) 1#usize).val ∨
              idx = (Std.Usize.wrapping_mul 20#usize kc).val ∨ idx < 20 * kc.val := by
            change idx < (Std.Usize.wrapping_mul 20#usize kc).val + 4 * 1 at hidx; omega
          rcases hcases with h3 | h2 | h1 | h0 | hlt0
          · subst h3; rw [List.getElem?_set_self (by simp only [List.length_set, hwl]; omega)] at hr; cases hr; exact hq
          · subst h2
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp only [List.length_set, hwl]; omega)] at hr
            cases hr; exact hqcp.1
          · subst h1
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by simp only [List.length_set, hwl]; omega)] at hr
            cases hr; exact hqcp.2
          · subst h0
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp only [List.length_set, hwl]; omega)] at hr
            cases hr; exact Quintic_ONE_canon
          · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
              List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)] at hr
            exact hwc idx hlt0 r hr
        apply bind_eq_post (hinner base (b3 q) x 1#usize (by omega) hw4_len hx (by decide) (by decide) hw4_cov)
        rintro wf5 ⟨hwf5l, hwf5c⟩
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨hwf5l, by omega, fun idx hidx => hwf5c idx (by omega)⟩, by omega⟩
      · have hnot : ¬ (kc < 3#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact ⟨hwl, allP_of_prefix (fun idx hidx => hwc idx (by omega))⟩
    · exact ⟨hlen, hk, hcov⟩
  have hfilled_len : ∀ res,
      AspisV2.aspis_core.r0.heap.filled
        AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy 60#usize
        AspisV2.aspis_core.field.quintic.Quintic.ZERO = Result.ok (core.result.Result.Ok res) →
      res.val.length = 60 := by
    intro res hres
    unfold AspisV2.aspis_core.r0.heap.filled at hres
    cases htr : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global (alloc.vec.Vec.new Q) 60#usize with
    | vis e k => rw [htr] at hres; simp only [Aeneas.Std.bind_vis] at hres; exact False.elim (result_vis_ne_ok hres)
    | div => rw [htr] at hres; simp only [Aeneas.Std.bind_div] at hres; exact False.elim (result_div_ne_ok hres)
    | ret p =>
      rcases p with ⟨r0, out0⟩
      simp only [htr, Aeneas.Std.bind_ok] at hres
      cases r0 with
      | Err e =>
        simp [core.result.Result.map_err,
          AspisV2.aspis_core.r0.heap.filled.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorError.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at hres
      | Ok u =>
        simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch] at hres
        unfold alloc.vec.Vec.resize at hres
        by_cases hlt : (60#usize).val < out0.length
        · simp only [hlt, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at hres
          subst hres
          simp [alloc.vec.Vec.from_val, List.resize]; omega
        · have hcl : AspisV2.aspis_core.field.quintic.Quintic.Insts.CoreCloneClone.clone
              AspisV2.aspis_core.field.quintic.Quintic.ZERO = Result.ok AspisV2.aspis_core.field.quintic.Quintic.ZERO := rfl
          simp [hlt, hcl] at hres
          subst hres
          simp [alloc.vec.Vec.from_val, List.resize]; omega
  suffices hmain :
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new alpha z =
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new alpha z ∧
      ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new alpha z = Result.ok r →
        match r with | .Ok pw => CanonPointWeights pw | .Err _ => True by
    exact ⟨hmain.1, fun r hr => hmain.2 (.Ok r) hr⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new
    AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new
  rw [eq_aspis_core_r0_heap_filled,
    eq_aspis_core_field_quintic_Quintic_Insts_CoreMarkerCopy,
    eq_aspis_core_field_quintic_Quintic_ZERO,
    eq_aspis_r1_cost_probe_f5w24_weights_PointWeightsF5W24_new_closure_Insts_CoreOpsFunctionFnOnceTupleErrorError,
    eq_aspis_statement_pool_v1_f5_poseidon_xor12_point_f]
  apply bind_same_post _
    (P := fun r => match r with | .Ok v => v.val.length = 60 | .Err _ => True)
    (fun r hr => by cases r with | Ok v => exact hfilled_len v hr | Err _ => trivial)
  intro r hr
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.new.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok val =>
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    apply bind_eq_post (houter val 0#usize hr (by decide) (fun _ h => by change _ < 20 * 0 at h; omega))
    rintro wf ⟨hwfl, hwfc⟩
    apply bind_eq_post (successor_point_f_eq_canon alpha ha); intro a ha1
    apply bind_same_post (AspisV2.aspis_statement.pool_v1.f5_poseidon.xor12_point_f alpha)
      (fun a1 ha1' => xor12_point_f_canon alpha ha a1 (by rw [eq_aspis_statement_pool_v1_f5_poseidon_xor12_point_f]; exact ha1'))
    intro a1 ha1'
    finish_ok
    refine ⟨hwfl, hwfc, array_make_allP 3#usize [alpha, a, a1] (hl := rfl) ?_⟩
    intro pt hpt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    rcases hpt with rfl | rfl | rfl <;> assumption

private theorem vec_index_lt_canon {v : alloc.vec.Vec Q}
    (hv : ∀ j < 60, ∀ q, v.val[j]? = some q → CanonF q) (i : Usize) (hi : i.val < 60) :
    ∀ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Q) v i = Result.ok x → CanonF x := by
  intro x hx
  rw [alloc.vec.Vec.index_slice_index] at hx
  unfold alloc.vec.Vec.index_usize at hx
  cases h : v.val[i.val]? with
  | none => simp [h] at hx
  | some y =>
    simp [h] at hx
    subst hx
    exact hv i.val hi y h

theorem PointWeightsF5W24_at_table_g_loop0_eq_canon
    (v : alloc.vec.Vec Q) (digits : Array (Array Q 4#usize) 3#usize)
    (kpow : Array Q 8#usize) (m : Array (Array Q 4#usize) 4#usize) (k : Usize)
    (hv : ∀ j < 60, ∀ q, v.val[j]? = some q → CanonF q) (hdig : AllP (fun r => CanonArrF r) digits.val)
    (hkpow : CanonArrF kpow) (hm : CanonMatF m) (hk : k.val ≤ 3) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0 v digits kpow m k =
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0 v digits kpow m k ∧
    ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0 v digits kpow m k = Result.ok r →
      CanonMatF r := by
  have hmax := usize_max_ge_32
  have hloop00 : ∀ (base : Usize) (prod_f : Q) (d : Usize),
      base.val ≤ 40 → CanonF prod_f → d.val ≤ 3 →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0 v digits base prod_f d =
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0 v digits base prod_f d ∧
      ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0 v digits base prod_f d = Result.ok r →
        CanonF r := by
    intro base prod_f d hbase hpf hd
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0
    apply loop_wf_eq_post
      (meas := fun s : Q × Usize => 3 - s.2.val)
      (I := fun s => CanonF s.1 ∧ s.2.val ≤ 3)
      (Post := CanonF)
    · rintro ⟨pf, dc⟩ ⟨hpf', hdc⟩
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop0.body
      by_cases hlt : dc.val < 3
      · have hcond : dc < 3#usize := hlt
        simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        have hd1 : (Std.Usize.wrapping_add dc 1#usize).val = dc.val + 1 :=
          usize_add_val_of_lt dc 1#usize (by change dc.val + 1 ≤ Usize.max; omega)
        have hi_v : (Std.Usize.wrapping_add dc 2#usize).val = dc.val + 2 :=
          usize_add_val_of_lt dc 2#usize (by change dc.val + 2 ≤ Usize.max; omega)
        have hi1_v : (Std.Usize.wrapping_mul 4#usize (Std.Usize.wrapping_add dc 2#usize)).val = 4 * (dc.val + 2) := by
          rw [usize_mul_val_of_lt _ _ (by rw [hi_v]; change 4 * (dc.val + 2) ≤ Usize.max; omega), hi_v]; rfl
        have hoff_v : (Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize (Std.Usize.wrapping_add dc 2#usize))).val =
            base.val + 4 * (dc.val + 2) := by
          rw [usize_add_val_of_lt _ _ (by rw [hi1_v]; omega), hi1_v]
        have hidx1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize (Std.Usize.wrapping_add dc 2#usize))) 1#usize).val < 60 := by
          rw [usize_add_val_of_lt _ _ (by rw [hoff_v]; change base.val + 4 * (dc.val + 2) + 1 ≤ Usize.max; omega), hoff_v]; change base.val + 4 * (dc.val + 2) + 1 < 60; omega
        have hidx2 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize (Std.Usize.wrapping_add dc 2#usize))) 2#usize).val < 60 := by
          rw [usize_add_val_of_lt _ _ (by rw [hoff_v]; change base.val + 4 * (dc.val + 2) + 2 ≤ Usize.max; omega), hoff_v]; change base.val + 4 * (dc.val + 2) + 2 < 60; omega
        have hidx3 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add base (Std.Usize.wrapping_mul 4#usize (Std.Usize.wrapping_add dc 2#usize))) 3#usize).val < 60 := by
          rw [usize_add_val_of_lt _ _ (by rw [hoff_v]; change base.val + 4 * (dc.val + 2) + 3 ≤ Usize.max; omega), hoff_v]; change base.val + 4 * (dc.val + 2) + 3 < 60; omega
        obtain ⟨dd0, hdd0n, hdd0o, hr0⟩ := DenseDot_new_rel
        simp only [hdd0n, hdd0o, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_same_post (Array.index_usize digits dc) (array_index_allP hdig dc); intro a ha
        apply bind_same_post (Array.index_usize a 1#usize) (array_index_allP ha 1#usize); intro q hq
        apply bind_same_post _ (vec_index_lt_canon hv _ hidx1); intro q1 hq1
        obtain ⟨dd1n, dd1o, hdd1n, hdd1o, hr1⟩ := DenseDot_push_rel (by decide) hr0 hq hq1
        simp only [hdd1n, hdd1o, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_same_post (Array.index_usize a 2#usize) (array_index_allP ha 2#usize); intro q2 hq2
        apply bind_same_post _ (vec_index_lt_canon hv _ hidx2); intro q3 hq3
        obtain ⟨dd2n, dd2o, hdd2n, hdd2o, hr2⟩ := DenseDot_push_rel (by decide) hr1 hq2 hq3
        simp only [hdd2n, hdd2o, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_same_post (Array.index_usize a 3#usize) (array_index_allP ha 3#usize); intro q4 hq4
        apply bind_same_post _ (vec_index_lt_canon hv _ hidx3); intro q5 hq5
        obtain ⟨dd3n, dd3o, hdd3n, hdd3o, hr3⟩ := DenseDot_push_rel (by decide) hr2 hq4 hq5
        simp only [hdd3n, hdd3o, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_same_post (Array.index_usize a 0#usize) (array_index_allP ha 0#usize); intro q6 hq6
        obtain ⟨q7, hq7n, hq7o, cq7⟩ := DenseDot_finish_eq hr3
        simp only [hq7n, hq7o, Aeneas.Std.bind_ok]
        apply bind_eq_post (Quintic_add_eq_canon q6 q7 hq6 cq7); intro dot hdot
        split_ifs with hd0
        · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
          finish_ok; exact ⟨⟨hdot, by omega⟩, by omega⟩
        · apply bind_eq_post (Quintic_mul_eq_canon pf dot hpf' hdot); intro pf1 hpf1
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
          finish_ok; exact ⟨⟨hpf1, by omega⟩, by omega⟩
      · have hnot : ¬ (dc < 3#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hpf'
    · exact ⟨hpf, hd⟩
  have hloop01 : ∀ (u1 u2 u3 : Q) (sv : Array Q 4#usize) (mc : Array (Array Q 4#usize) 4#usize) (v0 : Usize),
      CanonF u1 → CanonF u2 → CanonF u3 → CanonArrF sv → CanonMatF mc → v0.val ≤ 4 →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1 mc u1 u2 u3 sv v0 =
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1 mc u1 u2 u3 sv v0 ∧
      ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1 mc u1 u2 u3 sv v0 = Result.ok r →
        CanonMatF r := by
    intro u1 u2 u3 sv mc v0 hu1 hu2 hu3 hsv hmc hv0
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1
    apply loop_wf_eq_post
      (meas := fun s : Array (Array Q 4#usize) 4#usize × Usize => 4 - s.2.val)
      (I := fun s => CanonMatF s.1 ∧ s.2.val ≤ 4)
      (Post := CanonMatF)
    · rintro ⟨m0, vc⟩ ⟨hm0, hvc⟩
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0_loop1.body
      by_cases hlt : vc.val < 4
      · have hcond : vc < 4#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hv1 : (Std.Usize.wrapping_add vc 1#usize).val = vc.val + 1 :=
          usize_add_val_of_lt vc 1#usize (by change vc.val + 1 ≤ Usize.max; omega)
        apply bind_same_post (Array.index_usize sv vc) (array_index_allP hsv vc); intro t ht
        mat4_add_cell m0 0#usize vc t hm0 ht m1 hm1
        mat4_mul_add_cell m1 1#usize vc u1 t hm1 hu1 ht m2 hm2
        mat4_mul_add_cell m2 2#usize vc u2 t hm2 hu2 ht m3 hm3
        apply bind_same_post (Array.index_usize m3 3#usize) (array_index_allP hm3 3#usize); intro a9 ha9
        apply bind_same_post (Array.index_usize a9 vc) (array_index_allP ha9 vc); intro q8 hq8
        apply bind_eq_post (Quintic_mul_eq_canon u3 t hu3 ht); intro q9 hq9
        apply bind_eq_post (Quintic_add_eq_canon q8 q9 hq8 hq9); intro q10 hq10
        apply bind_same_post (Array.index_mut_usize m3 3#usize) (array_index_mut_allP hm3 3#usize)
        rintro ⟨a10, back3⟩ ⟨ha10, hback3⟩
        apply bind_same_post (Array.update a10 vc q10) (array_update_allP ha10 vc hq10); intro a11 ha11
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨hback3 a11 ha11, by omega⟩, by omega⟩
      · have hnot : ¬ (vc < 4#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact hm0
    · exact ⟨hmc, hv0⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0
    AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0
  apply loop_wf_eq_post
    (meas := fun s : Array (Array Q 4#usize) 4#usize × Usize => 3 - s.2.val)
    (I := fun s => CanonMatF s.1 ∧ s.2.val ≤ 3)
    (Post := CanonMatF)
  · rintro ⟨mc, kc⟩ ⟨hmc, hkc⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop0.body
    rw [eq_aspis_core_field_quintic_Quintic_ONE]
    by_cases hlt : kc.val < 3
    · have hcond : kc < 3#usize := hlt
      simp only [hcond, ↓reduceIte, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      have hk1 : (Std.Usize.wrapping_add kc 1#usize).val = kc.val + 1 :=
        usize_add_val_of_lt kc 1#usize (by change kc.val + 1 ≤ Usize.max; omega)
      have hbase_v : (Std.Usize.wrapping_mul 20#usize kc).val = 20 * kc.val := by
        rw [usize_mul_val_of_lt _ _ (by change 20 * kc.val ≤ Usize.max; omega)]; rfl
      have hbase_le : (Std.Usize.wrapping_mul 20#usize kc).val ≤ 40 := by omega
      have hb_lt (c : Usize) (hc : c.val < 20) :
          (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 20#usize kc) c).val < 60 := by
        rw [usize_add_val_of_lt _ _ (by rw [hbase_v]; omega), hbase_v]; omega
      apply bind_eq_post (hloop00 _ _ 0#usize hbase_le Quintic_ONE_canon (by decide)); intro pf hpf
      apply bind_same_post (Array.index_usize kpow _) (array_index_allP hkpow _); intro q hq
      apply bind_eq_post (Quintic_mul_eq_canon pf q hpf hq); intro sc hsc
      apply bind_same_post _ (vec_index_lt_canon hv _ (hb_lt 1#usize (by decide))); intro u1 hu1
      apply bind_same_post _ (vec_index_lt_canon hv _ (hb_lt 2#usize (by decide))); intro u2 hu2
      apply bind_same_post _ (vec_index_lt_canon hv _ (hb_lt 3#usize (by decide))); intro u3 hu3
      apply bind_same_post _ (vec_index_lt_canon hv _ (hb_lt 5#usize (by decide))); intro q1 hq1
      apply bind_eq_post (Quintic_mul_eq_canon sc q1 hsc hq1); intro q2 hq2
      apply bind_same_post _ (vec_index_lt_canon hv _ (hb_lt 6#usize (by decide))); intro q3 hq3
      apply bind_eq_post (Quintic_mul_eq_canon sc q3 hsc hq3); intro q4 hq4
      apply bind_same_post _ (vec_index_lt_canon hv _ (hb_lt 7#usize (by decide))); intro q5 hq5
      apply bind_eq_post (Quintic_mul_eq_canon sc q5 hsc hq5); intro q6 hq6
      have hsv : CanonArrF (Array.make 4#usize [sc, q2, q4, q6]) := by
        apply array_make_allP
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      apply bind_eq_post (hloop01 u1 u2 u3 _ mc 0#usize hu1 hu2 hu3 hsv hmc (by decide)); intro m1 hm1
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      finish_ok; exact ⟨⟨hm1, by omega⟩, by omega⟩
    · have hnot : ¬ (kc < 3#usize) := hlt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hmc
  · exact ⟨hm, hk⟩

theorem PointWeightsF5W24_at_table_g_loop1_eq_canon
    (m : Array (Array Q 4#usize) 4#usize) (a1 a2 a3 : D)
    (r_row : Array D 4#usize) (v : Usize)
    (hm : CanonMatF m) (ha1 : CanonG a1) (ha2 : CanonG a2) (ha3 : CanonG a3)
    (hr : CanonArrG r_row) (hv : v.val ≤ 4) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1 m a1 a2 a3 r_row v =
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1 m a1 a2 a3 r_row v ∧
    ∀ r, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1 m a1 a2 a3 r_row v = Result.ok r →
      CanonArrG r := by
  have hmax := usize_max_ge_32
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1
    AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1
  apply loop_wf_eq_post
    (meas := fun s : Array D 4#usize × Usize => 4 - s.2.val)
    (I := fun s => CanonArrG s.1 ∧ s.2.val ≤ 4)
    (Post := CanonArrG)
  · rintro ⟨rr, vc⟩ ⟨hrr, hvc⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop1.body
    by_cases hlt : vc.val < 4
    · have hcond : vc < 4#usize := hlt
      simp only [hcond, ↓reduceIte]
      have hv1 : (Std.Usize.wrapping_add vc 1#usize).val = vc.val + 1 :=
        usize_add_val_of_lt vc 1#usize (by change vc.val + 1 ≤ Usize.max; omega)
      obtain ⟨dg0, hdg0n, hdg0o, hr0⟩ := DenseDotGF_new_rel
      simp only [hdg0n, hdg0o, Aeneas.Std.bind_ok]
      apply bind_same_post (Array.index_usize m 1#usize) (array_index_allP hm 1#usize); intro row1 hrow1
      apply bind_same_post (Array.index_usize row1 vc) (array_index_allP hrow1 vc); intro q hq
      obtain ⟨dg1n, dg1o, hdg1n, hdg1o, hr1⟩ := DenseDotGF_push_rel (by decide) hr0 ha1 hq
      simp only [hdg1n, hdg1o, Aeneas.Std.bind_ok]
      apply bind_same_post (Array.index_usize m 2#usize) (array_index_allP hm 2#usize); intro row2 hrow2
      apply bind_same_post (Array.index_usize row2 vc) (array_index_allP hrow2 vc); intro q1 hq1
      obtain ⟨dg2n, dg2o, hdg2n, hdg2o, hr2⟩ := DenseDotGF_push_rel (by decide) hr1 ha2 hq1
      simp only [hdg2n, hdg2o, Aeneas.Std.bind_ok]
      apply bind_same_post (Array.index_usize m 3#usize) (array_index_allP hm 3#usize); intro row3 hrow3
      apply bind_same_post (Array.index_usize row3 vc) (array_index_allP hrow3 vc); intro q2 hq2
      obtain ⟨dg3n, dg3o, hdg3n, hdg3o, hr3⟩ := DenseDotGF_push_rel (by decide) hr2 ha3 hq2
      simp only [hdg3n, hdg3o, Aeneas.Std.bind_ok]
      obtain ⟨d, hdn, hdo, cd⟩ := DenseDotGF_finish_eq hr3
      simp only [hdn, hdo, Aeneas.Std.bind_ok]
      apply bind_same_post (Array.index_usize m 0#usize) (array_index_allP hm 0#usize); intro row0 hrow0
      apply bind_same_post (Array.index_usize row0 vc) (array_index_allP hrow0 vc); intro q3 hq3
      apply bind_eq_post (Decic_add_f_eq_canon d q3 cd hq3); intro d1 hd1
      apply bind_same_post (Array.update rr vc d1) (array_update_allP hrr vc hd1); intro a7 ha7
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      finish_ok; exact ⟨⟨ha7, by omega⟩, by omega⟩
    · have hnot : ¬ (vc < 4#usize) := hlt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact hrr
  · exact ⟨hr, hv⟩

theorem PointWeightsF5W24_at_table_g_loop2_eq_canon
    (a : Array (Array Q 10#usize) 3#usize) (r : Array Q 6#usize)
    (kpow : Array Q 8#usize) (a1 b : Array D 4#usize) (total : D) (factors : Array Q 6#usize)
    (k : Usize)
    (ha : AllP (fun pt => CanonArrF pt) a.val) (hr : CanonArrF r)
    (hkpow : CanonArrF kpow) (ha1 : CanonArrG a1) (hb : CanonArrG b)
    (htot : CanonG total) (hfac : CanonArrF factors) (hk : k.val ≤ 2) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2 a r kpow a1 b total factors k =
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2 a r kpow a1 b total factors k ∧
    ∀ res, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2 a r kpow a1 b total factors k = Result.ok res →
      CanonG res := by
  have hmax := usize_max_ge_32
  have hclos : ∀ (q : Array Q 10#usize) (d : Usize) (p : Array D 4#usize),
      CanonArrF q → CanonArrG p →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call () (q, d, p) =
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call () (q, d, p) ∧
      ∀ res, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call () (q, d, p) = Result.ok res →
        CanonG res := by
    intro q d p hq hp
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g.closure.Insts.CoreOpsFunctionFnTupleShared0ArrayQuintic10UsizeShared1ArrayDecic4Decic.call
    rw [eq_aspis_r1_cost_probe_transport_TAU, eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_decic_Decic_ONE]
    apply bind_same_triv _; intro i
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    apply bind_same_post (Array.index_usize q _) (array_index_allP hq _); intro x hx
    apply bind_same_post (Array.index_usize q _) (array_index_allP hq _); intro y hy
    apply bind_same_post (Array.index_usize p 3#usize) (array_index_allP hp 3#usize); intro d1 hd1
    apply bind_eq_post (Decic_sub_f_eq_canon d1 _ hd1 Quintic_ONE_canon); intro d2 hd2
    apply bind_eq_post (Decic_mul_f_add_eq_canon d2 x _ hd2 hx Decic_ONE_canon); intro lo hlo
    apply bind_same_post (Array.index_usize p 1#usize) (array_index_allP hp 1#usize); intro d3 hd3
    apply bind_same_post (Array.index_usize p 2#usize) (array_index_allP hp 2#usize); intro d4 hd4
    apply bind_eq_post (Decic_sub_eq_canon d3 d4 hd3 hd4); intro d5 hd5
    apply bind_eq_post (Decic_mul_f_add_eq_canon d5 x d4 hd5 hx hd4); intro hi hhi
    apply bind_eq_post (Decic_sub_eq_canon hi lo hhi hlo); intro d6 hd6
    exact Decic_mul_f_add_eq_canon d6 y lo hd6 hy hlo
  have hloop20 : ∀ (kc : Usize) (q : Array Q 10#usize) (pf ff : Q) (i : Usize),
      CanonArrF q → CanonF pf → CanonF ff → i.val ≤ 6 →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0 r factors kc q pf ff i =
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0 r factors kc q pf ff i ∧
      ∀ res, AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0 r factors kc q pf ff i = Result.ok res →
        CanonF res.1 ∧ CanonF res.2 := by
    intro kc q pf ff i hq hpf hff hi
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0
    apply loop_wf_eq_post
      (meas := fun s : Q × Q × Usize => 6 - s.2.2.val)
      (I := fun s => CanonF s.1 ∧ CanonF s.2.1 ∧ s.2.2.val ≤ 6)
      (Post := fun res : Q × Q => CanonF res.1 ∧ CanonF res.2)
    · rintro ⟨pfc, ffc, ic⟩ ⟨hpfc, hffc, hic⟩
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body
        AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2_loop0.body
      rw [eq_aspis_r1_cost_probe_transport_TAU, eq_aspis_core_field_quintic_Quintic_ONE]
      by_cases hlt : ic.val < 6
      · have hcond : ic < 6#usize := hlt
        simp only [hcond, ↓reduceIte]
        have hi1 : (Std.Usize.wrapping_add ic 1#usize).val = ic.val + 1 :=
          usize_add_val_of_lt ic 1#usize (by change ic.val + 1 ≤ Usize.max; omega)
        apply bind_same_triv _; intro i1
        apply bind_same_triv _; intro i3
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_same_triv _; intro i6
        apply bind_same_triv _; intro i6_1
        apply bind_same_post (Array.index_usize q _) (array_index_allP hq _); intro x hx
        apply bind_same_post (Array.index_usize r ic) (array_index_allP hr ic); intro q1 hq1
        apply bind_eq_post (Quintic_sub_eq_canon _ q1 Quintic_ONE_canon hq1); intro q2 hq2
        apply bind_same_post (Array.index_usize factors ic) (array_index_allP hfac ic); intro q3 hq3
        apply bind_eq_post (Quintic_mul_eq_canon x q3 hx hq3); intro q4 hq4
        apply bind_eq_post (Quintic_add_eq_canon q2 q4 hq2 hq4); intro wt hwt
        have hff_step :
            (if kc = 0#usize then if ic ≥ 4#usize then
              do let ff2 ← if ic = 4#usize then Result.ok pfc else Result.ok ffc
                 let q5 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.sub AspisV2.aspis_core.field.quintic.Quintic.ONE wt
                 AspisV2Pin8.aspis_core.field.quintic.Quintic.mul ff2 q5
              else Result.ok ffc else Result.ok ffc) =
            (if kc = 0#usize then if ic ≥ 4#usize then
              do let ff2 ← if ic = 4#usize then Result.ok pfc else Result.ok ffc
                 let q5 ← AspisV2.aspis_core.field.quintic.Quintic.sub AspisV2.aspis_core.field.quintic.Quintic.ONE wt
                 AspisV2.aspis_core.field.quintic.Quintic.mul ff2 q5
              else Result.ok ffc else Result.ok ffc) ∧
            ∀ ff1, (if kc = 0#usize then if ic ≥ 4#usize then
              do let ff2 ← if ic = 4#usize then Result.ok pfc else Result.ok ffc
                 let q5 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.sub AspisV2.aspis_core.field.quintic.Quintic.ONE wt
                 AspisV2Pin8.aspis_core.field.quintic.Quintic.mul ff2 q5
              else Result.ok ffc else Result.ok ffc) = Result.ok ff1 → CanonF ff1 := by
          split_ifs
          · simp only [Aeneas.Std.bind_ok]
            apply bind_eq_post (Quintic_sub_eq_canon _ wt Quintic_ONE_canon hwt); intro q5 hq5
            exact Quintic_mul_eq_canon pfc q5 hpfc hq5
          · simp only [Aeneas.Std.bind_ok]
            apply bind_eq_post (Quintic_sub_eq_canon _ wt Quintic_ONE_canon hwt); intro q5 hq5
            exact Quintic_mul_eq_canon ffc q5 hffc hq5
          · exact ok_eq_post ffc hffc
          · exact ok_eq_post ffc hffc
        apply bind_eq_post hff_step; intro ff1 hff1
        have hpf_step :
            (if ic = 0#usize then Result.ok wt else AspisV2Pin8.aspis_core.field.quintic.Quintic.mul pfc wt) =
            (if ic = 0#usize then Result.ok wt else AspisV2.aspis_core.field.quintic.Quintic.mul pfc wt) ∧
            ∀ pf1, (if ic = 0#usize then Result.ok wt else AspisV2Pin8.aspis_core.field.quintic.Quintic.mul pfc wt) = Result.ok pf1 → CanonF pf1 := by
          split_ifs
          · exact ok_eq_post wt hwt
          · exact Quintic_mul_eq_canon pfc wt hpfc hwt
        apply bind_eq_post hpf_step; intro pf1 hpf1
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        finish_ok; exact ⟨⟨hpf1, hff1, by omega⟩, by omega⟩
      · have hnot : ¬ (ic < 6#usize) := hlt
        simp only [hnot, ↓reduceIte]
        finish_ok; exact ⟨hpfc, hffc⟩
    · exact ⟨hpf, hff, hi⟩
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2
    AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2
  apply loop_wf_eq_post
    (meas := fun s : D × Usize => 2 - s.2.val)
    (I := fun s => CanonG s.1 ∧ s.2.val ≤ 2)
    (Post := CanonG)
  · rintro ⟨tot, kc⟩ ⟨htc, hkc⟩
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body
      AspisV2.aspis_r1_cost_probe.f5w24_weights.PointWeightsF5W24.at_table_g_loop2.body
    rw [eq_aspis_core_field_quintic_Quintic_ONE, eq_aspis_core_field_quintic_Quintic_ZERO]
    by_cases hlt : kc.val < 2
    · have hcond : kc < 2#usize := hlt
      simp only [hcond, ↓reduceIte]
      have hk1 : (Std.Usize.wrapping_add kc 1#usize).val = kc.val + 1 :=
        usize_add_val_of_lt kc 1#usize (by change kc.val + 1 ≤ Usize.max; omega)
      apply bind_same_post (Array.index_usize a kc) (array_index_allP ha kc); intro q hq
      apply bind_eq_post (hloop20 kc q _ _ 0#usize hq Quintic_ONE_canon Quintic_ZERO_canon (by decide))
      rintro ⟨pf, ff⟩ ⟨hpf, hff⟩
      have hsc :
          (if kc = 0#usize then do
            let q1 ← Array.index_usize kpow 1#usize
            let q2 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul pf q1
            let q3 ← Array.index_usize kpow 3#usize
            let q4 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul ff q3
            AspisV2Pin8.aspis_core.field.quintic.Quintic.add q2 q4
          else do
            let q1 ← Array.index_usize kpow 2#usize
            AspisV2Pin8.aspis_core.field.quintic.Quintic.mul pf q1) =
          (if kc = 0#usize then do
            let q1 ← Array.index_usize kpow 1#usize
            let q2 ← AspisV2.aspis_core.field.quintic.Quintic.mul pf q1
            let q3 ← Array.index_usize kpow 3#usize
            let q4 ← AspisV2.aspis_core.field.quintic.Quintic.mul ff q3
            AspisV2.aspis_core.field.quintic.Quintic.add q2 q4
          else do
            let q1 ← Array.index_usize kpow 2#usize
            AspisV2.aspis_core.field.quintic.Quintic.mul pf q1) ∧
          ∀ sc, (if kc = 0#usize then do
            let q1 ← Array.index_usize kpow 1#usize
            let q2 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul pf q1
            let q3 ← Array.index_usize kpow 3#usize
            let q4 ← AspisV2Pin8.aspis_core.field.quintic.Quintic.mul ff q3
            AspisV2Pin8.aspis_core.field.quintic.Quintic.add q2 q4
          else do
            let q1 ← Array.index_usize kpow 2#usize
            AspisV2Pin8.aspis_core.field.quintic.Quintic.mul pf q1) = Result.ok sc → CanonF sc := by
        split_ifs
        · apply bind_same_post (Array.index_usize kpow 1#usize) (array_index_allP hkpow 1#usize); intro q1 hq1
          apply bind_eq_post (Quintic_mul_eq_canon pf q1 hpf hq1); intro q2 hq2
          apply bind_same_post (Array.index_usize kpow 3#usize) (array_index_allP hkpow 3#usize); intro q3 hq3
          apply bind_eq_post (Quintic_mul_eq_canon ff q3 hff hq3); intro q4 hq4
          exact Quintic_add_eq_canon q2 q4 hq2 hq4
        · apply bind_same_post (Array.index_usize kpow 2#usize) (array_index_allP hkpow 2#usize); intro q1 hq1
          exact Quintic_mul_eq_canon pf q1 hpf hq1
      apply bind_eq_post hsc; intro sc hsc'
      apply bind_eq_post (hclos q 0#usize a1 hq ha1); intro s0 hs0
      apply bind_eq_post (hclos q 1#usize b hq hb); intro s1 hs1
      apply bind_eq_post (Decic_mul_eq_canon s0 s1 hs0 hs1); intro d hd
      apply bind_eq_post (Decic_mul_f_eq_canon d sc hd hsc'); intro d1 hd1
      apply bind_eq_post (Decic_add_eq_canon tot d1 htc hd1); intro tot1 htot1
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      finish_ok; exact ⟨⟨htot1, by omega⟩, by omega⟩
    · have hnot : ¬ (kc < 2#usize) := hlt
      simp only [hnot, ↓reduceIte]
      finish_ok; exact htc
  · exact ⟨htot, hk⟩

#print axioms powers_f_eq_canon
#print axioms powers_g_eq_canon
#print axioms accum_inactive_and_mask_f_loop_eq_canon
#print axioms PointWeightsF5W24_new_eq_canon
#print axioms PointWeightsF5W24_at_table_g_loop0_eq_canon
#print axioms PointWeightsF5W24_at_table_g_loop1_eq_canon
#print axioms PointWeightsF5W24_at_table_g_loop2_eq_canon

end V2.NKRefine.FoldpinWeights
