import nkwallet.arith.Pin9ProverScan
import nkwallet.arith.ProverLeafNK

/-!
# V2-PIN-9 Prover Canonicality & Loop Combinators (`Pin9ProverCanon`)

Core canonicality predicates, `Result`/loop induction combinators, container
membership helpers, and `Quintic`/`Decic`/`M31` canonical-output lemmas on
`AspisV2Prover`, shared by `Pin9ProverHelpersA` and `Pin9ProverHelpersB`.
-/

namespace V2.NKWallet.Arith.Pin9ProverHelpers
open Aeneas Aeneas.Std
open V2.NKWallet.Arith.Pin9ProverArith
open V2.NKWallet.Arith.Pin9ProverScan
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field
open AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-! ### 1. Canonicality predicates and core Result / loop combinators -/

def CanonQ (q : Quintic) : Prop :=
  ∀ i < 5, (q.val[i]?.getD 0#u32).val < 2147483647

def CanonD (d : Decic) : Prop :=
  CanonQ d.lo ∧ CanonQ d.hi

theorem Quintic_mul_m31_eq_of_canon (q : Quintic) (m : M31)
    (hq : CanonQ q) (hm : m.val < 2147483648) :
    AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 q m =
      Quintic.mul_m31 q m := by
  apply Quintic_mul_m31_eq_of_lt
  intro i hi
  have h1 : (q.val[i]?.getD 0#u32).val ≤ 2147483646 := by have := hq i hi; omega
  have h2 : m.val ≤ 2147483647 := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)

theorem Decic_mul_m31_eq_of_canon (d : Decic) (m : M31)
    (hd : CanonD d) (hm : m.val < 2147483648) :
    AspisV2ProverPin8.aspis_core.field.decic.Decic.mul_m31 d m =
      Decic.mul_m31 d m := by
  apply Decic_mul_m31_eq_of_lt
  · intro i hi
    have h1 : (d.lo.val[i]?.getD 0#u32).val ≤ 2147483646 := by have := hd.1 i hi; omega
    have h2 : m.val ≤ 2147483647 := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)
  · intro i hi
    have h1 : (d.hi.val[i]?.getD 0#u32).val ≤ 2147483646 := by have := hd.2 i hi; omega
    have h2 : m.val ≤ 2147483647 := by omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul h1 h2) (by decide)

theorem bind_vis_eq {α β : Type} (e : RustEffect.Input)
    (k : RustEffect.Output e → Result α) (f g : α → Result β) :
    (Result.vis e k >>= f) = (Result.vis e k >>= g) := by
  cases e
  simp only [Bind.bind, Aeneas.Std.bind_vis]
  congr 1; funext r; exact PEmpty.elim r

theorem bind_div_eq {α β : Type} (f g : α → Result β) :
    (Result.div >>= f) = (Result.div >>= g) := by
  simp only [Bind.bind, Aeneas.Std.bind_div]

theorem bind_congr_ok {α β : Type} (m : Result α) {k1 k2 : α → Result β}
    (h : ∀ x, m = Result.ok x → k1 x = k2 x) :
    (m >>= k1) = (m >>= k2) := by
  cases hm : m with
  | vis e k => exact bind_vis_eq e k k1 k2
  | div => exact bind_div_eq k1 k2
  | ret x => simp only [Bind.bind, Aeneas.Std.bind_ok]; exact h x hm

theorem bind_ok_iff {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = Result.ok y) :
    ∃ x, m = Result.ok x ∧ f x = Result.ok y := by
  cases hm : m with
  | vis _ _ =>
    rw [hm] at h; simp only [Bind.bind, Aeneas.Std.bind_vis] at h
    exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  | div =>
    rw [hm] at h; simp only [Bind.bind, Aeneas.Std.bind_div] at h
    exact absurd h (Ne.symm Aeneas.Std.ok_not_div)
  | ret x =>
    rw [hm] at h; simp only [Bind.bind, Aeneas.Std.bind_ok] at h
    exact ⟨x, rfl, h⟩

theorem loop_congr {α β : Type} {f g : α → Result (ControlFlow α β)} {a : α}
    (h : ∀ x, f x = g x) :
    Aeneas.Std.loop f a = Aeneas.Std.loop g a := by
  rw [funext h]

theorem loop_inv_nat {α β : Type} (body : α → Result (ControlFlow α β))
    (measure : α → ℕ) (P : α → Prop) (Q : β → Prop)
    (hstep : ∀ a, P a →
      (∀ a', body a = Result.ok (ControlFlow.cont a') → P a' ∧ measure a' < measure a) ∧
      (∀ b, body a = Result.ok (ControlFlow.done b) → Q b)) :
    ∀ n a, measure a ≤ n → P a → ∀ b, Aeneas.Std.loop body a = Result.ok b → Q b := by
  intro n
  induction n with
  | zero =>
    intro a hm ha b hloop
    rw [Aeneas.Std.loop] at hloop
    obtain ⟨cf, hbody, hmatch⟩ := bind_ok_iff hloop
    cases cf with
    | cont a' => have := ((hstep a ha).1 a' hbody).2; omega
    | done b' =>
      simp only [Result.ok.injEq] at hmatch; subst hmatch
      exact (hstep a ha).2 b' hbody
  | succ n ih =>
    intro a hm ha b hloop
    rw [Aeneas.Std.loop] at hloop
    obtain ⟨cf, hbody, hmatch⟩ := bind_ok_iff hloop
    cases cf with
    | cont a' =>
      have ⟨ha', hlt⟩ := (hstep a ha).1 a' hbody
      exact ih a' (by omega) ha' b hmatch
    | done b' =>
      simp only [Result.ok.injEq] at hmatch; subst hmatch
      exact (hstep a ha).2 b' hbody

theorem loop_eq_of_inv_nat {α β : Type}
    (body1 body2 : α → Result (ControlFlow α β))
    (measure : α → ℕ) (P : α → Prop)
    (heq : ∀ a, P a → body1 a = body2 a)
    (hstep : ∀ a a', P a → body2 a = Result.ok (ControlFlow.cont a') → P a' ∧ measure a' < measure a) :
    ∀ n a, measure a ≤ n → P a → Aeneas.Std.loop body1 a = Aeneas.Std.loop body2 a := by
  intro n
  induction n with
  | zero =>
    intro a hm ha
    rw [Aeneas.Std.loop, Aeneas.Std.loop, heq a ha]
    apply bind_congr_ok; intro cf hbody
    cases cf with
    | cont a' => have := (hstep a a' ha hbody).2; omega
    | done _ => rfl
  | succ n ih =>
    intro a hm ha
    rw [Aeneas.Std.loop, Aeneas.Std.loop, heq a ha]
    apply bind_congr_ok; intro cf hbody
    cases cf with
    | cont a' =>
      have ⟨ha', hlt⟩ := hstep a a' ha hbody
      exact ih a' (by omega) ha'
    | done _ => rfl

/-! ### 2. Container membership and range iterator lemmas -/

theorem arr_idx_mem {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = Result.ok x) : x ∈ a.val := by
  simp only [Array.index_usize] at h
  rcases hget : a[i]? with _ | v
  · rw [hget] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  · rw [hget, Result.ok.injEq] at h; subst h
    exact List.mem_of_getElem? (show a.val[i.val]? = some v from hget)

private theorem list_mem_set {α : Type} :
    ∀ {l : List α} {k : ℕ} {v x : α}, x ∈ l.set k v → x = v ∨ x ∈ l
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by simp at h; exact h.imp_right (List.mem_cons_of_mem _)
  | a :: t, k + 1, v, x, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h ⊢
    rcases h with rfl | ht
    · exact Or.inr (Or.inl rfl)
    · exact (list_mem_set ht).imp_right Or.inr

theorem arr_idx_get {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = Result.ok x) : a.val[i.val]? = some x := by
  simp only [Array.index_usize] at h
  rcases hget : a[i]? with _ | v
  · rw [hget] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  · rw [hget, Result.ok.injEq] at h; subst h; rfl

theorem arr_update_mem {α : Type} {n : Usize} {a a' : Array α n} {i : Usize} {v : α}
    (h : Array.update a i v = Result.ok a') :
    ∀ x ∈ a'.val, x = v ∨ x ∈ a.val := by
  simp only [Array.update] at h
  rcases hget : a[i]? with _ | _
  · rw [hget] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  · rw [hget, Result.ok.injEq] at h; subst h
    intro x hx
    have hval : (Array.from (n := n) (a.val.set i.val v) (by simp)).val = a.val.set i.val v := by simp
    rw [hval] at hx
    exact list_mem_set hx

theorem arr_update_get {α : Type} {n : Usize} {a a' : Array α n} {i : Usize} {v : α}
    (h : Array.update a i v = Result.ok a') :
    ∀ j, a'.val[j]? = if j = i.val then some v else a.val[j]? := by
  simp only [Array.update] at h
  rcases hget : a[i]? with _ | w
  · rw [hget] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  · have hget' : a.val[i.val]? = some w := hget
    have hlt : i.val < a.val.length := by
      cases Nat.lt_or_ge i.val a.val.length with
      | inl hl => exact hl
      | inr hge => rw [List.getElem?_eq_none hge] at hget'; cases hget'
    rw [hget, Result.ok.injEq] at h; subst h
    intro j
    have hval : (Array.from (n := n) (a.val.set i.val v) (by simp)).val = a.val.set i.val v := by simp
    rw [hval]
    by_cases hji : j = i.val
    · subst hji; simp [List.getElem?_set_self hlt]
    · simp [hji, List.getElem?_set_ne (Ne.symm hji)]

theorem arr_index_mut_mem {α : Type} {n : Usize} {a : Array α n} {i : Usize}
    {x : α} {back : α → Array α n}
    (h : Array.index_mut_usize a i = Result.ok (x, back)) :
    x ∈ a.val ∧ ∀ v y, y ∈ (back v).val → y = v ∨ y ∈ a.val := by
  simp only [Array.index_mut_usize] at h
  obtain ⟨x0, hx0, hok⟩ := bind_ok_iff h
  simp only [Result.ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩
  refine ⟨arr_idx_mem hx0, fun v y hy => ?_⟩
  simp only [Array.set_val_eq] at hy
  exact list_mem_set hy

theorem vec_idx_mem {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = Result.ok x) :
    x ∈ v.val := by
  simp only [alloc.vec.Vec.index, Slice.index_usize] at h
  rcases hget : v.slice[i]? with _ | w
  · rw [hget] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  · rw [hget, Result.ok.injEq] at h; subst h
    exact List.mem_of_getElem? (show v.val[i.val]? = some w from hget)

theorem vec_push_mem {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') :
    ∀ y ∈ v'.val, y = x ∨ y ∈ v.val := by
  simp only [alloc.vec.Vec.push] at h
  split_ifs at h with hc
  · rw [Result.ok.injEq] at h; subst h
    intro y hy
    simp at hy
    exact hy.symm
  · exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)

theorem slice_idx_mem {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : x ∈ s.val := by
  simp only [Slice.index_usize] at h
  rcases hget : s[i]? with _ | w
  · rw [hget] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  · rw [hget, Result.ok.injEq] at h; subst h
    exact List.mem_of_getElem? (show s.val[i.val]? = some w from hget)

theorem usize_range_next_some {iter iter1 : core.ops.range.Range Usize} {j : Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = Result.ok (some j, iter1)) :
    j = iter.start ∧ iter.start.val < iter.end.val ∧
      iter1.start.val = iter.start.val + 1 ∧ iter1.end = iter.end := by
  have hspec := core.iter.range.IteratorRange.next_UScalar_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) iter
  change core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ _ ⦄ at hspec
  rw [h] at hspec
  simp only [Aeneas.Std.WP.spec_ok] at hspec
  rcases hspec with ⟨hbranch, hend⟩
  split_ifs at hbranch with hlt
  · rcases hbranch with ⟨hopt, hst⟩
    exact ⟨Option.some.inj hopt, hlt, hst, hend⟩
  · cases hbranch.1

theorem i32_range_next_some {iter iter1 : core.ops.range.Range I32} {j : I32}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = Result.ok (some j, iter1)) :
    j = iter.start ∧ iter.start.val < iter.end.val ∧
      iter1.start.val = iter.start.val + 1 ∧ iter1.end = iter.end := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.iter.range.IScalarStep.forward_checked,
    core.cmp.PartialOrdI32, core.clone.CloneI32,
    core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
    Aeneas.Std.bind_ok] at h
  by_cases hlt : iter.start.val < iter.end.val
  · simp only [hlt, decide_true, ↓reduceIte] at h
    obtain ⟨n, hn, h⟩ := bind_ok_iff h
    split_ifs at hn with hle
    · rw [Result.ok.injEq] at hn; subst hn
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hopt, hiter⟩
      refine ⟨(Option.some.inj hopt).symm, hlt, ?_, ?_⟩
      · rw [← hiter]; simp
      · rw [← hiter]
    · rw [Result.ok.injEq] at hn; subst hn
      exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte,
      Result.ok.injEq, Prod.mk.injEq] at h
    cases h.1

/-! ### 3. Arithmetic canonicality lemmas on `AspisV2Prover` -/

theorem field_P_val : AspisV2Prover.aspis_core.field.P.val = 2147483647 := by
  unfold AspisV2Prover.aspis_core.field.P; rfl

theorem p_u32_val : AspisV2Prover.aspis_core.field.quintic.P_U32.val = 2147483647 := by
  unfold AspisV2Prover.aspis_core.field.quintic.P_U32; rfl

private theorem u64_add_val_of_lt (a b : Std.U64) (h : a.val + b.val < 18446744073709551616) :
    (Std.U64.wrapping_add a b).val = a.val + b.val := by
  rw [Std.U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

theorem Quintic_repeat_zero_canon : CanonQ (Array.repeat 5#usize 0#u32) := by
  intro i hi
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide

theorem Quintic_ZERO_canon : CanonQ Quintic.ZERO := by
  unfold Quintic.ZERO; exact Quintic_repeat_zero_canon

theorem Quintic_ONE_canon : CanonQ Quintic.ONE := by
  intro i hi
  unfold Quintic.ONE
  match i, hi with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide

theorem Decic_ZERO_canon : CanonD Decic.ZERO := by
  unfold Decic.ZERO; exact ⟨Quintic_ZERO_canon, Quintic_ZERO_canon⟩

theorem Quintic_add_canon (a b : Quintic) (ha : CanonQ a) (hb : CanonQ b) :
    ∀ c, Quintic.add a b = Result.ok c → CanonQ c := by
  intro c hc
  unfold Quintic.add at hc
  obtain ⟨out1, hloop, hok⟩ := bind_ok_iff hc
  simp only [Result.ok.injEq] at hok; subst hok
  unfold Quintic.add_loop at hloop
  refine loop_inv_nat
    (fun s : Quintic × Quintic × Array Std.U32 5#usize × Usize =>
      Quintic.add_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => 5 - s.2.2.2.val)
    (fun s => s.1 = a ∧ s.2.1 = b ∧ CanonQ s.2.2.1)
    CanonQ
    ?_ 5 (a, b, Array.repeat 5#usize 0#u32, 0#usize) (by dsimp only; omega)
    ⟨rfl, rfl, Quintic_repeat_zero_canon⟩ out1 hloop
  rintro ⟨s1, s2, out, i⟩ ⟨rfl, rfl, hout⟩
  constructor
  · rintro ⟨s1', s2', out', i'⟩ hbody
    unfold Quintic.add_loop.body at hbody
    split_ifs at hbody with hlt
    · have hilt : i.val < 5 := hlt
      obtain ⟨x1, hx1, hbody⟩ := bind_ok_iff hbody
      obtain ⟨x2, hx2, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨s, hs, hbody⟩ := bind_ok_iff hbody
      obtain ⟨a', ha', hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq, ControlFlow.cont.injEq,
        Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
      have cx1 : x1.val < 2147483647 := by
        have := ha i.val hilt; rw [arr_idx_get hx1] at this; exact this
      have cx2 : x2.val < 2147483647 := by
        have := hb i.val hilt; rw [arr_idx_get hx2] at this; exact this
      have hsum : (Std.U32.wrapping_add x1 x2).val = x1.val + x2.val := by
        rw [Std.U32.wrapping_add_val_eq, UScalar.size_def]
        exact Nat.mod_eq_of_lt (by change x1.val + x2.val < 4294967296; omega)
      have cs : s.val < 2147483647 := by
        split_ifs at hs with hge
        · rw [Result.ok.injEq] at hs; subst hs
          rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hsum, p_u32_val]
          have hge' : 2147483647 ≤ x1.val + x2.val := by
            have : P_U32.val ≤ (Std.U32.wrapping_add x1 x2).val := hge
            rw [hsum, p_u32_val] at this; exact this
          change (x1.val + x2.val + (4294967296 - 2147483647)) % 4294967296 < 2147483647
          omega
        · rw [Result.ok.injEq] at hs; subst hs
          have hlt' : (Std.U32.wrapping_add x1 x2).val < P_U32.val := lt_of_not_ge hge
          rw [hsum, p_u32_val] at hlt'; omega
      have hwrap : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Std.Usize.wrapping_add_val_eq, UScalar.size_def]
        have h1 : (1#usize).val = 1 := rfl
        have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> decide
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨rfl, rfl, fun k hk => ?_⟩, by dsimp only; rw [hwrap]; omega⟩
      rw [arr_update_get ha' k]
      split_ifs with hki
      · exact cs
      · exact hout k hk
    · simp only [Result.ok.injEq] at hbody; cases hbody
  · intro out' hbody
    unfold Quintic.add_loop.body at hbody
    split_ifs at hbody with hlt
    · obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq] at hbody
      cases hbody
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hout

theorem Quintic_sub_canon (a b : Quintic) (ha : CanonQ a) (hb : CanonQ b) :
    ∀ c, Quintic.sub a b = Result.ok c → CanonQ c := by
  intro c hc
  unfold Quintic.sub at hc
  obtain ⟨out1, hloop, hok⟩ := bind_ok_iff hc
  simp only [Result.ok.injEq] at hok; subst hok
  unfold Quintic.sub_loop at hloop
  refine loop_inv_nat
    (fun s : Quintic × Quintic × Array Std.U32 5#usize × Usize =>
      Quintic.sub_loop.body s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => 5 - s.2.2.2.val)
    (fun s => s.1 = a ∧ s.2.1 = b ∧ CanonQ s.2.2.1)
    CanonQ
    ?_ 5 (a, b, Array.repeat 5#usize 0#u32, 0#usize) (by dsimp only; omega)
    ⟨rfl, rfl, Quintic_repeat_zero_canon⟩ out1 hloop
  rintro ⟨s1, s2, out, i⟩ ⟨rfl, rfl, hout⟩
  constructor
  · rintro ⟨s1', s2', out', i'⟩ hbody
    unfold Quintic.sub_loop.body at hbody
    split_ifs at hbody with hlt
    · have hilt : i.val < 5 := hlt
      obtain ⟨x1, hx1, hbody⟩ := bind_ok_iff hbody
      obtain ⟨x2, hx2, hbody⟩ := bind_ok_iff hbody
      obtain ⟨d, hd, hbody⟩ := bind_ok_iff hbody
      obtain ⟨a', ha', hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq, ControlFlow.cont.injEq,
        Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
      have cx1 : x1.val < 2147483647 := by
        have := ha i.val hilt; rw [arr_idx_get hx1] at this; exact this
      have cx2 : x2.val < 2147483647 := by
        have := hb i.val hilt; rw [arr_idx_get hx2] at this; exact this
      have cd : d.val < 2147483647 := by
        split_ifs at hd with hge
        · rw [Result.ok.injEq] at hd; subst hd
          rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def]
          have hge' : x2.val ≤ x1.val := hge
          change (x1.val + (4294967296 - x2.val)) % 4294967296 < 2147483647
          omega
        · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq] at hd; subst hd
          have hlt' : x1.val < x2.val := lt_of_not_ge hge
          have h1 : (Std.U32.wrapping_sub P_U32 x2).val = 2147483647 - x2.val := by
            rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, p_u32_val]
            change (2147483647 + (4294967296 - x2.val)) % 4294967296 = 2147483647 - x2.val
            omega
          rw [Std.U32.wrapping_add_val_eq, UScalar.size_def, h1]
          change (x1.val + (2147483647 - x2.val)) % 4294967296 < 2147483647
          omega
      have hwrap : (Std.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        rw [Std.Usize.wrapping_add_val_eq, UScalar.size_def]
        have h1 : (1#usize).val = 1 := rfl
        have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> decide
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨⟨rfl, rfl, fun k hk => ?_⟩, by dsimp only; rw [hwrap]; omega⟩
      rw [arr_update_get ha' k]
      split_ifs with hki
      · exact cd
      · exact hout k hk
    · simp only [Result.ok.injEq] at hbody; cases hbody
  · intro out' hbody
    unfold Quintic.sub_loop.body at hbody
    split_ifs at hbody with hlt
    · obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq] at hbody
      cases hbody
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hout

theorem Decic_add_canon (a b : Decic) (ha : CanonD a) (hb : CanonD b) :
    ∀ c, Decic.add a b = Result.ok c → CanonD c := by
  intro c hc
  unfold Decic.add at hc
  obtain ⟨q0, hq0, hc⟩ := bind_ok_iff hc
  obtain ⟨q1, hq1, hc⟩ := bind_ok_iff hc
  simp only [Result.ok.injEq] at hc; subst hc
  exact ⟨Quintic_add_canon _ _ ha.1 hb.1 q0 hq0, Quintic_add_canon _ _ ha.2 hb.2 q1 hq1⟩

theorem Decic_sub_canon (a b : Decic) (ha : CanonD a) (hb : CanonD b) :
    ∀ c, Decic.sub a b = Result.ok c → CanonD c := by
  intro c hc
  unfold Decic.sub at hc
  obtain ⟨q0, hq0, hc⟩ := bind_ok_iff hc
  obtain ⟨q1, hq1, hc⟩ := bind_ok_iff hc
  simp only [Result.ok.injEq] at hc; subst hc
  exact ⟨Quintic_sub_canon _ _ ha.1 hb.1 q0 hq0, Quintic_sub_canon _ _ ha.2 hb.2 q1 hq1⟩

theorem Quintic_mul_canon' (a b : Quintic) :
    ∀ c, Quintic.mul a b = Result.ok c → CanonQ c := by
  intro c hc
  obtain ⟨q, hq, cq⟩ := Quintic_mul_canon a b
  rw [hq, Result.ok.injEq] at hc; subst hc; exact cq

theorem Decic_mul_canon (a b : Decic) :
    ∀ c, Decic.mul a b = Result.ok c → CanonD c := by
  intro c hc
  rw [← eq_pin9_Decic_mul] at hc
  unfold AspisV2ProverPin8.aspis_core.field.decic.Decic.mul at hc
  obtain ⟨p0, _, hc⟩ := bind_ok_iff hc
  obtain ⟨p1, _, hc⟩ := bind_ok_iff hc
  obtain ⟨sa, _, hc⟩ := bind_ok_iff hc
  obtain ⟨sb, _, hc⟩ := bind_ok_iff hc
  obtain ⟨p2, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨z0, hz0, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨z1, hz1, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨z2, hz2, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨z3, hz3, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨z4, hz4, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨w0, hw0, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨w1, hw1, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨w2, hw2, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨w3, hw3, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨_, _, hc⟩ := bind_ok_iff hc
  obtain ⟨w4, hw4, hc⟩ := bind_ok_iff hc
  simp only [Result.ok.injEq] at hc; subst hc
  have hred : ∀ {u : Std.U64} {r : Std.U32},
      AspisV2ProverPin8.aspis_core.field.quintic.red1 u = Result.ok r → r.val < 2147483647 := by
    intro u r hr
    obtain ⟨r', hr', _, cr'⟩ := red1_pin9_ok u
    rw [hr', Result.ok.injEq] at hr; subst hr; exact cr'
  constructor
  · intro i hi
    match i, hi with
    | 0, _ => exact hred hz0
    | 1, _ => exact hred hz1
    | 2, _ => exact hred hz2
    | 3, _ => exact hred hz3
    | 4, _ => exact hred hz4
  · intro i hi
    match i, hi with
    | 0, _ => exact hred hw0
    | 1, _ => exact hred hw1
    | 2, _ => exact hred hw2
    | 3, _ => exact hred hw3
    | 4, _ => exact hred hw4

theorem m31_mul_canon (a b : M31) :
    ∃ z, M31.mul a b = Result.ok z ∧ z.val < 2147483647 := by
  have hfold : ∀ (u : Std.U64),
      (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val = u.val % 2147483648 + u.val / 2147483648 ∧
      (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val ≤ 10737418238 := by
    intro u
    have hu := u.hBounds; change u.val < 18446744073709551616 at hu
    have hp64 : (UScalar.cast .U64 AspisV2Prover.aspis_core.field.P).val = 2147483647 := by
      rw [U32.cast_U64_val_eq, field_P_val]
    have hand : (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P).val = u.val % 2147483648 := by
      rw [UScalar.val_and, hp64]; change u.val &&& (2 ^ 31 - 1) = u.val % 2 ^ 31
      exact Nat.and_two_pow_sub_one_eq_mod u.val 31
    have hshr : (Std.U64.wrapping_shr u 31#u32).val = u.val / 2147483648 := by
      change (u.bv.ushiftRight (31 % 64)).toNat = _
      rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have hval : (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val = u.val % 2147483648 + u.val / 2147483648 := by
      rw [u64_add_val_of_lt, hand, hshr]; rw [hand, hshr]; omega
    exact ⟨hval, by omega⟩
  unfold M31.mul AspisV2Prover.aspis_core.field.reduce_u64
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  set u := Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)
  set x1 := Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P) (Std.U64.wrapping_shr u 31#u32)
  set x2 := Std.U64.wrapping_add (x1 &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P) (Std.U64.wrapping_shr x1 31#u32)
  have hx1 : x1.val ≤ 10737418238 := (hfold u).2
  have hx2_eq : x2.val = x1.val % 2147483648 + x1.val / 2147483648 := (hfold x1).1
  have hx2 : x2.val < 2 * 2147483647 := by omega
  have hx3 : (UScalar.cast .U32 x2).val = x2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change x2.val < 4294967296; omega)
  have hp32 : AspisV2Prover.aspis_core.field.P.val = 2147483647 := field_P_val
  split_ifs with hge
  · refine ⟨Std.U32.wrapping_sub (UScalar.cast .U32 x2) AspisV2Prover.aspis_core.field.P, by simp only [Aeneas.Std.bind_ok], ?_⟩
    rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hx3, hp32]
    have hge' : 2147483647 ≤ x2.val := by
      have : AspisV2Prover.aspis_core.field.P.val ≤ (UScalar.cast .U32 x2).val := hge; omega
    change (x2.val + (4294967296 - 2147483647)) % 4294967296 < 2147483647
    omega
  · refine ⟨UScalar.cast .U32 x2, by simp only [Aeneas.Std.bind_ok], ?_⟩
    have hlt' : (UScalar.cast .U32 x2).val < AspisV2Prover.aspis_core.field.P.val := lt_of_not_ge hge
    omega

theorem m31_mul_canon' {a b z : M31} (h : M31.mul a b = Result.ok z) :
    z.val < 2147483647 := by
  obtain ⟨z', hz', cz'⟩ := m31_mul_canon a b
  rw [hz', Result.ok.injEq] at h; subst h; exact cz'

theorem m31_one_lt : M31.ONE.val < 2147483647 := by
  unfold M31.ONE; decide

theorem m31_pow_canon (x : M31) (exp : Std.U64) :
    ∀ z, M31.pow x exp = Result.ok z → z.val < 2147483647 := by
  intro z hz
  unfold M31.pow M31.pow_loop at hz
  refine loop_inv_nat
    (fun s : Std.U64 × M31 × M31 => M31.pow_loop.body s.1 s.2.1 s.2.2)
    (fun s => s.1.val)
    (fun s => s.2.2.val < 2147483647)
    (fun r => r.val < 2147483647)
    ?_ exp.val (exp, x, M31.ONE) le_rfl m31_one_lt z hz
  rintro ⟨e, b, acc⟩ hacc
  constructor
  · rintro ⟨e', b', acc'⟩ hbody
    unfold M31.pow_loop.body at hbody
    split_ifs at hbody with hgt
    · have hgt' : 0 < e.val := hgt
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨acc1, hacc1, hbody⟩ := bind_ok_iff hbody
      obtain ⟨base1, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl⟩
      have hacc1_lt : acc1.val < 2147483647 := by
        split_ifs at hacc1
        · exact m31_mul_canon' hacc1
        · rw [Result.ok.injEq] at hacc1; subst hacc1; exact hacc
      have hshr : (Std.U64.wrapping_shr e 1#u32).val = e.val / 2 := by
        change (e.bv.ushiftRight (1 % 64)).toNat = _
        rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      exact ⟨hacc1_lt, by dsimp only; rw [hshr]; omega⟩
    · simp only [Result.ok.injEq] at hbody; cases hbody
  · intro r hbody
    unfold M31.pow_loop.body at hbody
    split_ifs at hbody with hgt
    · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq] at hbody
      cases hbody
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hacc

theorem m31_try_inv_canon (x : M31) (z : M31)
    (h : M31.Insts.Aspis_coreR0ScalarCodeField.try_inv x = Result.ok (some z)) :
    z.val < 2147483647 := by
  unfold M31.Insts.Aspis_coreR0ScalarCodeField.try_inv at h
  obtain ⟨b, _, h⟩ := bind_ok_iff h
  split_ifs at h
  · simp only [Result.ok.injEq] at h; cases h
  · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
    obtain ⟨m, hm, h⟩ := bind_ok_iff h
    simp only [Result.ok.injEq, Option.some.injEq] at h; subst h
    exact m31_pow_canon _ _ m hm

end V2.NKWallet.Arith.Pin9ProverHelpers
