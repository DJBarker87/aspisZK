import R2LMaterialMarkRows
import Scan
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_prover.state_only_hiding
open PTOP.R2L.Material
attribute [local instance] Classical.propDecidable

private theorem mrw_usize_wrapping_add_val (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 1000000) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b (by omega)

/-- Exact count of inactive rows distinct from `dep` in a 1024-row active mask array. -/
def countInactiveNonDep (active : Array Bool 1024#usize) (dep : Usize) : Nat :=
  (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ dep.val))

private theorem countP_add_countP_not {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

private theorem walk_markRow_spec (platform : I1.PlatformWord64)
    (rows : Slice U16) (hlt : ∀ y ∈ rows.val, y.val < 1024)
    (hrlen : rows.val.length < 100000) :
    ∀ n (active : Array Bool 1024#usize) (idx : Usize),
      idx.val + n = rows.val.length →
      ∃ activeF : Array Bool 1024#usize,
        walk (markRow rows) n active idx = ok activeF ∧
        (∀ r, r < 1024 →
          (activeF.val[r]! = true ↔
            active.val[r]! = true ∨
              ∃ (j : Nat) (hj : j < rows.val.length), idx.val ≤ j ∧ (rows.val[j]'hj).val = r)) := by
  intro n
  induction n with
  | zero =>
    intro active idx hidx
    refine ⟨active, rfl, ?_⟩
    intro r _; constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨j, hj, hj1, _⟩)
      · exact h
      · omega
  | succ m ih =>
    intro active idx hidx
    let rowU16 := rows.val[idx.val]'(by omega)
    have hrow_lt : rowU16.val < 1024 := hlt rowU16 (List.getElem_mem _)
    have hget : Slice.index_usize rows idx = ok rowU16 := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    let rowUsize : Usize := core.convert.num.FromUsizeU16.from rowU16
    have hrowUsize_val : rowUsize.val = rowU16.val := by
      change (BitVec.setWidth System.Platform.numBits rowU16.bv).toNat = rowU16.val
      rw [BitVec.toNat_setWidth]
      exact PlatformWord.mod_two_pow_numBits_of_lt_2_32 (by omega)
    have hupd : ∃ active1 : Array Bool 1024#usize,
        Aeneas.Std.Array.update active rowUsize true = ok active1 ∧
        (∀ r, r < 1024 →
          active1.val[r]! = if r = rowU16.val then true else active.val[r]!) := by
      have hlen_a : active.val.length = 1024 := by
        simp [show (1024#usize).val = 1024 from rfl]
      have hlt_a : rowUsize.val < active.val.length := by omega
      have hupd_eq : Aeneas.Std.Array.update active rowUsize true =
          ok (Aeneas.Std.Array.set active rowUsize true) := by
        unfold Aeneas.Std.Array.update
        simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt_a, Aeneas.Std.Array.set]
      refine ⟨Aeneas.Std.Array.set active rowUsize true, hupd_eq, ?_⟩
      intro r hr
      by_cases hrr : r = rowU16.val
      · subst hrr
        simp [Aeneas.Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set_self,
          hrowUsize_val, hlen_a, hr]
      · have hne : rowUsize.val ≠ r := by omega
        simp [hrr, Aeneas.Std.Array.set, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hne]
    obtain ⟨active1, hupd, hactive1⟩ := hupd
    have hidx1 := mrw_usize_wrapping_add_val platform idx 1#usize (by simp; omega)
    obtain ⟨activeF, hrec, hspec⟩ := ih active1 (Std.Usize.wrapping_add idx 1#usize)
      (by rw [hidx1]; simp; omega)
    refine ⟨activeF, ?_, ?_⟩
    · unfold walk markRow
      simp only [hget, bind_ok, lift]
      rw [hupd]; simp only [bind_ok]; exact hrec
    · intro r hr
      rw [hspec r hr, hactive1 r hr]
      constructor
      · rintro (h | ⟨j, hj, hj1, hj3⟩)
        · by_cases hrr : r = rowU16.val
          · exact Or.inr ⟨idx.val, by omega, le_refl _, hrr.symm⟩
          · simp only [hrr, ↓reduceIte] at h; exact Or.inl h
        · exact Or.inr ⟨j, hj, by rw [hidx1] at hj1; simp at hj1; omega, hj3⟩
      · rintro (h | ⟨j, hj, hj1, hj3⟩)
        · by_cases hrr : r = rowU16.val
          · left; simp only [hrr, ↓reduceIte]
          · left; simp only [hrr, ↓reduceIte, h]
        · by_cases hji : j = idx.val
          · subst hji; left; rw [← hj3]; split
            · rfl
            · contradiction
          · right; exact ⟨j, hj, by rw [hidx1]; simp; omega, hj3⟩

/-- Generic active-row marking & inactive-non-dep count theorem for any set `S ⊆ 1..1023`. -/
theorem active_rows_mark_set_count (platform : I1.PlatformWord64)
    (rows2 : alloc.vec.Vec U16) (S : List Nat)
    (hS_nodup : S.Nodup) (hS_lt : ∀ r ∈ S, r < 1024) (hS_no0 : 0 ∉ S)
    (hrows2_mem : ∀ y : U16, y ∈ rows2.val ↔ y.val ∈ S)
    (hrows2_len : rows2.val.length < 100000) :
    ∃ active : Array Bool 1024#usize,
      walk (markRow (alloc.vec.Vec.deref rows2)) (Slice.len (alloc.vec.Vec.deref rows2)).val
        (Array.repeat 1024#usize false) 0#usize = ok active ∧
      active.val[0]! = false ∧
      countInactiveNonDep active 0#usize = 1023 - S.length := by
  have hrows2_lt : ∀ y ∈ rows2.val, y.val < 1024 := fun y hy =>
    hS_lt y.val ((hrows2_mem y).mp hy)
  have hderef : (alloc.vec.Vec.deref rows2).val = rows2.val := by
    simp [alloc.vec.Vec.deref]
  have hderef_len : (Slice.len (alloc.vec.Vec.deref rows2)).val = rows2.val.length := by
    have h1 : (Slice.len (alloc.vec.Vec.deref rows2)).val = (alloc.vec.Vec.deref rows2).val.length := by
      simp [Slice.len]
    rw [h1, hderef]
  have h0add : (0#usize).val + (Slice.len (alloc.vec.Vec.deref rows2)).val =
      (alloc.vec.Vec.deref rows2).val.length := by
    rw [hderef_len, hderef]; exact Nat.zero_add _
  obtain ⟨active, hwalk, hactive_spec⟩ := walk_markRow_spec platform (alloc.vec.Vec.deref rows2)
    (by simpa [hderef] using hrows2_lt) (by simpa [hderef] using hrows2_len)
    (Slice.len (alloc.vec.Vec.deref rows2)).val
    (Array.repeat 1024#usize false) 0#usize h0add
  have hactive_iff : ∀ r, r < 1024 → (active.val[r]! = true ↔ r ∈ S) := by
    intro r hr
    rw [hactive_spec r hr]
    have hrep : (Array.repeat 1024#usize false).val[r]! = false := by
      have hrv : (Array.repeat 1024#usize false).val = List.replicate 1024 false := by
        simp [Array.repeat]
      rw [hrv, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      simp [hr]
    simp only [hrep, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨j, hj, _, rfl⟩
      exact (hrows2_mem _).mp (by rw [← hderef]; exact List.getElem_mem _)
    · intro hmem
      let y : U16 := ⟨BitVec.ofNat 16 r⟩
      have hyv : y.val = r := by
        change (BitVec.ofNat 16 r).toNat = r
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have hy : y ∈ (alloc.vec.Vec.deref rows2).val := by
        rw [hderef]; exact (hrows2_mem y).mpr (by rw [hyv]; exact hmem)
      obtain ⟨j, hj, hyj⟩ := List.mem_iff_getElem.mp hy
      exact ⟨j, hj, Nat.zero_le _, by rw [hyj, hyv]⟩
  have hactive0 : active.val[0]! = false := by
    apply Bool.eq_false_iff.mpr
    intro h0
    exact hS_no0 ((hactive_iff 0 (by omega)).mp h0)
  have hcount : countInactiveNonDep active 0#usize = 1023 - S.length := by
    unfold countInactiveNonDep
    have hcongr : (List.range 1024).countP (fun r => !active.val[r]! && decide (r ≠ (0#usize).val)) =
        (List.range 1024).countP (fun r => !decide (r ∈ S) && decide (r ≠ 0)) := by
      apply List.countP_congr
      intro r hr
      rw [List.mem_range] at hr
      have hb : active.val[r]! = decide (r ∈ S) := by
        by_cases hmem : r ∈ S
        · simp [hmem, (hactive_iff r hr).mpr hmem]
        · have hf : active.val[r]! = false := by
            apply Bool.eq_false_iff.mpr; intro ht; exact hmem ((hactive_iff r hr).mp ht)
          simp [hmem, hf]
      rw [hb]; rfl
    rw [hcongr]
    have htot : (List.range 1024).countP (fun r => decide (r ∈ S)) = S.length := by
      have hfilt : ((List.range 1024).filter (fun r => decide (r ∈ S))).length = S.length := by
        apply List.Perm.length_eq
        refine (List.perm_ext_iff_of_nodup
          (List.Nodup.filter _ List.nodup_range) hS_nodup).mpr ?_
        intro r
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
        exact hS_lt r
      rw [List.countP_eq_length_filter, hfilt]
    have hsplit : List.range 1024 = 0 :: List.range' 1 1023 := by
      rw [List.range_eq_range', List.range'_succ]
    have h0_not : (List.range 1024).countP (fun r => !decide (r ∈ S) && decide (r ≠ 0)) +
        (List.range 1024).countP (fun r => decide (r ∈ S)) + 1 = 1024 := by
      rw [hsplit, List.countP_cons, List.countP_cons]
      have h0a : (!decide (0 ∈ S) && decide (0 ≠ 0)) = false := by simp
      have h0b : decide (0 ∈ S) = false := by simp [hS_no0]
      rw [h0a, h0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcongr2 : (List.range' 1 1023).countP (fun r => !decide (r ∈ S) && decide (r ≠ 0)) =
          (List.range' 1 1023).countP (fun r => !decide (r ∈ S)) := by
        apply List.countP_congr
        intro r hr; rw [List.mem_range'] at hr; rcases hr with ⟨i, _, rfl⟩
        simp
      rw [hcongr2]
      have hcomp := countP_add_countP_not (fun r => decide (r ∈ S)) (List.range' 1 1023)
      simp only [List.length_range'] at hcomp
      omega
    omega
  exact ⟨active, hwalk, hactive0, hcount⟩

#print axioms active_rows_mark_set_count

end PTOP.R2L.Glue
