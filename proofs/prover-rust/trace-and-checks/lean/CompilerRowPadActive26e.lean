import CompilerRowPadActive26d
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- ADOPTED client std row (owner, 16 November 2026, 'all fine on my decission'; contract text in
research:docs/research/100bit-spend-path-20261013/evidence/pin2-replay-20261111/client-externals-pin-3df10bfced17/client-new-rows.md,
section core::slice::{[T]}::sort_unstable): the result is a permutation of the input, non-decreasing under
Ord (precondition: Ord is a total order), no allocation.  Stated at `u16`; used only as a named hypothesis. -/
def StdSortUnstableU16Adopted16Nov : Prop :=
  ∀ (s s' : Slice U16), core.slice.Slice.sort_unstable core.cmp.OrdU16 s = ok s' →
    List.Perm s'.val s.val ∧ List.Pairwise (fun a b => a.val ≤ b.val) s'.val

/-- `Vec::dedup` contract: from each maximal run of consecutive equal elements the first is kept. -/
def dedupFrom26 (a : U16) : List U16 → List U16
  | [] => [a]
  | b :: l => if a = b then dedupFrom26 a l else a :: dedupFrom26 b l

def dedupConsec26 : List U16 → List U16
  | [] => []
  | a :: l => dedupFrom26 a l

/-- ADOPTED client std row (same record, section alloc::vec::{Vec<T,A>}::dedup): removes every element equal
to its retained predecessor; from each maximal run of consecutive equal elements the first is kept; order
preserved; total.  Stated at `u16`; used only as a named hypothesis. -/
def StdVecDedupU16Adopted16Nov : Prop :=
  ∀ (v v' : alloc.vec.Vec U16), alloc.vec.Vec.dedup alloc.alloc.Global core.cmp.PartialEqU16 v = ok v' →
    v'.val = dedupConsec26 v.val

theorem mem_dedupFrom26 (a x : U16) (l : List U16) : x ∈ dedupFrom26 a l ↔ x = a ∨ x ∈ l := by
  induction l generalizing a with
  | nil => simp [dedupFrom26]
  | cons b l ih =>
    by_cases hab : a = b
    · subst hab; simp [dedupFrom26,ih]
    · simp [dedupFrom26,hab,ih] <;> try tauto

theorem mem_dedupConsec26 (x : U16) (l : List U16) : x ∈ dedupConsec26 l ↔ x ∈ l := by
  cases l with
  | nil => simp [dedupConsec26]
  | cons a l => simp [dedupConsec26,mem_dedupFrom26]

theorem array_update_read26 {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α) (a' : Array α n)
    (h : Array.update a i x = ok a') : i.val < a.val.length ∧ a'.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · simp at h
  · rename_i y he
    have hi : i.val < a.val.length := by
      by_contra hn
      have : a.val[i.val]? = none := List.getElem?_eq_none (by omega)
      simp_all [Array.getElem?_Usize_eq]
    refine ⟨hi,?_⟩
    have := Result.ok_injective h
    rw [← this]
    simp

theorem slice_len_val26 {α : Type} (s : Slice α) : (Slice.len s).val = s.val.length := by
  first | exact Slice.len_val s | simp [Slice.length] | simp

theorem active_rows_spec26 (platform : I1.PlatformWord64) (rows : Slice U16) (active : Array Bool 1024#usize)
    (h : active_rows rows = ok active) : ∀ x ∈ rows.val, active.val[x.val]! = true := by
  unfold active_rows active_rows_loop at h
  have key := I1.loop_return_invariant
    (fun p => active_rows_loop.body rows p.1 p.2)
    (fun p => p.2.val ≤ rows.val.length ∧ ∀ j, j < p.2.val → p.1.val[(rows.val[j]!).val]! = true)
    (fun a => ∀ x ∈ rows.val, a.val[x.val]! = true)
    (by
      rintro ⟨a,idx⟩ ⟨hle,hinv⟩ r hr
      dsimp only at hle hinv hr
      unfold active_rows_loop.body at hr
      by_cases hlt : idx < Slice.len rows
      · simp only [hlt,ite_true] at hr
        obtain ⟨i1,hi1,hr⟩ := I1.bind_returns _ _ _ hr
        simp only [lift,bind_ok] at hr
        obtain ⟨a2,ha2,hr⟩ := I1.bind_returns _ _ _ hr
        try simp only [lift,bind_ok] at hr
        have e := Result.ok_injective hr
        subst e
        have hlt' : idx.val < rows.val.length := by
          have := (UScalar.lt_equiv idx (Slice.len rows)).mp hlt
          rw [slice_len_val26] at this; exact this
        have eq := slice_index_read26 rows idx i1 hi1
        have hc : (core.convert.num.FromUsizeU16.from i1).val = i1.val := by
          first | exact cast_usize_val25 i1 | (unfold core.convert.num.FromUsizeU16.from; exact cast_usize_val25 i1)
        obtain ⟨hl2,hs2⟩ := array_update_read26 a _ true a2 ha2
        rw [hc] at hl2 hs2
        have hw : (Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
          rw [Usize.wrapping_add_val_eq]
          have h3 : idx.val < (Slice.len rows).val := (UScalar.lt_equiv idx (Slice.len rows)).mp hlt
          have h4 : (Slice.len rows).val < Usize.size := by scalar_tac
          rw [Nat.mod_eq_of_lt (by simp; omega)]; simp
        refine ⟨by rw [hw]; omega,?_⟩
        intro j hj
        rw [hw] at hj
        rw [hs2,List.getElem!_eq_getElem?_getD]
        by_cases hq : (rows.val[j]!).val = i1.val
        · rw [hq,List.getElem?_set_self hl2]; rfl
        · rw [List.getElem?_set_ne (Ne.symm hq)]
          by_cases hjl : j < idx.val
          · have := hinv j hjl
            rw [List.getElem!_eq_getElem?_getD] at this
            exact this
          · have : j = idx.val := by omega
            subst this
            exact absurd (by rw [← eq]) hq
      · simp only [hlt,ite_false] at hr
        have e := Result.ok_injective hr
        subst e
        intro x hx
        obtain ⟨j,hj,hjx⟩ := List.getElem_of_mem hx
        have : rows.val.length ≤ idx.val := by
          have h3 : ¬ idx.val < (Slice.len rows).val := fun h4 => hlt ((UScalar.lt_equiv idx (Slice.len rows)).mpr h4)
          rw [slice_len_val26] at h3; omega
        have h2 := hinv j (by omega)
        rw [getElem!_pos rows.val j hj,hjx] at h2
        exact h2)
    (Array.repeat 1024#usize false,0#usize) ⟨Nat.zero_le _,by intro j hj; exact absurd hj (by simp)⟩ active h
  exact key

#print axioms active_rows_spec26
end I3
