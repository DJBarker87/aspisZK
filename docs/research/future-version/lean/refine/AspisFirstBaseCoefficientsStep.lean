import AspisFirstCanonicalPush
import AspisGeometryNoWrap

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstBaseCoefficientLimb (c : Array aspis_core.field.QM31 4#usize) (k j : Fin 4) : U64 :=
  core.convert.num.FromU64U32.from ((firstQArray (c.val[k.val]'(by simp))).val[j.val]'(by simp))

theorem first_widen_word (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  have he : core.convert.num.FromU64U32.from x = UScalar.cast .U64 x := by
    simp only [core.convert.num.FromU64U32.from,UScalar.cast]
  rw [he,U32.cast_U64_val_eq]

theorem first_base_coefficient_limb_bound (c : Array aspis_core.field.QM31 4#usize)
    (hc : ∀ k : Fin 4, CanonQM31 (c.val[k.val]'(by simp))) (k j : Fin 4) :
    (firstBaseCoefficientLimb c k j).val < P := by
  unfold firstBaseCoefficientLimb
  rw [first_widen_word]
  have h := hc k
  rcases j with ⟨j,hj⟩
  interval_cases j
  · simpa [firstQArray,CanonM31] using h.1.1
  · simpa [firstQArray,CanonM31] using h.1.2
  · simpa [firstQArray,CanonM31] using h.2.1
  · simpa [firstQArray,CanonM31] using h.2.2

def firstBaseCoefficientBlock (l : Array U64 16#usize) (row : aspis_core.field.QM31) (k : Usize) : Array U64 16#usize :=
  let base := Usize.wrapping_mul 4#usize k
  let a := Aeneas.Std.Array.set l base (core.convert.num.FromU64U32.from row.c0.a)
  let b := Aeneas.Std.Array.set a (Usize.wrapping_add base 1#usize) (core.convert.num.FromU64U32.from row.c0.b)
  let c := Aeneas.Std.Array.set b (Usize.wrapping_add base 2#usize) (core.convert.num.FromU64U32.from row.c1.a)
  Aeneas.Std.Array.set c (Usize.wrapping_add base 3#usize) (core.convert.num.FromU64U32.from row.c1.b)

/-- One actual coefficient-copy block; all usize arithmetic follows the
four-row guard. It characterizes all sixteen entries without reducing them. -/
theorem first_base_coefficient_step (c : Array aspis_core.field.QM31 4#usize)
    (l : Array U64 16#usize) (i e : Usize) (hi : i.val < e.val) (he : e.val ≤ 4) :
    ∃ next, next.val = i.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop0.body c ⟨i,e⟩ l =
        Result.ok (.cont (⟨next,e⟩,firstBaseCoefficientBlock l (c.val[i.val]'(by simp; omega)) i)) ∧
      ∀ a b : Fin 4,
        (firstBaseCoefficientBlock l (c.val[i.val]'(by simp; omega)) i).val[4*a.val+b.val]'(by simp; have := a.isLt; have := b.isLt; omega) =
          if a.val = i.val then firstBaseCoefficientLimb c a b
          else l.val[4*a.val+b.val]'(by simp; have := a.isLt; have := b.isLt; omega) := by
  have hm : (Usize.wrapping_mul 4#usize i).val = 4*i.val := by
    apply geometry_small_mul
    change 4*i.val < 4294967296
    omega
  have ha (j : Usize) (hj : j.val ≤ 3) :
      (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) j).val = 4*i.val+j.val := by
    rw [geometry_small_add,hm]
    rw [hm]; omega
  obtain ⟨next,en,ht⟩ := usize_range_next_lt i e hi
  have lc : c.val.length = 4 := by simp
  have ll : l.val.length = 16 := by simp
  have hsize : 65535 < Usize.size := by
    have hh := UScalar.hSize 65535#usize
    simpa only [UScalar.size_UScalarTyUsize,UScalar.ofNatCore_val_eq] using hh
  refine ⟨next,en,?_,?_⟩
  · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop0.body
    simp! only [ht,bind_ok,bind_lift]
    simp (disch := omega) [Array.index_usize,Array.update,Aeneas.Std.Array.set,
      firstBaseCoefficientBlock,hm,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide),Nat.mod_eq_of_lt]
  · intro a b
    have aa := a.isLt
    have bb := b.isLt
    by_cases h : a.val = i.val
    · rcases b with ⟨b,hb⟩
      interval_cases b <;>
        simp (disch := omega) [firstBaseCoefficientBlock,Aeneas.Std.Array.set_val_eq,List.getElem_set,
          firstBaseCoefficientLimb,firstQArray,h,hm,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide),Nat.mod_eq_of_lt]
    · have h0 : 4*i.val ≠ 4*a.val+b.val := by omega
      have h1 : 4*i.val+1 ≠ 4*a.val+b.val := by omega
      have h2 : 4*i.val+2 ≠ 4*a.val+b.val := by omega
      have h3 : 4*i.val+3 ≠ 4*a.val+b.val := by omega
      simp (disch := omega) [firstBaseCoefficientBlock,Aeneas.Std.Array.set_val_eq,List.getElem_set,
        h,hm,ha 1#usize (by decide),ha 2#usize (by decide),ha 3#usize (by decide),h0,h1,h2,h3,Nat.mod_eq_of_lt]

#print axioms first_widen_word
#print axioms first_base_coefficient_limb_bound
#print axioms first_base_coefficient_step
end AspisRefine
