import Reach38k
import Padding38a
import TypedSpecPivot

#check I3.entry_sumcheck_corollary38
#check I3.execution_facts38
#check I1.i1_target

noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31
open PTOP.EarlyRows PTOP.TypedSpecPivot

/-- Physical row index, with coordinate zero the most significant bit. -/
def rowIndex39 (r : Fin 10 → Bool) : Nat :=
  ∑ i : Fin 10, if r i then 2 ^ (9 - i.val) else 0

/-- Added embedding interface: canonical emitted words map to their natural
    residue and into the model's selected base subfield. -/
structure Embedding39 (F : Type) [Field F] (base : Subfield F) where
  toF : aspis_core.field.M31 → F
  value : ∀ w, CanonM31 w → toF w = (w.val : F)
  base_valued : ∀ w, CanonM31 w → toF w ∈ base

/-- Only trace lanes have compiled counterparts. Lanes 16..25 are zero in
    pre: the execution's later mask-only columns are not part of the compile
    return. Lane 26 is likewise zero here (later helper); 27,28 are zero
    (later g,d). The model performs its own dependent-cell adjustment. -/
def preOf39 {F : Type} [Field F] {base : Subfield F}
    (embedding : Embedding39 F base) (compiled : I1.Compilation) : Columns F 10 :=
  fun l r => if l.val < 16 then
    embedding.toF ((compiled.semantic_c1.c1[l.val]!).val[rowIndex39 r]!)
  else 0

theorem rowIndex39_lt (r : Fin 10 → Bool) : rowIndex39 r < 1024 := by
  have h : rowIndex39 r ≤ ∑ i : Fin 10, 2 ^ (9 - i.val) := by
    unfold rowIndex39
    apply Finset.sum_le_sum
    intro i hi
    split <;> simp
  have hsum : (∑ i : Fin 10, 2 ^ (9 - i.val)) = 1023 := by
    norm_num [Fin.sum_univ_succ]
  omega

/-- The only added premise is the explicitly named canonical-word embedding. -/
theorem hpre_join39 {F : Type} [Field F] (base : Subfield F)
    (embedding : Embedding39 F base) (platform : I1.PlatformWord64)
    (payment : Payment32) (compiled : I1.Compilation)
    (hcompile : CompileReturn32 payment compiled) :
    preOf39 embedding compiled ∈ typedColumns base := by
  intro l hl r
  unfold preOf39
  split
  next h =>
    apply embedding.base_valued
    have inv := inv37_of_compile38 platform payment compiled hcompile l.val h
    have hr : rowIndex39 r < (compiled.semantic_c1.c1[l.val]!).val.length := by
      rw [inv.1]
      exact rowIndex39_lt r
    have hm : (compiled.semantic_c1.c1[l.val]!).val[rowIndex39 r] ∈
        (compiled.semantic_c1.c1[l.val]!).val := List.getElem_mem _
    rw [getElem!_pos (compiled.semantic_c1.c1[l.val]!).val (rowIndex39 r) hr]
    exact inv.2 _ hm
  next h => exact base.zero_mem

#print axioms rowIndex39_lt
#print axioms hpre_join39
#check preOf39
#check PTOP.TypedSpecPivot.typedColumns
end I3
