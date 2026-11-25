import CompilerRowMergeRead23
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- The compiler's semantic (merged) c1 bank agrees with the stable bank view `bankWord9` on the
rows 864..1023 (the value auxiliary block lives in rows 1008..1023). -/
theorem semantic_cell_eq_bank23 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hs : CompilationStorage c) :
    ∀ i, i<16 → ∀ r, 864 ≤ r → r<1024 →
      ((c.semantic_c1.c1[i]!).val[r]!)=bankWord9 c i r := by
  obtain ⟨w,p,pt,st,lt,m,limit,hparts,hi,hloop,hcheck,hmerge,hst,hl,hm⟩ := hs
  intro i hi16 r hr1 hr2
  have e1 := columns_read m _ hm i hi16 r hr2
  have e2 := merge_copy_read23 platform st lt m hmerge (i*1024+r) (by omega)
  have e3 := columns_read st _ hst i hi16 r hr2
  have hin : ¬ (544 ≤ (i*1024+r) % 1024 ∧ (i*1024+r) % 1024 < 864) := by omega
  rw [if_neg hin] at e2
  have hk : intendedLate r = false := by unfold intendedLate; simp; omega
  unfold bankWord9 registryBankKind
  rw [hk]
  simp only [Bool.false_eq_true,↓reduceIte,bankByKind]
  rw [e1,e2,e3]

#print axioms semantic_cell_eq_bank23
end I2
