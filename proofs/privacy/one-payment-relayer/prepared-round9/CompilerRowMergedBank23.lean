import CompilerRowMergeRead23
import PartialWriterAgreeS7Core
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- The compiler's semantic (merged) c1 bank agrees with the stable bank view `bankWord9` on the
rows 864..1023 (the value auxiliary block lives in rows 1008..1023).  The bank views are the
postwriter banks: both emitted partial-bit writes are applied at the same base to raw banks that
agree on these rows, and the written bits come from the same partial cell. -/
theorem semantic_cell_eq_bank23 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hs : CompilationStorage c) :
    ∀ i, i<16 → ∀ r, 864 ≤ r → r<1024 →
      ((c.semantic_c1.c1[i]!).val[r]!)=bankWord9 c i r := by
  obtain ⟨w,p,sb0,mb0,base,⟨pt,st,lt,m,limit,hparts,hi,hloop,hcheck,hmerge,hst,hl,hm⟩,hbase,hws,hwm⟩ := hs
  have hb1008 : base = 1008#usize := partial_base_valueS7 platform base hbase
  subst hb1008
  have cell : ∀ i, i < 16 → ∀ r, 864 ≤ r → (sb0[i]!).val[r]! = (mb0[i]!).val[r]! := by
    intro i hi16 r hr
    by_cases hr2 : r < 1024
    · have e1 := columns_read m _ hm i hi16 r hr2
      have e2 := merge_copy_read23 platform st lt m hmerge (i*1024+r) (by omega)
      have e3 := columns_read st _ hst i hi16 r hr2
      have hin : ¬ (544 ≤ (i*1024+r) % 1024 ∧ (i*1024+r) % 1024 < 864) := by omega
      rw [if_neg hin] at e2
      rw [e1,e2,e3]
    · have l1 := PartialWriterAgreeS7Core.columns_length st sb0 hst i hi16
      have l2 := PartialWriterAgreeS7Core.columns_length m mb0 hm i hi16
      have g1 : (sb0[i]!).val[r]! = default := by
        rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; rfl
      have g2 : (mb0[i]!).val[r]! = default := by
        rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; rfl
      rw [g1,g2]
  have ag0 : PartialWriterAgreeS7Core.Agree 864 sb0 mb0 :=
    ⟨fun i hi16 => by
      rw [PartialWriterAgreeS7Core.columns_length st sb0 hst i hi16,
        PartialWriterAgreeS7Core.columns_length m mb0 hm i hi16],
     fun i r hi16 hr => cell i hi16 r hr⟩
  have ag := PartialWriterAgreeS7Core.write_partial_bits_agree1008 platform 864 (by omega)
    sb0 mb0 c.trace.stable.c1 c.semantic_c1.c1 (cell 2 (by omega) 1014 (by omega)) ag0 hws hwm
  intro i hi16 r hr1 hr2
  unfold bankWord9 registryBankKind
  have hk : intendedLate r = false := by unfold intendedLate; simp; omega
  rw [hk]
  simp only [Bool.false_eq_true,↓reduceIte,bankByKind]
  exact (ag.2 i r hi16 hr1).symm

#print axioms semantic_cell_eq_bank23
end I2
