import GuardModelSourceLayout

/-! G2 D coefficient transport, using the existing symbolic S2 permutation
and physical-row equivalence. No enumeration of 1024 rows. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.EarlyRows

 theorem source_tau (j : Fin 1024) : (PTOP.ProtocolRecords.s2Row j).val=tau j.val :=
  PTOP.TracePhysP.s2_transcription j

 theorem source_layout_coefficient_match {Ch : Type} (c : Public Ch)
    (j : Fin 56) (row : Fin 1024) :
    (installSourceLayout c).order ((installSourceLayout c).first j)=physicalRow row ↔
      tau j.val=row.val := by
  change PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row (sourceFirst j))=
    PTOP.TracePhysP.physEquiv row ↔ _
  rw [Equiv.apply_eq_iff_eq,Fin.ext_iff,source_tau]
  rfl

 theorem source_layout_d_coefficient {Ch : Type} (c : Public Ch)
    (j : Fin 56) (row : Fin 1024) :
    PTOP.LateRowsPivot.extraCoefficients (installSourceLayout c).order (installSourceLayout c).first
      (Pi.single (physicalRow row) (1 : QM31)) j = if tau j.val=row.val then 1 else 0 := by
  classical
  change (Pi.single (physicalRow row) (1 : QM31) : Column QM31 10)
    ((installSourceLayout c).order ((installSourceLayout c).first j)) = _
  simp only [Pi.single_apply,source_layout_coefficient_match]

#print axioms source_tau
#print axioms source_layout_coefficient_match
#print axioms source_layout_d_coefficient
end PTOP.GuardModel
