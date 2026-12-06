import R2LCompileBCoefficients
import R2LCompileBSourceTerminal
import ValidJoin47c

noncomputable section
namespace PTOP.R2L.CompileB
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open PTOP.Satisfier
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-- The full physical/coefficient row correspondence, with no finite table. -/
theorem coefficient_row_chart (j : Fin 1024) :
    I3.rowBits42 ⟨PVSim.SourceGuard.rowPerm j.val, PVSim.SourceGuard.rowPerm_bound _⟩ =
      PTOP.TracePhysP.coefficientChart j := by
  rw [I3.rowBits42_physical47]
  change PTOP.TracePhysP.physEquiv _ = PTOP.TracePhysP.coefficientChart j
  change PTOP.TracePhysP.physEquiv _ =
    PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row j)
  congr 1
  apply Fin.ext
  exact (Compile.row_permutation_model j.val).trans (PTOP.TracePhysP.s2_transcription j).symm

/-- All 56 exact emitted converted coefficients on arbitrary field columns. -/
theorem source_coefficients_record (platform : I1.PlatformWord64)
    (raw : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22) :
    I3.PublicCoefficients42
      (PTOP.LateRowsPivot.extraCoefficients (Compile.publicTemplate raw).order
        (Compile.publicTemplate raw).first) transport.Variant.S2 := by
  intro column i
  have hs := coefficients_s2_spec aspis_core.field.QM31.Insts.CoreMarkerCopy platform
    (I3.coefficientRows42 column)
  rw [I3.emittedCoefficients42_of_ok transport.Variant.S2 column _ hs]
  have hr := congrArg absQM31
    (s2_coefficients_read (I3.coefficientRows42 column) ⟨i.val, by omega⟩)
  simp only [Array.getElem!_Nat_eq] at hr
  rw [hr]
  have hc := I3.emittedArray42_cell
    (fun r : Fin 1024 => column (I3.rowBits42 r)) 1024#usize rfl
    ⟨PVSim.SourceGuard.rowPerm i.val,PVSim.SourceGuard.rowPerm_bound _⟩
  change absQM31 ((I3.emittedArray42
    (fun r : Fin 1024 => column (I3.rowBits42 r)) 1024#usize rfl)[PVSim.SourceGuard.rowPerm i.val]!) = _
  rw [hc, coefficient_row_chart ⟨i.val, by omega⟩]
  rfl

/-- Source-backed ordinary record suppliers for every existing candidate.
There is no exported fixture identity and no compile-return hypothesis here;
all three static fields have source-selected meanings independent of payment. -/
theorem source_model_oracle_record (i : Compile.Inputs) (p : I3.Payment32)
    (c : I1.Compilation) (platform : I1.PlatformWord64) :
    I3.OraclePublicRecord42 (Compile.sourceModel i p c).g transport.Variant.S2 :=
  ⟨Native.weights_record, Native.shift_coordinates, source_coefficients_record platform i.raw⟩

#print axioms coefficient_row_chart
#print axioms source_coefficients_record
#print axioms source_model_oracle_record
end PTOP.R2L.CompileB
end
