import AspisDigSemanticState

/-! State-only projections of the emitted successful prefix producers. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

def recordAt (p : r1_wire.Prefix) (row : U8) : Slice U8 :=
  (p.records.val[row.val]?).getD
    (Array.to_slice (Aeneas.Std.Array.empty U8))

theorem validated_record_success (p : r1_wire.Prefix) (row : U8)
    (vr : r1_wire.ValidatedRecord)
    (h : r1_wire.Prefix.validated_record p row = .ok (.Ok vr)) :
    vr = ⟨row,recordAt p row⟩ := by
  unfold r1_wire.Prefix.validated_record r1_wire.Prefix.record at h
  simp only [bind_tc_eq,lift,bind_ok,Aeneas.Std.bind_assoc] at h
  split at h
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  · simp only [bind_tc_eq,bind_ok,Aeneas.Std.bind_assoc] at h
    obtain ⟨raw,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at h
    have he := Result.ok_injective h
    have hv : vr = ⟨row,raw⟩ := (core.result.Result.Ok.inj he).symm
    rw [hv]
    congr 1
    unfold Array.index_usize at hr
    cases hi : p.records.val[row.val]? with
    | none => simp [Array.getElem?_Usize_eq,hi] at hr
    | some value =>
      have heq : value = raw := by simpa [Array.getElem?_Usize_eq,hi] using hr
      simp only [recordAt,hi,Option.getD_some,heq]


#print axioms validated_record_success
end AspisRefine.SemanticTranscript
end
