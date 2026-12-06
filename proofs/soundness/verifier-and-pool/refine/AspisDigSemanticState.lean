import AspisDigSemantic
import AspisDigPreparedReaders
import AspisDigSchedule

/-! State projections of successful emitted semantic sampling operations.
These lemmas retain the actual successful source calls, including their row
checks, and impose no state-origin hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1

/-- Inverse representation law on the whole 32-byte source carrier. -/
theorem bytes_stateOfBytes (a : DigestBytes) : bytesOf (FinalRows.stateOfBytes a) = a := by
  obtain ⟨s,hs⟩ := Messages.digest_state_exists a
  rw [← hs, FinalRows.state_roundtrip]

def next (H : Oracle) (self : T) (row : U8) (framed : Slice U8) : T :=
  let a := H (RawTranscriptFrameBytes.absorb (FinalRows.stateOfBytes self.state)
    row.val (codecModelBytes framed))
  { self with
    state := bytesOf (step H a).2
    next_row := U8.wrapping_add self.next_row 1#u8 }

/-- Success forces the exact row check and the exact continuation state;
there is no assumed alignment of the incoming buffer with a model prefix. -/
theorem sample_success (H : Oracle) (self out : T) (row : U8)
    (framed : Slice U8) (block : DigestBytes)
    (h : r1_wire.SemanticTranscript.sample_block_validated (dig H) self row framed =
      .ok (.Ok block,out)) :
    row = self.next_row ∧ out = next H self row framed := by
  have hv := sample_block_behavior_of_state H (FinalRows.stateOfBytes self.state)
    self (bytes_stateOfBytes self.state).symm row framed
  by_cases hr : row = self.next_row
  · simp only [if_pos hr] at hv
    rw [hv.1] at h
    have he := Result.ok_injective h
    exact ⟨hr, (Prod.mk.inj he).2.symm⟩
  · simp only [hr, ite_false] at hv
    rw [hv.1] at h
    have he := Result.ok_injective h
    cases (Prod.mk.inj he).1

/-- Projection of the native semantic_validated producer. Its successful
sampler result is not replaced by an existentially serialized field value. -/
theorem semantic_success (H : Oracle) (self out : T)
    (record : r1_wire.ValidatedRecord) (q : aspis_core.field.QM31)
    (h : r1_wire.SemanticTranscript.semantic_validated (dig H) self record =
      .ok (.Ok q,out)) :
    record.row = self.next_row ∧ out = next H self record.row record.framed := by
  unfold r1_wire.SemanticTranscript.semantic_validated at h
  simp only [r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,
    bind_tc_eq,bind_ok] at h
  split at h
  · have he := Result.ok_injective h
    cases (Prod.mk.inj he).1
  · obtain ⟨⟨r,t⟩,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,lift,bind_tc_eq,bind_ok] at h
      obtain ⟨value,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      have he := Result.ok_injective h
      have hout : t = out := (Prod.mk.inj he).2
      subst out
      exact sample_success H self t record.row record.framed block hr

/-- Both circle rows have the same byte-state transition. InvalidRow,
RowOrder and any sampler abort cannot return a successful circle point. -/
theorem circle_success (H : Oracle) (self out : T)
    (record : r1_wire.ValidatedRecord) (q : aspis_core.circle.SecureCirclePoint)
    (h : r1_wire.SemanticTranscript.circle_validated (dig H) self record =
      .ok (.Ok q,out)) :
    record.row = self.next_row ∧ out = next H self record.row record.framed := by
  unfold r1_wire.SemanticTranscript.circle_validated at h
  simp only [r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,
    bind_tc_eq,bind_ok] at h
  split at h
  · obtain ⟨⟨r,t⟩,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,lift,bind_tc_eq,bind_ok] at h
      obtain ⟨value,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      have he := Result.ok_injective h
      have hout : t = out := (Prod.mk.inj he).2
      subst out
      exact sample_success H self t record.row record.framed block hr
  · obtain ⟨⟨r,t⟩,hr,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok block =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,lift,bind_tc_eq,bind_ok] at h
      obtain ⟨value,_,h⟩ := Relation.bind_ok_inv _ _ _ h
      have he := Result.ok_injective h
      have hout : t = out := (Prod.mk.inj he).2
      subst out
      exact sample_success H self t record.row record.framed block hr
  · have he := Result.ok_injective h
    cases (Prod.mk.inj he).1

#print axioms bytes_stateOfBytes
#print axioms sample_success
#print axioms semantic_success
#print axioms circle_success
end AspisRefine.SemanticTranscript
end
