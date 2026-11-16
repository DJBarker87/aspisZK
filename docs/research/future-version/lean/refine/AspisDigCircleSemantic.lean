import AspisDigCircleSampler
import AspisDigSemantic
import AspisDigRuntime

set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep
open CircleMap
attribute [local instance] Classical.propDecidable
abbrev Record := aspis_r1_cost_probe.r1_wire.ValidatedRecord

def circleValue (r : core.result.Result CircleMap.Point Err) :
    core.result.Result (AspisWideTower.WideExact × AspisWideTower.WideExact) Err :=
  match r with | .Ok p => .Ok (widePoint p) | .Err e => .Err e

/-- Both wrapping sites are ordinary addition on every successful circle call. -/
theorem circle_rows_no_wrap (row next : U8)
    (valid : row=25#u8 ∨ row=26#u8) (ordered : row=next) :
    (U8.wrapping_add 160#u8 row).val=160+row.val ∧
      (U8.wrapping_add next 1#u8).val=row.val+1 := by
  have bounded : row.val<96 := by
    rcases valid with h|h <;> simp [h]
  refine ⟨Transcript.absorb_no_wrap row bounded,?_⟩
  rw [←ordered, U8.wrapping_add_val_eq]
  simp only [UScalar.size_def]
  change (row.val+1)%256=row.val+1
  exact Nat.mod_eq_of_lt (by omega)

/-- Whole emitted record domain: invalid circle row and row-order rejection
are explicit. On either circle row the existing model sampler and continuation
state are returned. The record's framed bytes are used exactly as given. -/
theorem circle_validated_model
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (s : State) (next : U8) (record : Record) :
    let self : T := ⟨bytesOf s,(),next⟩
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s record.row.val (record.framed.val.map byteOf))
    let row := if record.row=25#u8 then aspis_core.r0_transcript.CircleRow.First else aspis_core.r0_transcript.CircleRow.Second
    (do let (r,t) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated (dig H) self record
        Result.ok (circleValue r,t)) =
      .ok (if record.row=25#u8 ∨ record.row=26#u8 then
        if record.row=next then
          (.Ok ((selectedSample row (step H a).1).val),
            (⟨bytesOf (step H a).2,(),U8.wrapping_add next 1#u8⟩ : T))
        else (.Err (.RowOrder next record.row),self)
      else (.Err .InvalidRow,self)) := by
  dsimp only
  let self : T := ⟨bytesOf s,(),next⟩
  let a := H (AspisR1.RawTranscriptFrameBytes.absorb s record.row.val (record.framed.val.map byteOf))
  have hb := sample_block_behavior H s next record.row record.framed
  by_cases h25 : record.row=25#u8
  · by_cases hn : record.row=next
    · have hs := hb
      simp only [hn,ite_true] at hs
      obtain ⟨p,hp,hc,ha⟩ := circle_sample_model contract (step H a).1 .First
      simp [UScalar.ofNatCore, aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated,
        aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row,
        aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed,
        h25,hn,←hn,hs.1,core.result.Result.Insts.CoreOpsTry.branch,
        hp,circleValue,ha,self,a]
      <;> simp_all [UScalar.ofNatCore,a]
    · simp only [hn,ite_false] at hb
      simp [UScalar.ofNatCore, aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated,
        aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row,
        aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed,
        h25,hn,hb.1,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        circleValue,self]
      <;> simp_all [UScalar.ofNatCore,a]
  · by_cases h26 : record.row=26#u8
    · by_cases hn : record.row=next
      · have hs := hb
        simp only [hn,ite_true] at hs
        obtain ⟨p,hp,hc,ha⟩ := circle_sample_model contract (step H a).1 .Second
        simp [UScalar.ofNatCore, aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated,
          aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row,
          aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed,
          h25,h26,hn,←hn,hs.1,core.result.Result.Insts.CoreOpsTry.branch,
          hp,circleValue,ha,self,a]
        <;> simp_all [UScalar.ofNatCore,a]
      · simp only [hn,ite_false] at hb
        simp [UScalar.ofNatCore, aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated,
          aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row,
          aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.framed,
          h25,h26,hn,hb.1,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          circleValue,self]
        <;> simp_all [UScalar.ofNatCore,a]
    · simp [UScalar.ofNatCore, aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated,
        aspis_r1_cost_probe.r1_wire.ValidatedRecord.impl.row,h25,h26,circleValue,self]
      <;> split <;> simp_all [UScalar.ofNatCore]

theorem circle_validated_deployed_model
    (contract : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Oracle) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (s : State) (next : U8) (record : Record) :
    let self : T := ⟨bytesOf s,(),next⟩
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s record.row.val (record.framed.val.map byteOf))
    let row := if record.row=25#u8 then aspis_core.r0_transcript.CircleRow.First else aspis_core.r0_transcript.CircleRow.Second
    (do let (r,t) ← aspis_r1_cost_probe.r1_wire.SemanticTranscript.circle_validated
          SolanaDigest.Insts.Aspis_coreDigestDigest32 self record
        Result.ok (circleValue r,t)) =
      .ok (if record.row=25#u8 ∨ record.row=26#u8 then
        if record.row=next then
          (.Ok ((selectedSample row (step H a).1).val),
            (⟨bytesOf (step H a).2,(),U8.wrapping_add next 1#u8⟩ : T))
        else (.Err (.RowOrder next record.row),self)
      else (.Err .InvalidRow,self)) := by
  rw [solana_instance_eq H runtime]
  exact circle_validated_model contract H s next record

#print axioms circle_rows_no_wrap
#print axioms circle_validated_model
#print axioms circle_validated_deployed_model
end AspisRefine.SemanticTranscript
