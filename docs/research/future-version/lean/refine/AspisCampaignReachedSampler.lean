import AspisCampaignNativeSamplerReplay
import AspisCampaignInitialRowCoverage
import AspisCampaignOpeningActualReplay

set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Bind congruence visits only values actually returned by the common operation. -/
theorem reached_bind {α β : Type} (m : Result α) (f g : α → Result β)
    (h : ∀ a, m = .ok a → f a = g a) :
    (m >>= f) = (m >>= g) := by
  cases m using Result.cases with
  | ret a => simpa only [bind_tc_eq,bind_ok] using h a rfl
  | div => simp only [bind_tc_eq,bind_div]
  | vis i k =>
    cases i
    simp only [bind_tc_eq,bind_vis]
    congr 1
    funext x
    exact PEmpty.elim x

/-- The native transcript before record n, with an arbitrary initial digest. -/
def reachedState (H : Oracle) (p : r1_wire.Prefix) (initial : State) (n : Nat) :
    SemanticTranscript.T :=
  ⟨bytesOf (SemanticTranscript.recordState H p n initial),(),SemanticTranscript.byteRow n⟩

theorem reached_next (H : Oracle) (p : r1_wire.Prefix) (initial : State)
    (n : Nat) (hn : n ≤ 26) :
    SemanticTranscript.next H (reachedState H p initial n)
      (SemanticTranscript.byteRow n) (SemanticTranscript.recordAt p (SemanticTranscript.byteRow n)) =
      reachedState H p initial (n+1) := by
  have hv := SemanticTranscript.byteRow_val n (by omega)
  have hs : U8.wrapping_add (SemanticTranscript.byteRow n) 1#u8 =
      SemanticTranscript.byteRow (n+1) := by
    apply UScalar.val_eq_imp
    rw [U8.wrapping_add_val_eq,hv,SemanticTranscript.byteRow_val (n+1) (by omega)]
    simp only [UScalar.size_def,show (1#u8).val = 1 from rfl]
    change (n+1)%256 = n+1
    exact Nat.mod_eq_of_lt (by omega)
  simp only [SemanticTranscript.next,reachedState,FinalRows.state_roundtrip,
    SemanticTranscript.recordAt_bytes,hv,hs,SemanticTranscript.recordState,
    SemanticTranscript.recordStep]

/-- Extend round 13 to row zero and use the same native input on both sides.
The log remains the completed model log, for every outcome. -/
theorem reached_samplers
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      let initial := H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
        (Messages.rootState (codecModelBytes proof)))
      let J := replayOracle (SourceObservations.modelRun D input H).1
      ∀ n, n ≤ 26 →
        let t := reachedState H source.2 initial n
        let vr : r1_wire.ValidatedRecord :=
          ⟨SemanticTranscript.byteRow n,SemanticTranscript.recordAt source.2 (SemanticTranscript.byteRow n)⟩
        r1_wire.SemanticTranscript.semantic_validated (dig J) t vr =
          r1_wire.SemanticTranscript.semantic_validated (dig H) t vr ∧
        r1_wire.SemanticTranscript.circle_validated (dig J) t vr =
          r1_wire.SemanticTranscript.circle_validated (dig H) t vr := by
  obtain ⟨mpub,hpub,hs⟩ := native_samplers_model_replay ContractNe D pub proof input scratch source image cut
  obtain ⟨mpub',hpub',ht⟩ := native_record_state_replay ContractNe D pub proof input scratch source image cut
  have ep := Option.some.inj (Result.ok_injective (hpub'.symm.trans hpub))
  subst mpub'
  refine ⟨mpub,hpub,?_⟩
  dsimp only
  intro n hn
  by_cases lo : 1 ≤ n
  · have hr := hs H n lo hn
    have et : nativeRecordTranscript (replayOracle (SourceObservations.modelRun D input H).1)
        mpub proof source.2 n = nativeRecordTranscript H mpub proof source.2 n := by
      unfold nativeRecordTranscript
      rw [ht H n lo hn]
    dsimp only at hr
    rw [et] at hr
    exact hr
  · have hz : n = 0 := by omega
    subst n
    obtain ⟨m,hp,hc⟩ := native_initial_row_covered ContractNe D pub proof input scratch source image cut H
    have ep := Option.some.inj (Result.ok_injective (hp.symm.trans hpub))
    subst m
    have hb := PinnedProgramAgreement.eval_of_trace_agreement
      (p := (SemanticTranscript.sample_block_validated
        ⟨bytesOf (H (RawTranscriptFrameBytes.publicInit mpub.pubBytes
          (Messages.rootState (codecModelBytes proof)))),(),0#u8⟩
        0#u8 (SemanticTranscript.recordAt source.2 0#u8)).program)
      (H := replayOracle (SourceObservations.modelRun D input H).1) (K := H)
      (by
        intro pair hp
        exact model_recorded_answer D input H pair.1 ⟨pair.2,hc pair hp⟩)
    have hb' := congrArg Prod.snd hb
    simp only [DigCode.eval_value,SemanticTranscript.sample_block_source] at hb'
    change r1_wire.SemanticTranscript.semantic_validated _ _ _ = _ ∧
      r1_wire.SemanticTranscript.circle_validated _ _ _ = _
    constructor <;>
      simp only [r1_wire.SemanticTranscript.semantic_validated,
        r1_wire.SemanticTranscript.circle_validated,reachedState,
        SemanticTranscript.recordState,show SemanticTranscript.byteRow 0 = 0#u8 from rfl,
        r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,
        bind_tc_eq,bind_ok,hb']

#print axioms reached_bind
#print axioms reached_next
#print axioms reached_samplers
end AspisCampaign.SemanticCode
end
