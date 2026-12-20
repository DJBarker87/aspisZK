import E2EHarvestRichPreparedAgreement
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.Relation
def matchedPreparation (H : Oracle) (c : EntryContext) (log : Log Bytes State) : Prop :=
  let K := OracleProgramReplay.oracleOf log
  ∀ (s : Statement) (pub : Join.Public) (proof : Slice U8) (v : verifier.View) (p : r1_wire.Prefix),
    callerInputs c = .ok (.Ok (s,pub,proof)) → packedParsePath proof (v,p) →
    ∀ x y, r1_semantic.verify_unobserved (dig H) pub v.semantic () = .ok (.Ok x) →
      r1_semantic.verify_unobserved (dig K) pub v.semantic () = .ok (.Ok y) →
      preparedSamples (dig K) y v () = preparedSamples (dig H) x v () ∧
      (x = y → ∀ scratch, verifier.Prepared.new (dig K) y v () scratch =
        verifier.Prepared.new (dig H) x v () scratch)

theorem preparation_of_agreement (D : LiteralByteProtocol.Decoder) (d : Input)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (tr : matchedTranscript D d H c log) (raw : matchedRaw H c log) :
    matchedPreparation H c log := by
  unfold matchedPreparation
  intro K s pub proof v p ci path x y hx hy
  obtain ⟨_,mpub,hpub,e⟩ := tr s pub proof v p ci path
  obtain ⟨other,publicEq,reads⟩ := raw s pub proof v p ci path
  have eq : other = mpub := Option.some.inj (Result.ok_injective (publicEq.symm.trans hpub))
  subst other
  let X := (AspisRows40.Protocol.protocol D).extract
  have sam := samples_equal D X H K pub mpub proof (v,p) x y hpub
    ((packed_buffered_path_iff proof (v,p)).mpr path) hx hy (e X) reads
  refine ⟨sam,?_⟩
  rintro rfl
  exact prepared_equal H K v x sam

#print axioms preparation_of_agreement

end AspisE2E.PortH.G1.Labelled
