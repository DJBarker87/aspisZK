import E2EHarvestRichOpeningSamples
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

open OraclePortCompactDraft AspisRefine.Relation
attribute [local irreducible] causalState

theorem matched_block (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H K : Oracle) (mpub : Semantic.ModelPublic) (b : Bytes) (p : Parsed)
    (hb : ParseFact_rowBounds b p)
    (eq : Messages.transcript D X mpub b p K 40 = Messages.transcript D X mpub b p H 40)
    (raw : rawAgreement H K mpub b p) (j : Nat) (lo : 0 < j) (hi : j < 31) :
    causalBlock K mpub b p j = causalBlock H mpub b p j := by
  have tr := transcript_take D X mpub b p K j (40-j)
  have tr' := transcript_take D X mpub b p H j (40-j)
  rw [show j+(40-j)=40 by omega,eq] at tr
  rw [show j+(40-j)=40 by omega] at tr'
  have st := transcript_causal_state D X mpub b p K hb j (by omega)
  rw [tr.symm.trans tr',transcript_causal_state D X mpub b p H hb j (by omega)] at st
  have block := (raw.2.1 j hi).2
  rw [absorbedAt,ite_eq_right (by omega : j ≠ 0)] at block
  unfold causalBlock
  rw [← st,block]

theorem samples_equal (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H K : Oracle) (pub : Join.Public) (mpub : Semantic.ModelPublic)
    (proof : Slice U8) (source : verifier.View × r1_wire.Prefix) (x y : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hsource : packedBufferedParsePath proof source)
    (hx : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok x))
    (hy : r1_semantic.verify_unobserved (dig K) pub source.1.semantic () = .ok (.Ok y))
    (eq : Messages.transcript D X mpub (codecModelBytes proof) (abstractPackedParsed proof source) K 40 =
      Messages.transcript D X mpub (codecModelBytes proof) (abstractPackedParsed proof source) H 40)
    (raw : rawAgreement H K mpub (codecModelBytes proof) (abstractPackedParsed proof source)) :
    preparedSamples (dig K) y source.1 () = preparedSamples (dig H) x source.1 () := by
  obtain ⟨g,k,a,z,cg,ck,ca,cz,eg,ek,ea,ez,run⟩ :=
    samples_from_tail D X H pub mpub proof source x hpub hsource hx
  obtain ⟨u,v,m,n,cu,cv,cm,cn,eu,ev,em,en,run'⟩ :=
    samples_from_tail D X K pub mpub proof source y hpub hsource hy
  have block := matched_block D X H K mpub _ _ (parsed_row_bounds _ _ (packed_parsed proof source hsource)) eq raw
  rw [block 27 (by decide) (by decide)] at eu
  rw [block 28 (by decide) (by decide)] at ev
  rw [block 29 (by decide) (by decide)] at em
  rw [block 30 (by decide) (by decide)] at en
  rw [run,run',Relation.absE_injective_on u g cu cg (eu.trans eg.symm),
    Relation.absE_injective_on v k cv ck (ev.trans ek.symm),
    Relation.absE_injective_on m a cm ca (em.trans ea.symm),
    Relation.absE_injective_on n z cn cz (en.trans ez.symm)]
  exact tail_equal D X H K mpub proof source hsource eq g k a z

theorem prepared_equal (H K : Oracle) (v : verifier.View) (x : r1_semantic.Verified Unit)
    (same : preparedSamples (dig K) x v () = preparedSamples (dig H) x v ())
    (scratch : PrepareWeights) :
    verifier.Prepared.new (dig K) x v () scratch = verifier.Prepared.new (dig H) x v () scratch := by
  rw [prepared_new_split,prepared_new_split,same]
  rfl

#print axioms matched_block
#print axioms samples_equal
#print axioms prepared_equal

end AspisE2E.PortH.G1.Labelled
