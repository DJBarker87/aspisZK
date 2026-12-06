import AspisDigScalarModel
import AspisSamplerCanonical
import AspisRelationRound

/-! Source success constructed from mathematical sampler and relation values.
No source success hypothesis, allocation premise or collision event is needed
for these local helpers. Caller coefficient/canonicality domains stay visible. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConv
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Transcript AspisRefine.Relation
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames

/-- Every scalar model value, for either mode, is returned by the source with
exactly the model continuation state. This includes the gamma/nonzero row. -/
theorem scalar_model_converse (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) (nonzero : Bool) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    ∃ q, transcript.Transcript.scalar (dig H) ⟨bytesOf s,()⟩ row payload nonzero =
        .ok (q,(⟨bytesOf (step H a).2,()⟩ : T)) ∧
      absE q = (if nonzero then R0C.ModuloField.gamma (step H a).1
        else R0C.ModuloField.ordinary (step H a).1) := by
  dsimp only
  have h := scalar_model H s row bounded payload nonzero
  obtain ⟨⟨q,t⟩,hq,ht⟩ := bind_ok_inv _ _ _ h
  have eq := Result.ok_injective ht
  have heq := congrArg Prod.snd eq
  dsimp only at heq
  have hv := congrArg Prod.fst eq
  dsimp only at hv
  exact ⟨q,by simpa only [heq] using hq,hv⟩

theorem scalar_k_model_converse (H : Oracle) (s : State) (row : U8)
    (bounded : row.val < 96) (payload : Slice U8) :
    let a := H (AspisR1.RawTranscriptFrameBytes.absorb s row.val
      (AspisR1.RawTranscriptFrameBytes.lengthBytes payload.val.length ++ payload.val.map byteOf))
    ∃ q, transcript.Transcript.scalar_k (dig H) ⟨bytesOf s,()⟩ row payload =
        .ok (q,(⟨bytesOf (step H a).2,()⟩ : T)) ∧
      absQM31 q = R0P.SemSource.qm31Sample (step H a).1 := by
  dsimp only
  have h := scalar_k_model H s row bounded payload
  obtain ⟨⟨q,t⟩,hq,ht⟩ := bind_ok_inv _ _ _ h
  have eq := Result.ok_injective ht
  have heq := congrArg Prod.snd eq
  dsimp only at heq
  have hv := congrArg Prod.fst eq
  dsimp only at hv
  exact ⟨q,by simpa only [heq] using hq,hv⟩

/-- The forward relation lemma is already an exact success/error split.
Its converse constructs the actual native result, not merely its abstraction. -/
theorem relation_round_converse (b : Slice U8) (c : Fin 7 → AspisWideTower.WideExact)
    (bytes : Coefficients b c) (alpha claim : aspis_core.field.wide_exact.WideExact)
    (ca : CanonE alpha) (cc : CanonE claim) (round : Usize)
    (boundary : AspisR1.TwoRoundComparison.boundary (AspisR1.OpeningPolynomialView.polynomial c) =
      AspisR1.RoundPairing.quarter * absE claim) :
    ∃ z, verifier.finish_relation_round b alpha claim round = .ok (.Ok z) ∧
      CanonE z ∧ absE z = (AspisR1.OpeningPolynomialView.polynomial c).eval (absE alpha) := by
  obtain ⟨z,cz,ez,hz⟩ := finish_relation_round_refines b c bytes alpha claim ca cc round
  exact ⟨z,by simpa only [ite_eq_left boundary] using hz,cz,ez⟩

#check scalar_model_converse
#print axioms scalar_model_converse
#check scalar_k_model_converse
#print axioms scalar_k_model_converse
#check relation_round_converse
#print axioms relation_round_converse
end AspisBlitzRustConv
