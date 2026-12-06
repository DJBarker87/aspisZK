import AspisRRBlitzEventReconstruct

/-! Final exact mixed-case interface. The family-preserving simulator comparison
below is an unproved instance obligation, not a security-bound assumption.
It can alternatively be obtained by running the existing swap theorem at each
fixed family and only then averaging over the family. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzEvent
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
  AspisRR.RealAssemble AspisRR.RealSimSplit
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}
variable (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
  [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
  (ctx : Ctx) (law : HonestCall.Law (Draw Secrets Q A Seed))
  (C : Campaign Public Witness Request Publication Q A Ctx)

/-- Exact one-sided family-preserving simulator swap needed on an already
mixed-family RR law. The family is unchanged. A proof of this comparison is
still owed for the intended provider pair and law, with its actual loss. -/
def FamilySimSwapFor (delta : ℚ) : Prop :=
  ∀ test : Secrets → Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
    law.mass (fun d => test d.family (pobservation (pexecution RP E .simulated ctx C d))) ≤
      law.mass (fun d => test d.family (pobservation (pexecution RPL E .simulated ctx C d))) + delta

/-- Composition does not expose family to the campaign: it is only a parameter
of the predicate. The real prover is identified by the same-base equality. -/
theorem family_transport_swap (eps delta : ℚ)
    (hbase : RPL.base = RP.base)
    (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hSwap : FamilySimSwapFor RP RPL E ctx law C delta) :
    FamilyVisibleTransportFor RPL E ctx law C (eps + delta) := by
  intro test
  have hr := hPrivacy test
  have hs := hSwap test
  have he : (fun d : Draw Secrets Q A Seed =>
      test d.family (observation (execution RPL.base E .real ctx C d))) =
      (fun d => test d.family (observation (execution RP.base E .real ctx C d))) := by
    rw [hbase]
  change law.mass (fun d => test d.family (observation (execution RPL.base E .real ctx C d))) ≤ _
  rw [he]
  linarith

variable (V : PublicParser Public Statement Nullifier)
  {W' : Type} (Rel : Public → W' → Prop)

/-- Literal contract bound under family-dependent privacy. Reconstruction is
proved, not assumed. The prior-own-proof term is explicit and unbounded here. -/
theorem contract_real_bound_family (x0 : Public)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hAligned : ∀ d, d ∈ law.weights.map Prod.fst →
      DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C extract) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) :=
  contract_real_boundC RP E V ctx Rel law x0 C extract eps
    (reference_transport_of_family RP E ctx law C eps hPrivacy) hAligned

/-- Includes mixed withheld-only campaigns. It retains exactly the same
privacy/extraction/witness and own-proof terms; it is not a numeric instance. -/
theorem withheld_only_real_bound_family (x0 : Public)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hPrivacy : FamilyVisibleTransportFor RP E ctx law C eps)
    (hAligned : ∀ d, d ∈ law.weights.map Prod.fst →
      DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectWithheldOnly RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C extract) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
  apply le_trans (mass_mono law _ _ ?_)
    (contract_real_bound_family RP E ctx law C V Rel x0 extract eps hPrivacy hAligned)
  rintro d ⟨k, pub, s, h, _⟩
  exact ⟨k, pub, s, h⟩

#check @FamilySimSwapFor
#check @family_transport_swap
#check @contract_real_bound_family
#check @withheld_only_real_bound_family
#print axioms family_transport_swap
#print axioms contract_real_bound_family
#print axioms withheld_only_real_bound_family
end AspisRR.BlitzEvent
