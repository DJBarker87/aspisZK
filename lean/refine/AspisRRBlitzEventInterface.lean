import AspisRRBlitzEventPartition
import AspisRRRealAssemble

set_option autoImplicit false
namespace AspisRR.BlitzEvent
attribute [local instance] Classical.propDecidable
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

/-- Named payment fields. `identity` must contain every additional field whose
change makes a new spend statement (e.g. active inputs/outputs/asset/anchor).
The concrete instance must pin these projections to serialized payment bytes. -/
structure PaymentFields (Destination FeePayout Digest Pool Domain Identity : Type) where
  destination : Destination
  amount : Nat
  fee : Nat
  feePayout : FeePayout
  deliveryDigest : Digest
  anchorSequence : Nat
  pool : Pool
  domain : Domain
  identity : Identity

/-- Minimal semantic interface, not an instance proof. `accepted H p` must be
instantiated by the actual verifier, `active` by actual nonpadding spend inputs,
and `fields` by the contract payment fields (not by V itself). -/
structure FaithfulParser
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier) {Fields : Type}
    (accepted : (Q → A) → Publication → Prop) (fields : Public → Fields)
    (active : Public → List Nullifier) : Prop where
  totalAccepted : ∀ H p, accepted H p → ∃ s, V.parse (P.publicationStatement p) = some s
  nonemptySpend : ∀ x s, V.parse x = some s → V.nullifiers s ≠ []
  equalityFields : ∀ x y s t, V.parse x = some s → V.parse y = some t →
    (s = t ↔ fields x = fields y)
  activeCorrect : ∀ x s, V.parse x = some s → V.nullifiers s = active x

/-- The precise additional joint-view privacy obligation. It is deliberately
only a named Prop: current VisibleTransportFor does NOT establish it. -/
noncomputable def ReferenceTransportFor
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx) (law : Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx) (eps : ℚ) : Prop :=
  ∀ test : List Public × List (Seen Public Request Publication Q A Ctx) → Prop,
    law.mass (fun d => test (referenceView (realLog RP E ctx C d))) ≤
      law.mass (fun d => test (referenceView (simLog RP E ctx C d))) + eps

/-- An alternative stronger premise retaining the family. Unlike the existing
premise, tests may depend on f, with the SAME law and family on both sides.
A reference-book reconstruction lemma is also needed to use this form. -/
noncomputable def FamilyVisibleTransportFor
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx) (law : Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx) (eps : ℚ) : Prop :=
  ∀ test : Secrets → Bool × List (Seen Public Request Publication Q A Ctx) → Prop,
    law.mass (fun d => test d.family (observation (execution RP.base E .real ctx C d))) ≤
      law.mass (fun d => test d.family (pobservation (pexecution RP E .simulated ctx C d))) + eps

section Simulated
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
  [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
  (V : PublicParser Public Statement Nullifier) (ctx : Ctx)
  {W' : Type} (Rel : Public → W' → Prop) (law : Law (Draw Secrets Q A Seed))

/-- The larger event really is already bounded on the SIMULATED side by the
same extraction-failure mass and witness game. No delivered alignment is used. -/
theorem honest_contact_sim_bound (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    law.mass (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (fullTable (simLog RP E ctx C d))) +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryX RP E V ctx x0 C extract) := by
  refine le_trans (mass_mono law _
    (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
      (fullTable (simLog RP E ctx C d)) ∨
      WitnessGameAnyX RP.base V Rel (witnessAdversaryX RP E V ctx x0 C extract) d) ?_)
    (mass_or_le law _ _)
  intro d hd
  rcases honest_contact_splitG RP.base V Rel extract (simLog RP E ctx C d)
    (fullTable (simLog RP E ctx C d)) hd with hf | hw
  · exact Or.inl hf
  · exact Or.inr ((winAnyX_reduction RP E V ctx Rel d x0 C extract).mp hw)
end Simulated

/-- Finite hidden-bit example: the visible marginals agree for EVERY test,
but keeping the hidden bit distinguishes perfect correlation from anticorrelation. -/
noncomputable def bitMass (test : Bool → Prop) : ℚ :=
  (if test false then 1/2 else 0) + (if test true then 1/2 else 0)

theorem visible_marginals_equal (test : Bool → Prop) :
    bitMass test = bitMass (fun f => test (!f)) := by
  unfold bitMass
  change (if test false then (1:ℚ)/2 else 0) + (if test true then (1:ℚ)/2 else 0) =
    (if test true then (1:ℚ)/2 else 0) + (if test false then (1:ℚ)/2 else 0)
  exact add_comm _ _

theorem family_test_gap :
    bitMass (fun f => f = f) = 1 ∧ bitMass (fun f => f = !f) = 0 := by
  norm_num [bitMass]

#check @FaithfulParser
#check @ReferenceTransportFor
#check @FamilyVisibleTransportFor
#check @honest_contact_sim_bound
#check visible_marginals_equal
#check family_test_gap
#print axioms honest_contact_sim_bound
#print axioms visible_marginals_equal
#print axioms family_test_gap
end AspisRR.BlitzEvent
