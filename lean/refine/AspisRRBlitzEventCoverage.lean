import AspisRRBlitzEventInterface
import AspisRRBlitzEventNoDelivery
import AspisRRBlitzEventExamples

/-! Final dependency check and exact sufficiency of the missing joint-view
transport. No numerical privacy, own-proof, or provider instance is supplied. -/
set_option autoImplicit false
namespace AspisRR.BlitzEvent
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealWitnessGame AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealAssemble AspisRR.RealSimSplit
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}

section Log
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
  (V : PublicParser Public Statement Nullifier)

def MisalignedDelivered (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ u, u ∈ deliveredBook P V (visible L) ∧ u ∉ honestBook V L

/-- Completely unconditional generic-interface cover. The fifth piece records
that generic providers need not return the statement that was requested. -/
theorem contract_partition_unconditional (L : List (Entry Public Request Publication Q A Ctx)) :
    RedirectContract P V L → RedirectDelivered P V (visible L) ∨
      RedirectWithheldOnly P V L ∨ RedirectObservedSilent P V L ∨
        RedirectOwn P V L ∨ MisalignedDelivered P V L := by
  classical
  intro h
  by_cases ha : DeliveredAligned P V L
  · rcases contract_partition_strict P V L ha h with hd | hw | hb | ho
    · exact Or.inl hd
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (Or.inl hb))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ho)))
  · have he : MisalignedDelivered P V L := by
      unfold DeliveredAligned at ha
      push_neg at ha
      exact ha
    exact Or.inr (Or.inr (Or.inr (Or.inr he)))

theorem contract_honest_or_own (L : List (Entry Public Request Publication Q A Ctx))
    (ha : DeliveredAligned P V L) :
    RedirectContract P V L → RedirectHonestContact P V L ∨ RedirectOwn P V L := by
  classical
  rintro ⟨k, pub, s, h⟩
  by_cases ho : s ∈ seenOwnBook P V ((visible L).take k)
  · exact Or.inr ⟨k, pub, s, h, ho⟩
  · exact Or.inl ⟨k, pub, s, h.1, h.2.1, fun hs => h.2.2.1 (ha s hs), ho, h.2.2.2⟩
end Log

section Bound
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
  [DecidableEq Q] (E : Environment Public Witness Publication Q A Ctx Seed)
  (V : PublicParser Public Statement Nullifier) (ctx : Ctx)
  {W' : Type} (Rel : Public → W' → Prop) (law : HonestCall.Law (Draw Secrets Q A Seed))

/-- Same larger simulated-event bound with the actual final chain's coupled
table and explicit witness adversary. The extraction-failure event is unchanged. -/
theorem honest_contact_sim_boundC (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A)) :
    law.mass (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C extract) := by
  refine le_trans (mass_mono law _
    (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
      (cTbl (simJournal RP E ctx C d)) ∨
      WitnessGameAnyX RP.base V Rel (witnessAdversaryC RP E V ctx x0 C extract) d) ?_)
    (mass_or_le law _ _)
  intro d hd
  rcases honest_contact_splitG RP.base V Rel extract (simLog RP E ctx C d)
    (cTbl (simJournal RP E ctx C d)) hd with hf | hw
  · exact Or.inl hf
  · exact Or.inr ((winAnyC_reduction RP E V ctx Rel d x0 C extract).mp hw)

/-- This identifies exactly what a proof of ReferenceTransportFor would buy.
It is not derivable from the existing VisibleTransportFor premise. -/
theorem honest_contact_real_boundC (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hT : ReferenceTransportFor RP E ctx law C eps) :
    law.mass (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C extract) := by
  have ht := hT (fun z => ∃ k pub s, z.2[k]? = some (.verdict pub true) ∧
    V.parse (RP.base.publicationStatement pub) = some s ∧
    s ∉ deliveredBook RP.base V z.2 ∧ s ∉ seenOwnBook RP.base V (z.2.take k) ∧
    ∃ u ∈ z.1.filterMap V.parse, shares V s u)
  change law.mass (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d)) ≤
    law.mass (fun d => RedirectHonestContact RP.base V (simLog RP E ctx C d)) + eps at ht
  have hs := honest_contact_sim_boundC RP E V ctx Rel law x0 C extract
  linarith

/-- Contract closure additionally owes the own-proof piece. No own-proof mass
is silently set to zero. Real delivered alignment is also an explicit premise. -/
theorem contract_real_boundC (x0 : Public)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (eps : ℚ) (hT : ReferenceTransportFor RP E ctx law C eps)
    (hA : ∀ d, d ∈ law.weights.map Prod.fst → DeliveredAligned RP.base V (realLog RP E ctx C d)) :
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      law.mass (fun d => FreshExtractionFailureG RP.base V Rel extract (simLog RP E ctx C d)
        (cTbl (simJournal RP E ctx C d))) + eps +
      witnessAdvantageAnyX RP.base V Rel law (witnessAdversaryC RP E V ctx x0 C extract) +
      law.mass (fun d => RedirectOwn RP.base V (realLog RP E ctx C d)) := by
  have hu := le_trans (mass_mono_support law
    (fun d => RedirectContract RP.base V (realLog RP E ctx C d))
    (fun d => RedirectHonestContact RP.base V (realLog RP E ctx C d) ∨
      RedirectOwn RP.base V (realLog RP E ctx C d))
    (fun d hd => contract_honest_or_own RP.base V _ (hA d hd))) (mass_or_le law _ _)
  have ht := honest_contact_real_boundC RP E V ctx Rel law x0 C extract eps hT
  linarith
end Bound

#check @unpublished_partition
#check @expect_bound
#check @contract_partition_unconditional
#check @contract_honest_or_own
#check @honest_contact_sim_boundC
#check @honest_contact_real_boundC
#check @contract_real_boundC
#print axioms contract_partition_unconditional
#print axioms contract_honest_or_own
#print axioms honest_contact_sim_boundC
#print axioms honest_contact_real_boundC
#print axioms contract_real_boundC
end AspisRR.BlitzEvent
