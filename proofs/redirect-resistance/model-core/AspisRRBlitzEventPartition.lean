import AspisRRRealDeliveredB

/-! Literal contract 12.2: own-prover statements are NOT excluded. Checked
allowed calls define the honest book, including withheld and bottom replies.
All results apply to any real log; no wallet or probability instance is claimed. -/
set_option autoImplicit false
namespace AspisRR.BlitzEvent
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition
  AspisRR.RealDelivered AspisRR.RealDeliveredB
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier : Type}
variable (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
  (V : PublicParser Public Statement Nullifier)

/-- The contract uses campaign-end honest freshness, but no own-proof exclusion. -/
def ContractAt (L : List (Entry Public Request Publication Q A Ctx))
    (k : Nat) (pub : Publication) (s : Statement) : Prop :=
  (visible L)[k]? = some (.verdict pub true) ∧
  V.parse (P.publicationStatement pub) = some s ∧ s ∉ honestBook V L ∧
  ∃ u ∈ honestBook V L, shares V s u

def RedirectContract (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s, ContractAt P V L k pub s

/-- No successful delivered PUBLICATION contacts the submitted statement.
This includes delivered bottom, and is intentionally not named withheld-only. -/
def NoPublishedContact (L : List (Entry Public Request Publication Q A Ctx)) (s : Statement) : Prop :=
  ¬ ∃ u ∈ deliveredBook P V (visible L), shares V s u

def RedirectUnpublished (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s, ContractAt P V L k pub s ∧ NoPublishedContact P V L s

/-- Contract wins omitted by the existing candidate collector's own-proof filter. -/
def RedirectOwn (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s, ContractAt P V L k pub s ∧
    s ∈ seenOwnBook P V ((visible L).take k)

/-- An allowed honest call contacting s with ANY delivered reply, including bottom.
The ordinal joins the checked statement to its reply in the diagnostic log. -/
def ObservedCallContact (L : List (Entry Public Request Publication Q A Ctx)) (s : Statement) : Prop :=
  ∃ i x u rep, .event (.checked i x true) ∈ L ∧
    .event (.replyReturned i rep true) ∈ L ∧ V.parse x = some u ∧ shares V s u

/-- Strict withholding: no contacting honest call has a delivered reply.
On completed well-formed executions each checked call has a reply-return mark;
thus every contacting call's reply was withheld. -/
def RedirectWithheldOnly (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s, ContractAt P V L k pub s ∧ ¬ ObservedCallContact V L s

/-- A contacting call was observed but no contacting publication was published.
Under ordinal-wise statement alignment this is the delivered-bottom gap. -/
def RedirectObservedSilent (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s, ContractAt P V L k pub s ∧ NoPublishedContact P V L s ∧
    ObservedCallContact V L s

def NoDelivery (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∀ i rep, .event (.replyReturned i rep true) ∉ L

/-- Smallest literal-contract partition using the existing delivered event.
Alignment is a provider obligation, not a conclusion of parser faithfulness. -/
theorem contract_partition (L : List (Entry Public Request Publication Q A Ctx))
    (hal : DeliveredAligned P V L) :
    RedirectContract P V L → RedirectDelivered P V (visible L) ∨
      RedirectUnpublished P V L ∨ RedirectOwn P V L := by
  classical
  rintro ⟨k, pub, s, h⟩
  by_cases hc : ∃ u ∈ deliveredBook P V (visible L), shares V s u
  · by_cases ho : s ∈ seenOwnBook P V ((visible L).take k)
    · exact Or.inr (Or.inr ⟨k, pub, s, h, ho⟩)
    · exact Or.inl ⟨k, pub, s, h.1, h.2.1, fun hs => h.2.2.1 (hal s hs), ho, hc⟩
  · exact Or.inr (Or.inl ⟨k, pub, s, h, hc⟩)

theorem unpublished_partition (L : List (Entry Public Request Publication Q A Ctx)) :
    RedirectUnpublished P V L → RedirectWithheldOnly P V L ∨ RedirectObservedSilent P V L := by
  classical
  rintro ⟨k, pub, s, h, hc⟩
  by_cases ho : ObservedCallContact V L s
  · exact Or.inr ⟨k, pub, s, h, hc, ho⟩
  · exact Or.inl ⟨k, pub, s, h, ho⟩

theorem contract_partition_strict (L : List (Entry Public Request Publication Q A Ctx))
    (hal : DeliveredAligned P V L) :
    RedirectContract P V L → RedirectDelivered P V (visible L) ∨
      RedirectWithheldOnly P V L ∨ RedirectObservedSilent P V L ∨ RedirectOwn P V L := by
  intro h
  rcases contract_partition P V L hal h with hd | hu | ho
  · exact Or.inl hd
  · rcases unpublished_partition P V L hu with hw | hb
    · exact Or.inr (Or.inl hw)
    · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr ho))

/-- With literal zero deliveries, the contract event is exactly its strict
withheld-only part. No independence or cryptographic fact is used. -/
theorem no_delivery_contract_iff (L : List (Entry Public Request Publication Q A Ctx))
    (hn : NoDelivery L) : RedirectContract P V L ↔ RedirectWithheldOnly P V L := by
  constructor
  · rintro ⟨k, pub, s, h⟩
    refine ⟨k, pub, s, h, ?_⟩
    rintro ⟨i, x, u, rep, _, hr, _, _⟩
    exact hn i rep hr
  · rintro ⟨k, pub, s, h, _⟩
    exact ⟨k, pub, s, h⟩

/-- If s is ANY honest statement, even withheld, this submission cannot be a
contract win. It is not a third positive piece of the contract event. -/
theorem honest_statement_not_contractAt (L : List (Entry Public Request Publication Q A Ctx))
    (k : Nat) (pub : Publication) (s : Statement) (hs : s ∈ honestBook V L) :
    ¬ ContractAt P V L k pub s := fun h => h.2.2.1 hs

/-- The event the simulated extraction/witness chain can already handle:
delivered freshness, own freshness, but contact with ANY checked honest call. -/
def RedirectHonestContact (L : List (Entry Public Request Publication Q A Ctx)) : Prop :=
  ∃ k pub s, (visible L)[k]? = some (.verdict pub true) ∧
    V.parse (P.publicationStatement pub) = some s ∧
    s ∉ deliveredBook P V (visible L) ∧ s ∉ seenOwnBook P V ((visible L).take k) ∧
    ∃ u ∈ honestBook V L, shares V s u

/-- Alignment is unnecessary in this larger-event split: contact already
belongs to the reference book. The existing candidates still require own freshness. -/
theorem honest_contact_splitG {W' : Type} (Rel : Public → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (L : List (Entry Public Request Publication Q A Ctx)) (tbl : Nat → List (Q × A)) :
    RedirectHonestContact P V L → FreshExtractionFailureG P V Rel extract L tbl ∨
      WitnessWinAnyX V Rel (honestStatements L) (candidatesG P V extract L tbl) := by
  classical
  rintro ⟨k, pub, s, hk, hs, hf1, hf2, hc⟩
  obtain ⟨pos, x, hx, hvx, htake⟩ := filterMap_getElem?_inv visibleEntry L k _ hk
  obtain ⟨j, rfl⟩ := visibleEntry_verdict x pub true hvx
  have hown : s ∉ ownBook P V (L.take pos) := by
    rw [ownBook_eq_seen P V (L.take pos)]
    show s ∉ seenOwnBook P V ((L.take pos).filterMap visibleEntry)
    rw [htake]
    exact hf2
  by_cases he : ∃ w, extract (tbl (pos+1)) pub = some w ∧ Rel (P.publicationStatement pub) w
  · obtain ⟨w, hw, hr⟩ := he
    refine Or.inr ⟨P.publicationStatement pub, w, s,
      (mem_candidatesG P V extract L tbl _ _).mpr ⟨pos, j, pub, true, hx, ?_, hw, rfl⟩,
      hs, hc, hr⟩
    intro s' hs'
    rw [hs] at hs'
    cases hs'
    exact hown
  · exact Or.inl ⟨pos, j, pub, s, hx, hs, hf1, hown, he⟩

#check @contract_partition
#check @contract_partition_strict
#check @no_delivery_contract_iff
#check @honest_statement_not_contractAt
#check @honest_contact_splitG
#print axioms contract_partition
#print axioms unpublished_partition
#print axioms contract_partition_strict
#print axioms no_delivery_contract_iff
#print axioms honest_statement_not_contractAt
#print axioms honest_contact_splitG
end AspisRR.BlitzEvent
