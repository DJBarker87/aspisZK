import RplPremB2aPredicates

/-! Fixed lists are outside resampling. The unconditional all-state list is
finite but gives no small soundness charge. Per-run 115-address lists alone
are not claimed to be fixed inventories of an adaptive campaign. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.B2a
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RoundKS60

def addressTargets (qs : List Bytes) : List State :=
  qs.flatMap fun q => (List.finRange 5).filterMap fun j => nodeCTarget j q

theorem addressTargets_cover (qs : List Bytes) :
    ParsedTargetCover (fun q => q ∈ qs) (addressTargets qs) := by
  intro q hq j s hs
  exact List.mem_flatMap.mpr ⟨q,hq,List.mem_filterMap.mpr ⟨j,by simp,hs⟩⟩

theorem addressTargets_length (qs : List Bytes) : (addressTargets qs).length ≤ 5 * qs.length := by
  induction qs with
  | nil => simp [addressTargets]
  | cons q qs ih =>
    have h := List.length_filterMap_le (fun j : Fin 5 => nodeCTarget j q) (List.finRange 5)
    simp only [List.length_finRange] at h
    simp only [addressTargets, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

/-- Exact unconditional inventory: 256^32 = 2^256 states, shared by all calls. -/
def allStateTargets : List State := (Finset.univ : Finset State).toList

theorem allStateTargets_length : allStateTargets.length = 256^32 := by
  rw [allStateTargets, Finset.length_toList, Finset.card_univ]
  exact AspisV8R19.UniformStateFirstHit.state_card

theorem allStateTargets_cover (points : Bytes → Prop) : ParsedTargetCover points allStateTargets := by
  intro q hq j s hs
  simp only [allStateTargets, Finset.mem_toList, Finset.mem_univ]

variable {Secrets Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
variable (law : Law (Draw Secrets Bytes State Seed))
variable (C : Campaign Pub Witness Request Publication Bytes State Ctx) (cls : Classification Bytes)

theorem fixed_allStateTargets :
    FixedShownTargetCover RP E ctx law C cls (fun _ => allStateTargets) ∧
    ∀ d ∈ law.weights.map Prod.fst, allStateTargets.length ≤ 256^32 := by
  exact ⟨fun _ _ _ => allStateTargets_cover _,fun _ _ => allStateTargets_length.le⟩

/-- Small-list interface, with the essential fixed-inventory premise displayed. -/
theorem fixed_of_inventory (inventory : Draw Secrets Bytes State Seed → List Bytes)
    (M : Nat) (h : FixedShownAddressInventory RP E ctx law C cls inventory)
    (hlen : ∀ d ∈ law.weights.map Prod.fst, (inventory d).length ≤ M) :
    FixedShownTargetCover RP E ctx law C cls (fun d => addressTargets (inventory d)) ∧
    ∀ d ∈ law.weights.map Prod.fst, (addressTargets (inventory d)).length ≤ 5*M := by
  constructor
  · intro d hd H q hq j s hs
    obtain ⟨k,hshow,hcls⟩ := hq
    exact addressTargets_cover (inventory d) q (h d hd H k q hshow hcls) j s hs
  · intro d hd
    exact (addressTargets_length _).trans (Nat.mul_le_mul_left 5 (hlen d hd))

/-- The actual prefix has 115 addresses and at most 575 parser outputs.
This list depends on x and pub: it is not a fixed adaptive-campaign inventory. -/
theorem actual_transcript_size (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : PTOP.ComposeChallenge40P.Reader40) :
    (PTOP.ComposeReplayX.transcriptLogX x pub tc).length = 115 ∧
    (addressTargets ((PTOP.ComposeReplayX.transcriptLogX x pub tc).map Prod.fst)).length ≤ 575 := by
  have h := PTOP.ComposeReplayX.transcriptLogX_length x pub tc
  exact ⟨h,by simpa only [List.length_map,h] using
    addressTargets_length ((PTOP.ComposeReplayX.transcriptLogX x pub tc).map Prod.fst)⟩
end ManySpend.RplPrem.B2a
end
#print axioms ManySpend.RplPrem.B2a.addressTargets_cover
#print axioms ManySpend.RplPrem.B2a.addressTargets_length
#print axioms ManySpend.RplPrem.B2a.allStateTargets_length
#print axioms ManySpend.RplPrem.B2a.fixed_allStateTargets
#print axioms ManySpend.RplPrem.B2a.fixed_of_inventory
#print axioms ManySpend.RplPrem.B2a.actual_transcript_size
