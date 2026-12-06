import RplB2cSampled
import RplAttemptCarrier
import AspisRRSeamCarrier

/-! Carrier discharge for `AspisRRSeamCarrier`:
1. `AspisRR.SeamCarrier.LeafAddrsInAttemptCarrier`: every salted-leaf address of a
   published call's openings lies in `ManySpend.Rpl.attemptAddressCarrier`.
2. The two `State` hypotheses of `AspisRR.SeamCarrier.card_lt_dom_of_fullCarrier`:
   - `Function.Injective (bytes : State → Bytes)` (also `AspisV8R19.UniformStateFirstHit.bytes_injective`);
   - `Fintype.card State = 2 ^ 256` (also `ManySpend.SimFresh.card_State`). -/

noncomputable section
open Classical
namespace ManySpend.Rpl.Openings
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.Rpl ManySpend.Rpl.B2c
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] attemptAddressCarrier

section Carrier

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Every salted-leaf address of the openings of a published `callDraw` lies in
`ManySpend.Rpl.attemptAddressCarrier`. -/
theorem rpl_leafAddrsInAttemptCarrier :
    AspisRR.SeamCarrier.LeafAddrsInAttemptCarrier
      pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 := by
  intro v pc dig tape j pub replay h q hq t
  have ha := callDraw_selected_attempt pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig tape j pub replay h
  unfold attemptDraw at ha
  obtain ⟨fields, hs, hp⟩ := render_published_sample _ _ _ _ _ _ _ (pub, replay) ha
  unfold attemptSample at hs
  split at hs
  · cases hs
  · unfold fieldDraw at hs
    split at hs
    · cases hs
      have hp' : pub = pubOf50 g (canonicalRep22 base words tower) ext
          (decodePublic40 (publicTCReader (tape j).tc)).queries
          (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries) (tape j).tr)
          (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint (tape j).tc (tape j).fields) :=
        congrArg Prod.fst hp
      let qs := (decodePublic40 (publicTCReader (tape j).tc)).queries
      let full := seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint (tape j).tc (tape j).fields
      let a : Task := .leaf (treeSlot t 0 (opening q t).position)
        (opening q t).leaf.tag (opening q t).leaf.payload (opening q t).leaf.salt
      have ha_leaf : a ∈ leafTasks pub := by
        unfold leafTasks
        exact List.mem_flatMap.mpr ⟨q, hq, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩
      have ha_tree : a ∈ (treeTasks pub).dedup := by
        apply List.mem_dedup.mpr
        unfold treeTasks
        exact List.mem_append_left _ ha_leaf
      rw [hp'] at ha_tree
      have htask : AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈
          taskAddressCarrier (publicTRPositions qs)
            (treeTasks (pubOf50 g (canonicalRep22 base words tower) ext qs
              (finiteReader (publicTRPositions qs) (tape j).tr) full)).dedup :=
        taskAddressCarrier_cover (publicTRPositions qs) _ a ha_tree (tape j).tr
      have hgen := generatedAddressCarrier_cover g (canonicalRep22 base words tower) ext qs full (tape j).tr htask
      exact attemptAddressCarrier_cover pivot g base words tower ext terminal queryPoint foldPoint
        (tape j).tc (tape j).fields hgen
    · cases hs

end Carrier

/-- Byte encoding of `State` is injective (exact form for `card_lt_dom_of_fullCarrier`). -/
theorem state_bytes_injective : Function.Injective (bytes : State → Bytes) := by
  intro s t h
  exact List.ofFn_injective h

/-- Number of `State`s is `2 ^ 256` (exact form for `card_lt_dom_of_fullCarrier`). -/
theorem card_state_eq_two_pow_256 : Fintype.card State = 2 ^ 256 := by
  simp [State, Fintype.card_fun]

end ManySpend.Rpl.Openings
end
#print axioms ManySpend.Rpl.Openings.rpl_leafAddrsInAttemptCarrier
#print axioms ManySpend.Rpl.Openings.state_bytes_injective
#print axioms ManySpend.Rpl.Openings.card_state_eq_two_pow_256
