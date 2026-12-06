import RplAttemptFiniteReadback
import RplGeneratedPublication

noncomputable section
open Classical
namespace ManySpend.Rpl
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.TypedSpecPivot PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeArithmetic27P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.PublicSampler ManySpend.FiniteTree ManySpend.RplCoupling ManySpend.TraceFold
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section Attempt
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader supportT Finset.univ attemptAddressCarrier
variable (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

section Table
variable (tc : ReplayTC → State) (joint : JointSeed pivot g base words layout tower)
    (fields : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint tc)
set_option hygiene false in
local notation "qs" => (decodePublic40 (publicTCReader tc)).queries
set_option hygiene false in
local notation "C" => publicTRPositions qs
set_option hygiene false in
local notation "full" => seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint tc fields
set_option hygiene false in
local notation "rep" => canonicalRep22 base words tower
variable (t : FiniteTable D C)
set_option hygiene false in
local notation "old" => finiteReader C (seedPart t)
set_option hygiene false in
local notation "pub" => pubOf50 g rep ext qs old full

/-- Supported fields discharge target coherence; only original-address
collisions and blocked-history hits remain as off-bad conditions. -/
theorem attemptTableMove_publication (outside : Bytes → State)
    (distinct : ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup)
    (fresh : ∀ a ∈ treeTasks pub, a.address old ∉ blocked.image Subtype.val) :
    let m := attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint
      D blocked cover tc joint fields t
    let pub' := pubOf50 g rep ext qs (finiteReader C (seedPart m)) full
    replacePublication (evalProgram (extendTable D outside (oraclePart m))
      (readTasks (treeTasks pub') (finiteReader C (seedPart m)))) pub' = pub := by
  have hb : OpeningPositionsBounded pub :=
    pubOf_positions_bounded g base words tower ext qs old full
      (fun i => decoded_query_bounds (publicTCReader tc) i.val)
  have hc : TargetCoherent (treeTasks pub) :=
    treeTasks_targetCoherent pub hb
      (sampled_pub_leaves_coherent pivot g base words tower ext terminal queryPoint foldPoint
        (publicTCReader tc) old fields)
  exact generatedSwap_publication g rep ext qs full D blocked t
    ((generatedAddressCarrier_cover g rep ext qs full (seedPart t)).trans
      ((attemptAddressCarrier_cover pivot g base words tower ext terminal queryPoint foldPoint tc fields).trans cover))
    hb hc outside distinct fresh

end Table
end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.attemptTableMove_publication
