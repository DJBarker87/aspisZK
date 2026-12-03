import RplAttemptSwap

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
open ManySpend.PublicSampler
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

private theorem oraclePart_value {Q C A : Type} (t : Q ⊕ C → A) (q : Q) :
    ManySpend.RplCoupling.oraclePart t q = t (Sum.inl q) := rfl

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

/-- Expose the function before applying it to a concrete table coordinate. -/
theorem attemptTableMove_eq (tc : ReplayTC → State)
    (j : JointSeed pivot g base words layout tower)
    (f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint tc) :
    attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint
      D blocked cover tc j f =
    adaptiveGeneratedSwap g base words tower ext (decodePublic40 (publicTCReader tc)).queries
      (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint tc f)
      D blocked ((attemptAddressCarrier_cover pivot g base words tower ext terminal queryPoint foldPoint tc f).trans cover) := rfl

/-- Prove the table-map invariant before instantiating its dependent seed. -/
theorem attemptTableMove_preserves_reads (tc : ReplayTC → State)
    (j : JointSeed pivot g base words layout tower)
    (f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint tc)
    (t : FiniteTable D (publicTRPositions (decodePublic40 (publicTCReader tc)).queries))
    (q : ↥D) (hq : q ∈ blocked) :
    attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint
      D blocked cover tc j f t (Sum.inl q) = t (Sum.inl q) := by
  calc
    _ = ManySpend.RplCoupling.oraclePart
        (attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint
          D blocked cover tc j f t) q := (oraclePart_value _ q).symm
    _ = ManySpend.RplCoupling.oraclePart t q := by
      rw [attemptTableMove_eq]
      exact adaptiveGeneratedSwap_preserves_reads g base words tower ext
        (decodePublic40 (publicTCReader tc)).queries
        (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint tc f)
        D blocked ((attemptAddressCarrier_cover pivot g base words tower ext terminal queryPoint foldPoint tc f).trans cover)
        t q hq
    _ = _ := oraclePart_value t q

end Attempt
end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.attemptTableMove_preserves_reads

#print axioms ManySpend.Rpl.attemptTableMove_eq
