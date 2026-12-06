import CoverSelectedRow14

/-! The selected native row14 operand is exactly the field record's mask claim.
Only the retained source coordinates and helper blindness are used. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.LinkModelPivot
open PTOP.SpecAttempt (Public)
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic27P PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PTOP.ComposeInstance42P PTOP.ComposeInstance44P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] valueT fullOf23 columnsAt23 issued42 guarded33

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]

/-- Projection of the existing full-record join, without reducing a decoder. -/
theorem value_mask_projection (pivot : Fin 10 → Bool) (base : Subfield F)
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (c : Public F E (SemanticChallenges22 F) 10 64 22)
    (T : Columns F 10) (hT : T ∈ typedColumns base)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g)) :
    (valueT pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      terminal c (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      T hT masks).2.2.1.1 =
    row14 c.w (extraCoefficients c.order c.first)
      (sourceColumns pivot c.inactive (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        T masks.1 masks.2) := by
  have e := congrArg Prod.fst (value_early23 pivot g base terminal c T hT masks)
  change _ = (fullOf23 pivot g base terminal c T masks).1.1 at e
  simpa only [earlyPair23,fullOf23,fullRecord,EarlyRows.honest] using e

/-- No whole Ready record comparison: only payload and retained lists survive. -/
theorem restrictReady21_twice (r : Ready) :
    restrictReady21 (restrictReady r) = restrictReady21 r := by
  cases r
  exact Eq.refl (Ready21.mk _ _ _)

/-- A selected decoded pair makes the native mask callback equal the valueT
mask claim at every received public challenge. -/
theorem maskSum_value (pivot : Fin 10 → Bool)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (c : PublicChallenges7)
    (w26 : ∀ x, g.w 26 x = 0) (r : Ready21) (hs : List Q4)
    (masks : ConcreteSources.A base 10 × BIndependent pivot g base (TraceModelP.elig pivot g))
    (sampled : readySources23 pivot g base layout words tower r = some masks)
    (hT : instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint c ∈ typedColumns base) :
    maskSum23 pivot g base layout words tower rep pre index variant r hs =
      rep.symm ((valueT pivot base (ConcreteSources.aSource base 10)
        (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        terminal (challengeOf22 g rep ext queryPoint foldPoint c)
        (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
        (instanceWitness22 pivot g rep ext pre index variant queryPoint foldPoint c) hT masks).2.2.1.1) := by
  rw [value_mask_projection]
  rw [← columns_attachment23 pivot g base layout words tower rep ext pre index variant
    queryPoint foldPoint r c masks sampled]
  change rep.symm (row14 g.w (extraCoefficients g.order g.first)
    (columnsAt23 pivot g base layout words tower pre index variant r 0 0)) =
    rep.symm (row14 g.w (extraCoefficients g.order g.first)
      (columnsAt23 pivot g base layout words tower pre index variant r (rep c.lambda) (rep c.chi)))
  rw [row14_helper_blind23 pivot g base layout words tower pre index variant w26 r (rep c.lambda) (rep c.chi)]

end ManySpend.Cover
end
#print axioms ManySpend.Cover.value_mask_projection
#print axioms ManySpend.Cover.restrictReady21_twice
#print axioms ManySpend.Cover.maskSum_value
