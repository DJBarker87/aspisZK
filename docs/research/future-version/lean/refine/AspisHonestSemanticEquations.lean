import AspisHonestSemanticTerminal

/-! Forward semantic boundary, chain and terminal equations, followed by the
unchanged equation endpoint for the actual restored rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestSemanticEquations
open AspisR1 AspisWideTower AspisV8R19.SourceDuplexStep
open AspisPool.AlgorithmicCircleDecoderV7
open HonestOpeningClaims HonestRestoredFoldChecks HonestRestoredFunctionals HonestSemanticTerminal
open R3SemanticEquationCore
attribute [local instance] Classical.propDecidable

abbrev polynomials (d : HonestSpend.Data) (root : State) :=
  fun i => SemanticCoefficientCodec.polynomial (SemanticPayloadView.coeffAt (payloads d root) i)

theorem equations (d : HonestSpend.Data) (root semRoot : State)
    (pub : R0P.Public SemanticPublicWire.M31) (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → InitialWord WideExact) (V : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact) :
    Equations (SemanticPayloadView.claimAt14 (payloads d semRoot))
      (R3SemanticRemainingJoins.terminal pub (view w d semRoot)
        (SelectedOpeningData.data (openingData d zeroCS root) W V F F0 gamma 0 0 0))
      (fun _ => 0) (polynomials d semRoot) := by
  have h := HonestSelectedSerialized.selected_serialized_sumcheck rowEquiv
    (HonestPlacedSerialization.pub d) (HonestPlacedSerialization.cells d)
    0 0 (fun _ => 0) zeroAlpha semRoot
  have hc := HonestSelectedSerialized.claim_is_mask rowEquiv
    (HonestPlacedSerialization.pub d) (HonestPlacedSerialization.cells d)
    0 0 (fun _ => 0) zeroAlpha semRoot
  refine ⟨h.2.1.trans hc.symm,HonestSumcheckChecks.chain 27 8 _ _ _ _ h,?_⟩
  exact (HonestSumcheckChecks.terminal 27 9 _ _ _ _ h).trans
    (HonestSemanticTerminal.terminal d root semRoot pub w W V F F0).symm

/-- The only helper premise is the literal opening reader's local observation.
The concrete restored-row consumer below derives it from its stored bytes. -/
theorem endpoint_of_read (d : HonestSpend.Data) (root semRoot : State)
    (pub : R0P.Public SemanticPublicWire.M31) (w : CanonicalCutEnrichedTranscript.Words)
    (W : Fin 29 → InitialWord WideExact) (V : FinalWord WideExact)
    (F : Fin 6 → ConcreteBinding.Functional WideExact) (F0 : ConcreteBinding.Functional WideExact)
    (rs : LiteralAcceptanceTerminal.TranscriptRounds)
    (hr : LiteralOpeningView.read rs = some (view w d semRoot)) :
    R3SemanticRemainingJoins.EquationEndpoint pub rs
      (SelectedOpeningData.data (openingData d zeroCS root) W V F F0 gamma 0 0 0) := by
  intro v claim polys hopen hclaim hpolys
  have same := Option.some.inj (hopen.symm.trans hr)
  subst v
  have hc := SemanticPayloadView.claimOf_rounds
    (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) (payloads d semRoot) (fun _ => 0)
  have hp := SemanticPayloadView.semPolysZ_rounds
    (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) (payloads d semRoot) (fun _ => 0)
  change R0P.Mask.claimOf (SemanticPayloadView.rounds (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) (payloads d semRoot) (fun _ => 0)) = some claim at hclaim
  change R0P.Mask.semPolysZ (SemanticPayloadView.rounds (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2) (payloads d semRoot) (fun _ => 0)) = some polys at hpolys
  have ce := Option.some.inj (hclaim.symm.trans hc)
  have pe := Option.some.inj (hpolys.symm.trans hp)
  subst claim
  subst polys
  have hv := semantic_values (payloads d semRoot)
    (fun _ => LiteralSemanticPrefix.c2Pair LiteralOpeningView.eK w.c2)
  simpa only [view,HonestReaderAssembly.view,sem,hv,getD_zeros] using
    equations d root semRoot pub w W V F F0

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (d : HonestSpend.Data) (root semRoot r0 : State) (pub : LiteralTranscript.Public)
    (c1 : Nat → MixedLeafEncoding.C1) (c2 : Nat → MixedLeafEncoding.C2)
    (v : Nat → FoldedLeafCodec.Folded) (s : Nat → Nat → State)
    (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256)
    (pairs : Fin 6 → HonestCertificate.Pair) (q : Fin 22 → Fin 262144)
    (word1 : LiteralTranscript.C1Word) (word2 : LiteralTranscript.C2Word) (wordV : LiteralTranscript.VWord)

/-- No semantic equation, endpoint or acceptance premise. Even the public
argument is arbitrary here: eta=0 removes its contribution symbolically. -/
theorem restored (decoded : R0P.Public SemanticPublicWire.M31) :
    R3SemanticRemainingJoins.EquationEndpoint decoded
      (HonestRestoredMatching.rows D E r0 pub (payloads d semRoot) (openingData d zeroCS root)
        c1 c2 v s n0 n1 n2 pairs q word1 word2 wordV)
      (HonestRestoredMatching.data r0 (payloads d semRoot) (openingData d zeroCS root)
        c1 c2 v s n0 n1 n2 pairs q) := by
  apply endpoint_of_read d root semRoot decoded
    (HonestRestoredMatching.selected r0 (payloads d semRoot) (openingData d zeroCS root)
      c1 c2 v s n0 n1 n2 pairs q)
  exact HonestRestoredMatching.opening_read ..

#print axioms equations
#print axioms endpoint_of_read
#print axioms restored
end AspisRefine.HonestSemanticEquations
