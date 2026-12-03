import CoverPublicCoordinates
import V1SampledHelper

/-! Change only the two helper squeezes. The native coordinate reader remains
unchanged everywhere else; the issued record changes only lambda and chi. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeChallenge40P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic27P PTOP.ComposeInstance42P
open PTOP.ComposeStop45P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic18P
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LinkModel
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PVSim PVSim.Causal
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] publicIssued challengeOf22 decodeReceived40 decodeControl40

/-- Override the actual squeeze positions, leaving all other answers intact. -/
def helperReader (r : Reader40) (lambda chi : State) : Reader40 := fun b i =>
  if (b,i) = (.prefixTranscript,sqPrefix40 0) then lambda
  else if (b,i) = (.prefixTranscript,sqPrefix40 1) then chi else r b i

/-- Covering the two positions suffices to realize this override on native TC. -/
theorem helperReader_native {O : Type} (p : Code33 O)
    (cover0 : (.prefixTranscript,sqPrefix40 0) ∈ indexCover33 p)
    (cover1 : (.prefixTranscript,sqPrefix40 1) ∈ indexCover33 p)
    (t : TCIndex33 p → State) (lambda chi : State) :
    ∃ t' : TCIndex33 p → State,
      tcReader40 p t' = helperReader (tcReader40 p t) lambda chi := by
  let t' : TCIndex33 p → State := fun q =>
    if q.val.val = (.prefixTranscript,sqPrefix40 0) then lambda
    else if q.val.val = (.prefixTranscript,sqPrefix40 1) then chi else t q
  refine ⟨t',?_⟩
  funext b i
  have htc (j : Nat) (hj : j < 15) : tcIndex33 (.prefixTranscript,sqPrefix40 j) :=
    tc_prefix_pos40 j hj
  unfold tcReader40 helperReader
  split
  · rename_i present
    simp only [t',present.choose_spec,dif_pos present]
  · rename_i absent
    have h0 : (b,i) ≠ (.prefixTranscript,sqPrefix40 0) := by
      intro e
      exact absent ⟨⟨⟨_,cover0⟩,htc 0 (by omega)⟩,e.symm⟩
    have h1 : (b,i) ≠ (.prefixTranscript,sqPrefix40 1) := by
      intro e
      exact absent ⟨⟨⟨_,cover1⟩,htc 1 (by omega)⟩,e.symm⟩
    simp only [if_neg h0,if_neg h1,dif_neg absent]

/-- The helper overrides leave every later decoder coordinate intact. -/
theorem helperReader_received (r : Reader40) (lambda chi : State) :
    decodeReceived40 (helperReader r lambda chi) =
      {decodeReceived40 r with lambda := Semantic.sample lambda,chi := Semantic.sample chi} := by
  have sep := sqPrefix_ne45
  have later : later40 (helperReader r lambda chi) = later40 r := by
    funext j
    have h0 : sqPrefix40 (2+j.val) ≠ sqPrefix40 0 := by
      have ha := A40_eq
      have hb := B40_eq
      simp only [sqPrefix40,if_neg (show ¬2+j.val < 2 by omega),if_pos (show (0:Nat)<2 by omega)]
      omega
    have h1 : sqPrefix40 (2+j.val) ≠ sqPrefix40 1 := by
      have ha := A40_eq
      have hb := B40_eq
      simp only [sqPrefix40,if_neg (show ¬2+j.val < 2 by omega),if_pos (show (1:Nat)<2 by omega)]
      omega
    simp only [later40,helperReader,Prod.mk.injEq,true_and,if_neg h0,if_neg h1]
  have alpha : alpha40 (helperReader r lambda chi) = alpha40 r := by
    funext j
    simp only [alpha40,helperReader,Prod.mk.injEq,reduceCtorEq,false_and,if_false]
  have pairs : pairs40 (helperReader r lambda chi) = pairs40 r := by
    simp only [pairs40,helperReader,Prod.mk.injEq,reduceCtorEq,false_and,if_false]
  have query : queryOut40 (helperReader r lambda chi) = queryOut40 r := by
    simp only [queryOut40,pairs,helperReader,Prod.mk.injEq,reduceCtorEq,false_and,if_false]
  unfold decodeReceived40 mkRec40
  rw [later,alpha]
  simp only [lambda40,chi40,helperReader,if_pos rfl,Prod.mk.injEq,true_and,
    if_neg (Ne.symm sep),z0v40,z1v40,gamma40,kappa40,alpha0v40,alpha1v40,rho40,
    reduceCtorEq,false_and,if_false,positions40,query,ite_true,if_neg sep]

/-- The issued-record update is symbolic in the received record. -/
theorem challengeOf_helper_update {F E : Type} [Field F] [Field E]
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (c : ReceivedPublic27) (lambda chi : Q4) :
    challengeOf22 g rep ext queryPoint foldPoint (unpack_public27 {c with lambda := lambda,chi := chi}) =
      {challengeOf22 g rep ext queryPoint foldPoint (unpack_public27 c) with challenge :=
        {(challengeOf22 g rep ext queryPoint foldPoint (unpack_public27 c)).challenge with
          lambda := rep lambda,chi := rep chi}} := by
  unfold challengeOf22 unpack_public27 semanticChallenges22
  rfl

/-- Exact issued-record identity: no geometry, opening or alpha coordinate
changes, and eta is preserved as well. -/
theorem helperReader_issued {F E : Type} [Field F] [Field E]
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (r : Reader40) (lambda chi : State) :
    publicIssued g rep ext queryPoint foldPoint (helperReader r lambda chi) =
      {publicIssued g rep ext queryPoint foldPoint r with challenge :=
        {(publicIssued g rep ext queryPoint foldPoint r).challenge with
          lambda := rep (Semantic.sample lambda),chi := rep (Semantic.sample chi)}} := by
  unfold publicIssued issued40 decodeControl40
  rw [helperReader_received]
  exact challengeOf_helper_update g rep ext queryPoint foldPoint _ _ _

/-- A covered native TC has a clear replacement which changes only the two
helper answers. This is support construction, not a claim about the old tape. -/
theorem native_helper_clear {F : Type} [Field F] [Fintype F] {O : Type}
    (p : Code33 O) (cover0 : (.prefixTranscript,sqPrefix40 0) ∈ indexCover33 p)
    (cover1 : (.prefixTranscript,sqPrefix40 1) ∈ indexCover33 p)
    (base : Subfield F) (words : CanonicalWords18 base) (tower : TowerBasis base)
    (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (t : TCIndex33 p → State) :
    ∃ (lambda chi : State) (t' : TCIndex33 p → State),
      tcReader40 p t' = helperReader (tcReader40 p t) lambda chi ∧
      helperClear23 pre index variant
        (canonicalRep22 base words tower (lambda40 (tcReader40 p t')))
        (canonicalRep22 base words tower (chi40 (tcReader40 p t'))) := by
  obtain ⟨lambda,chi,clear⟩ := helper_clear_answers base words tower pre index variant
  obtain ⟨t',ht⟩ := helperReader_native p cover0 cover1 t lambda chi
  refine ⟨lambda,chi,t',ht,?_⟩
  rw [ht]
  have h := helperReader_received (tcReader40 p t) lambda chi
  have hl : lambda40 (helperReader (tcReader40 p t) lambda chi) = Semantic.sample lambda := by
    simpa only [decodeReceived40,mkRec40] using congrArg ReceivedPublic27.lambda h
  have hc : chi40 (helperReader (tcReader40 p t) lambda chi) = Semantic.sample chi := by
    simpa only [decodeReceived40,mkRec40] using congrArg ReceivedPublic27.chi h
  rw [hl,hc]
  exact clear

end ManySpend.Cover
end
#print axioms ManySpend.Cover.helperReader_native
#print axioms ManySpend.Cover.helperReader_received
#print axioms ManySpend.Cover.helperReader_issued
#print axioms ManySpend.Cover.native_helper_clear

#print axioms ManySpend.Cover.challengeOf_helper_update
