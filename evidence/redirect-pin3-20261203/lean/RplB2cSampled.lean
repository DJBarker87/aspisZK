import RplB2cCoherence

noncomputable section
open Classical
namespace ManySpend.Rpl.B2c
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
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.PublicProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges


open ManySpend.PublicProvider
open PTOP.ComposeFactor33P


theorem render_published_sample {PC C Y R Pi : Type} (e : Environment32 PC) (gs : Gates32 C)
    (publish : Y → R → Pi) (pc : PC) (c : C) (r : R)
    (sampled : Option (Option Y)) (p : Pi)
    (h : render32 e gs publish pc c r sampled = .inr (some p)) :
    ∃ y, sampled = some (some y) ∧ p = publish y r := by
  cases he : e.prelude pc with
  | some tag => simp [render32,he] at h
  | none =>
    cases hs : sampled with
    | none => simp [render32,he,hs] at h
    | some y =>
      cases hl : lateControl32 e gs pc c with
      | some out =>
        have eq : out = .inr (some p) := by
          simpa only [render32,he,hs,Option.elim_none,Option.elim_some,hl,Option.getD_some] using h
        have no : lateControl32 e gs pc c ≠ some (.inr (some p)) := by
          unfold lateControl32
          split_ifs <;> simp
        exact False.elim (no (hl.trans (congrArg some eq)))
      | none =>
        cases y with
        | none => simp [render32,he,hs,hl] at h
        | some y =>
          refine ⟨y,rfl,?_⟩
          simpa only [render32,he,hs,hl,Option.elim_none,Option.elim_some,
            Option.getD_none,Sum.inr.injEq,Option.some.injEq] using h.symm

theorem issued_queries (tc : Reader40) (i : Fin 22) :
    (publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint tc).queries i =
      (decodePublic40 tc).queries.getD i.val 0 := by
  change (List.ofFn (fun k : Fin 22 => (positions40 tc).getD k.val 0 % 2^18)).getD i.val 0 = _
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]
  apply Nat.mod_eq_of_lt
  exact PTOP.ComposeFinal52P.getD_lt52 _ (public_queries_bound tc) i.val

theorem attemptDraw_leaf_coherent (v : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id k seed = .inr (some (pub,replay))) :
    LeafCoherent pub := by
  unfold attemptDraw at h
  obtain ⟨fields,hs,hp⟩ := render_published_sample _ _ _ _ _ _ _ (pub,replay) h
  unfold attemptSample at hs
  split at hs
  · cases hs
  · unfold fieldDraw at hs
    split at hs
    · cases hs
      have hp' := congrArg Prod.fst hp
      dsimp only at hp'
      rw [hp']
      apply pubOf_leaf_coherent pivot g (canonicalRep22 base words tower) ext _ _
        (publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint (publicTCReader seed.tc)) _
        (supported_rows pivot base terminal _ seed.fields)
      · exact issued_queries g base words tower ext queryPoint foldPoint _
      · intro i j same
        change (queryPoint ((publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
          (publicTCReader seed.tc)).queries i)).1 =
          (queryPoint ((publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
          (publicTCReader seed.tc)).queries j)).1 ∧
          (queryPoint ((publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
          (publicTCReader seed.tc)).queries i)).2 =
          (queryPoint ((publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
          (publicTCReader seed.tc)).queries j)).2
        rw [issued_queries g base words tower ext queryPoint foldPoint _ i,
          issued_queries g base words tower ext queryPoint foldPoint _ j,same]
        exact ⟨rfl,rfl⟩
    · cases hs

theorem callDraw_leaf_coherent (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j,pub,replay))) : LeafCoherent pub :=
  attemptDraw_leaf_coherent pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig j.val (tape j) pub replay
    (callDraw_selected_attempt pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape j pub replay h)

end Simulator
end ManySpend.Rpl.B2c
end
#print axioms ManySpend.Rpl.B2c.render_published_sample
#print axioms ManySpend.Rpl.B2c.issued_queries
#print axioms ManySpend.Rpl.B2c.attemptDraw_leaf_coherent
#print axioms ManySpend.Rpl.B2c.callDraw_leaf_coherent
