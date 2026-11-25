import ComposeReadback50bP
/- Pass 36 pivot port of lean/ComposeReadback50c.lean (sha256 43d917bb094eb98d): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Thirty-fourth pass (ComposeReadback50cP).  NEW file; imports ComposeReadback50bP only; no existing file edited.
(4) publish50: the publication as an explicit function of the TC slice, the TR slice and the decoded records, and its
    equality with the native publication of every receipt of a collision-free global run.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReadback50P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


section Publish50
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  {C D : Type} (s : CallInputs21 C D) (store : Store)

/-- The publication assembled from the decoded query positions, the TR reader and the decoded field groups. -/
def pubOf50 (qs : List Nat) (tr : Block33 → Nat → State) (Dd : Full F E 10 64 22) : PVSim.Causal.Publication :=
  ⟨(tr .prefixTranscript (PModel.offset 18 18 + 0),
    tr .prefixTranscript (2*2^18+6+(PModel.offset 18 18 + 0)),
    tr .opening (10+2*2^18+(PModel.offset 18 18 + 0))),
   recordsOf50 g rep ext Dd (tr .opening (10+2*2^18+(PModel.offset 18 18 + 0))),
   qs, openingsOf50 rep ext qs tr Dd⟩

/-- THE PUBLICATION FUNCTION.  An explicit function of the TC slice (opened positions), the decoded records and the TR
slice; no choice over runs, no determinacy premise. -/
def publish50 {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)
    (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) : Pi :=
  publish0 (pubOf50 g rep ext (decodePublic40 (tcReader40 (guarded33 s store) cu.1)).queries
    (trAt50 s store tr) (injectU cu.2.1 + cu.2.2.2))

theorem full50_decode (pub : PVSim.Causal.Publication) :
    injectU (decodeRecords23 g base words rep ext pub).1 + (decodeRecords23 g base words rep ext pub).2.2 =
      decodedFull23 g base words rep ext pub := by
  unfold decodeRecords23 recordCoordinates23
  simp

end Publish50

#print axioms full50_decode

section Native50

/-- (4) publish50 equals the native publication on the receipts of a collision-free global run (Glob38, not
CollEv38): the publication of any published receipt is rebuilt from the TC slice of its attempt, the TR slice of its
attempt and the decoded records of the publication itself.  Premises: those of records_value_instance42 pivot (the premises
of post_match42 pivot other than PubDet42); no determinacy premise. -/
theorem pubOf50_native {F E : Type} [Field F] [Field E] [Fintype F]
    (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (installed : s = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ G.g.out.attempts) (published : r.result.outcome = .published pub)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    pubOf50 g rep ext (decodePublic40 (tcReader40 (guarded33 s store)
        (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)).queries
      (trAt50 s store (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.2) (decodedFull23 g base words rep ext pub) = pub := by
  obtain ⟨usedStore,q,reached,p,hj,hrdy,heq⟩ := records_value_instance42 pivot s store sigma g base words rep ext
    layout tower pre index variant terminal allocateWeights allocateEvaluation data publicInput history domain
    queryPoint foldPoint earlyGuard traceGuard guard4 installed t G r pub member published terminalShape w26 addLaw hpre
    geometry chart baseLimb
  have hT := instance_witness_typed27 pivot g base rep ext pre index variant queryPoint foldPoint q.received hpre
  have geo := geometry usedStore q
  have cha := chart usedStore q
  have hdec := pub_queries_decoded47 t G r.index usedStore reached pub q
  have hqs := pub_queries47 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore pub q
  have hroots := roots_value50 G r.index usedStore reached pub q
  have hpad := attempt_padding27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore
    q.ready q.accepted
  have w18 : PModel.offset 18 18 + 0 < PModel.offset 18 19 := by
    have e1 : PModel.offset 18 19 = PModel.offset 18 18 + PModel.width 18 18 := rfl
    have e2 : PModel.width 18 18 = 1 := by simp [PModel.width]
    omega
  have r1 := trAt50_eq s store t r.index .prefixTranscript (PModel.offset 18 18 + 0)
    (tr_prefix1_50 _ w18).1 (tr_prefix1_50 _ w18).2
  have r2 := trAt50_eq s store t r.index .prefixTranscript (2*2^18+6+(PModel.offset 18 18 + 0))
    (tr_prefix2_50 _ w18).1 (tr_prefix2_50 _ w18).2
  have r3 := trAt50_eq s store t r.index .opening (10+2*2^18+(PModel.offset 18 18 + 0))
    (tr_openTree50 _ w18).1 (tr_openTree50 _ w18).2
  have hdq := hdec.symm.trans hqs
  have facts : ∀ (H : Hash) (k : Nat) (st : Store),
      (attemptInput27 H s k st).arith4 = liftArith421
        (arithmetic423 pivot g base layout words tower rep pre index variant terminal earlyGuard) ∧
      (attemptInput27 H s k st).arith5 = liftArith521 (arithmetic523 pivot g base layout words tower rep ext pre index variant
        g.node allocateWeights allocateEvaluation) ∧
      (attemptData7 (backbone21 s).data k st).encoder = encoderC123 pivot g base layout words tower rep pre index variant domain ∧
      (attemptInput27 H s k st).encodeC2 = (fun r => encodeC223 pivot g base layout words tower rep pre index variant domain
        (restrictReady21 r)) ∧
      (attemptInput27 H s k st).maskSum = (fun r hs => maskSum23 pivot g base layout words tower rep pre index variant
        (restrictReady21 r) hs) ∧
      (attemptInput27 H s k st).helper = helper23 pivot g layout rep pre index variant := by
    intro H k st
    rw [installed]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have padEq : ∀ rr, s.padding rr = padding23 pivot g base layout words tower rep rr := by
    intro rr; rw [installed]; rfl
  have hpad' := hpad.trans (padEq _)
  have F0 := facts (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) r.index usedStore
  obtain ⟨rb⟩ := stage_record27 pivot g base words rep ext layout tower pre index variant terminal allocateWeights
    allocateEvaluation _ _ _ pub q domain queryPoint foldPoint earlyGuard F0.1 F0.2.1 F0.2.2.1 F0.2.2.2.1
    F0.2.2.2.2.1 F0.2.2.2.2.2 hpad' terminalShape w26 addLaw (by rw [installed]; rfl) p hrdy hT geo cha baseLimb
  have typed := source_typed27 pivot g base _ hT p
  have P := payload_D50 pivot g base words rep ext pub _ (challengeOf22 g rep ext queryPoint foldPoint q.received)
    terminal domain rfl rfl cha geo typed baseLimb rb
  obtain ⟨ctx,seed,word,hrecords,htree⟩ := records_stage50 pivot g base words rep ext layout tower pre index variant
    terminal allocateWeights allocateEvaluation _ _ _ pub q domain queryPoint foldPoint earlyGuard F0.1 F0.2.1 F0.2.2.1
    F0.2.2.2.1 F0.2.2.2.2.1 F0.2.2.2.2.2 hpad' terminalShape w26 addLaw (by rw [installed]; rfl) p hrdy hT geo cha baseLimb
  have hroot := hroots.2 _ htree
  have hopen := openings_stage50 rep ext t G r.index usedStore reached pub q (by rw [installed]; rfl)
    (DF50 g base words rep ext pub) P.2.2.2.2.2.2.2.2.2.1 P.2.2.2.2.2.2.2.2.2.2.1 P.2.2.2.2.2.2.2.2.2.2.2
  apply pub_ext50
  · show (trAt50 _ _ (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript (PModel.offset 18 18 + 0),
      trAt50 _ _ (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.2 .prefixTranscript (2*2^18+6+(PModel.offset 18 18 + 0)),
      trAt50 _ _ (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.2 .opening (10+2*2^18+(PModel.offset 18 18 + 0))) = pub.roots
    rw [hroots.1, r1, r2, r3]
  · show recordsOf50 g rep ext (DF50 g base words rep ext pub)
      (trAt50 _ _ (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.2 .opening (10+2*2^18+(PModel.offset 18 18 + 0))) =
      pub.records
    rw [r3, ← hroot]
    exact hrecords.symm
  · exact hdec.symm
  · show openingsOf50 rep ext (decodePublic40 (tcReader40 (guarded33 s store)
        (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)).queries
      (trAt50 _ _ (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.2) (DF50 g base words rep ext pub) = pub.openings
    rw [hdq, hopen]


/-- publish50 returns the observation of the actual native publication, with no determinacy premise. -/
theorem publish50_eq {F E : Type} [Field F] [Field E] [Fintype F]
    (s : CallInputs21 (ArithmeticColumns23 F) (Columns F 10)) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State)
    (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
    (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (data : Nat → AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
    (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (earlyGuard : List Q4 → Bool)
    (traceGuard guard4 : PublicChallenges7 → Bool)
    (installed : s = instance23 pivot g base layout words tower rep ext pre index variant terminal data publicInput history
      domain queryPoint foldPoint earlyGuard traceGuard guard4 allocateWeights allocateEvaluation)
    {Pi : Type} (publish0 : PVSim.Causal.Publication → Pi)
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ G.g.out.attempts) (published : r.result.outcome = .published pub)
    (terminalShape : TraceReadsP.TerminalShape pivot g) (w26 : ∀ x, g.w 26 x = 0)
    (addLaw : ∀ a b : Q4, rep (Semantic.add a b) = rep a + rep b)
    (hpre : pre ∈ typedColumns base)
    (geometry : ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub),
      geoBase base (challengeOf22 g rep ext queryPoint foldPoint q.received))
    (chart : ∀ (usedStore : Store) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
        (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
        (attemptData7 (backbone21 s).data r.index usedStore) pub), ∀ i : Fin 22, ∀ k : Fin 4,
      domain (4*q.received.queries.getD i.val 0+k.val) = fibrePoint24
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cx i)
        ((challengeOf22 g rep ext queryPoint foldPoint q.received).cy i) k)
    (baseLimb : ∀ x : F, x ∈ base → (words.decode ((rep.symm x) 0) : F) = x) :
    publish50 g rep ext s store publish0
      ((t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1, decodeRecords23 g base words rep ext pub)
      (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).2.2 = publish0 pub := by
  unfold publish50
  dsimp only
  rw [full50_decode g base words rep ext pub]
  rw [pubOf50_native pivot s store sigma g base words rep ext layout tower pre index variant terminal allocateWeights
    allocateEvaluation data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4 installed
    t G r pub member published terminalShape w26 addLaw hpre geometry chart baseLimb]

end Native50

#print axioms pubOf50_native
#print axioms publish50_eq

end PTOP.ComposeReadback50P
end
