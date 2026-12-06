import ComposeReplayXhp

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


theorem prefix_answer_coordinateX (pub : Publication) (tc : Reader40) (row : Nat) (hr : row < 15) (phase : Fin 3) :
    (⟨pub, transcriptAnswersX tc⟩ : GamePublication).answer10 (1+3*row+phase.val) =
      tc .prefixTranscript (posPrefix40 row phase.val) := by
  rw [transcript_answer_coordinateX pub tc _ (by omega)]
  have hd : (1+3*row+phase.val-1)/3 = row := by omega
  have hm : (1+3*row+phase.val-1)%3 = phase.val := by omega
  have nz : 1+3*row+phase.val ≠ 0 := by omega
  have range : 1+3*row+phase.val ≤ 81 := by omega
  simp only [transcriptCoordinateX, if_neg nz, if_pos range, hd, hm, if_pos hr]

/-- The first fifteen semantic rail answers are their source-run values. -/
theorem semantic_prefix_answersX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let d := attemptData7 (backbone21 s).data k st
    let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1
    let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)
    let tc := tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1
    let g : GamePublication := ⟨pub, transcriptAnswersX tc⟩
    ∀ row, row < 15 → ∀ phase : Fin 3,
      g.answer10 (1+3*row+phase.val) = H (semanticRowAddress36s H (startAddrX H s k st q.ready) messages row phase) := by
  intro H d c2 messages tc g row hr phase
  rw [prefix_answer_coordinateX pub tc row hr phase]
  by_cases early : row < 2
  · let r : Fin 2 := ⟨row, early⟩
    obtain ⟨ev, hev, lab, addr, val⟩ := early_rows_memberX t G k st reached pub q r phase
    have hash := hash_events38 s store sigma (fun (_ : Nat) ra => rhoT38 s store t ra) G.g G.hg ev hev
    rw [addr, val] at hash
    have ae : earlyAddrX H s k st q.ready r.val phase =
        semanticRowAddress36s H (startAddrX H s k st q.ready) messages row phase := by
      interval_cases row <;> fin_cases phase <;> rfl
    rw [ae] at hash
    have jp : posPrefix40 row phase.val = A40+3*row+phase.val := by simp [posPrefix40, early]
    rw [jp]
    exact hash.symm
  · let i := row-2
    have hi : i < 13 := by dsimp [i]; omega
    obtain ⟨ev, hev, lab, addr, val⟩ := later_semantic_coordinatesX t G k st reached pub q i hi phase
    have hash := hash_events38 s store sigma (fun (_ : Nat) ra => rhoT38 s store t ra) G.g G.hg ev hev
    rw [addr, val] at hash
    have er : 2+i = row := by dsimp [i]; omega
    have jp : posPrefix40 row phase.val = B40+5+3*i+phase.val := by
      simp [posPrefix40, early, i]
    rw [jp, ← er]
    exact hash.symm

#print axioms prefix_answer_coordinateX
#print axioms semantic_prefix_answersX
end PTOP.ComposeReplayX
end
