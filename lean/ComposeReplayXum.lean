import ComposeReplayXul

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


/-- Every phase of every semantic row is present in the published attempt. -/
theorem semantic_rows_attemptX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (row : Nat) (hr : row < 27) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1.1 = k ∧ ((semanticRow10 g row).reads s.publicInput)[phase.val]? = some (ev.ra.2,ev.val) := by
  intro g
  by_cases early : row < 15
  · obtain ⟨ev,he,lab,read⟩ := semantic_prefix_memberX t G k st reached pub q row early phase
    exact ⟨ev,he,congrArg Prod.fst lab,read⟩
  · by_cases round : row < 25
    · let i : Fin 10 := ⟨row-15,by omega⟩
      obtain ⟨ev,he,lab,read⟩ := arithmetic_round_memberX t G k st reached pub q i phase
      have index : 15+i.val = row := by dsimp [i]; omega
      rw [index] at read
      exact ⟨ev,he,congrArg Prod.fst lab,read⟩
    · let i : Fin 2 := ⟨row-25,by omega⟩
      obtain ⟨ev,he,lab,read⟩ := arithmetic_circle_memberX t G k st reached pub q i phase
      have index : 25+i.val = row := by dsimp [i]; omega
      rw [index] at read
      exact ⟨ev,he,congrArg Prod.fst lab,read⟩


/-- Every reconstructed scanner read occurs in the published attempt. -/
theorem scanner_reads_attemptX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (e : Bytes × State)
    (member : e ∈ (scanner10 ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩).reads) :
    ∃ ev ∈ G.g.evs, ev.ra.1.1 = k ∧ e = (ev.ra.2,ev.val) := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
    (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
  have variant : (attemptData7 (backbone21 s).data k st).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp G.precheck).1
  obtain ⟨b,qr,start,first,salts,tree,second,query,before,pairs,qlen,payload,accepted⟩ :=
    opening_query_receiptX H s k st pub q variant
  have qscanner := scanner_receiptX t G k st reached pub q
  have eq : qr = scanner10 g := Option.some.inj (query.symm.trans qscanner)
  rw [← eq] at member
  obtain ⟨i,ib,hit⟩ := List.getElem_of_mem member
  have bound : i < 17 := by omega
  obtain ⟨ev,he,lab,read,ans⟩ := opening_query_phaseX t G k st reached pub q b qr start first salts tree second query i bound qlen
  have hread : qr.reads[i]? = some e := by rw [List.getElem?_eq_getElem ib,hit]
  exact ⟨ev,he,congrArg Prod.fst lab,Option.some.inj (hread.symm.trans read)⟩


#print axioms semantic_rows_attemptX
#print axioms scanner_reads_attemptX
end PTOP.ComposeReplayX
end
