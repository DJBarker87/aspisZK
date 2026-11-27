import ComposeReplayXum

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


/-- Every transcript replay pair occurs in the published attempt. -/
theorem transcriptLogX_member {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    ∀ e ∈ transcriptLogX s.publicInput pub (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1),
      ∃ ev ∈ G.g.evs, ev.ra.1.1 = k ∧ ev.ra.2 = e.1 ∧ ev.val = e.2 := by
  intro e member
  let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
    (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
  change e ∈ transcriptReads10 s.publicInput g at member
  simp only [transcriptReads10,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_range] at member
  rcases member with (((((start | sem) | openStart) | opening) | scan) | rho)
  · subst e
    obtain ⟨ev,he,lab,read⟩ := transcript_start_replay_memberX t G k st reached pub q
    have pair : (AspisRR.Repaired.frameAddress s.publicInput (.start pub.roots.1), g.answer10 0) = (ev.ra.2,ev.val) := by
      simpa only [transcriptReads10,List.singleton_append,List.cons_append,List.getElem?_cons_zero,Option.some.injEq] using read
    exact ⟨ev,he,congrArg Prod.fst lab,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  · obtain ⟨row,hr,hm⟩ := sem
    obtain ⟨i,ib,hit⟩ := List.getElem_of_mem hm
    have hi : i < 3 := by simpa [Row4.reads] using ib
    obtain ⟨ev,he,lab,read⟩ := semantic_rows_attemptX t G k st reached pub q row hr ⟨i,hi⟩
    have slot : ((semanticRow10 g row).reads s.publicInput)[i]? = some e := by rw [List.getElem?_eq_getElem ib,hit]
    have pair := Option.some.inj (slot.symm.trans read)
    exact ⟨ev,he,lab,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  · subst e
    obtain ⟨ev,he,lab,pair⟩ := opening_start_memberX t G k st reached pub q
    exact ⟨ev,he,congrArg Prod.fst lab,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  · obtain ⟨row,hr,hm⟩ := opening
    have range := List.mem_range'_1.mp hr
    obtain ⟨i,ib,hit⟩ := List.getElem_of_mem hm
    have hi : i < 3 := by simpa [Block5.reads] using ib
    have slot : ((openingRow10 g row).reads)[i]? = some e := by rw [List.getElem?_eq_getElem ib,hit]
    by_cases early : row < 30
    · let j : Fin 3 := ⟨row-27,by omega⟩
      obtain ⟨ev,he,lab,read⟩ := opening_first_memberX t G k st reached pub q j ⟨i,hi⟩
      have eq : 27+j.val = row := by dsimp [j]; omega
      rw [eq] at read
      have pair := Option.some.inj (slot.symm.trans read)
      exact ⟨ev,he,congrArg Prod.fst lab,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
    · have eq : row = 30 := by omega
      subst row
      obtain ⟨ev,he,lab,read⟩ := opening_thirty_memberX t G k st reached pub q ⟨i,hi⟩
      have pair := Option.some.inj (slot.symm.trans read)
      exact ⟨ev,he,congrArg Prod.fst lab,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  · obtain ⟨ev,he,lab,pair⟩ := scanner_reads_attemptX t G k st reached pub q e scan
    exact ⟨ev,he,lab,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩
  · obtain ⟨i,ib,hit⟩ := List.getElem_of_mem rho
    have hi : i < 3 := by simpa [Block5.reads] using ib
    have slot : ((rhoRow10 g).reads)[i]? = some e := by rw [List.getElem?_eq_getElem ib,hit]
    obtain ⟨ev,he,lab,read⟩ := opening_rho_memberX t G k st reached pub q ⟨i,hi⟩
    have pair := Option.some.inj (slot.symm.trans read)
    exact ⟨ev,he,congrArg Prod.fst lab,(congrArg Prod.fst pair).symm,(congrArg Prod.snd pair).symm⟩

#print axioms transcriptLogX_member
end PTOP.ComposeReplayX
end
