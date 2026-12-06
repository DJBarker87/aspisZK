import ComposeReplayXuk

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


/-- Every phase of the final rho block occurs in the attempt. -/
theorem opening_rho_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (phase : Fin 3) :
    let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k,.opening,B40+29+phase.val) ∧
      ((rhoRow10 g).reads)[phase.val]? = some (ev.ra.2,ev.val) := by
  intro g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have variant : (attemptData7 (backbone21 s).data k st).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp G.precheck).1
  obtain ⟨b,qr,start,first,salts,tree,second,query,before,pairs,qlen,payload,accepted⟩ :=
    opening_query_receiptX H s k st pub q variant
  obtain ⟨rho,hrho,row,pay,hbefore⟩ := stage_rho_blockX t G k st reached pub q
  have vals : ∀ p : Fin 3, ∃ ev ∈ G.g.evs, rho.reads[p.val]? = some (ev.ra.2,ev.val) ∧ ev.val = g.answer10 (112+p.val) := by
    intro p
    obtain ⟨ev,he,lab,rd,ans⟩ := opening_rho_phaseX t G k st reached pub q b qr rho start first salts tree second query qlen hrho p
    exact ⟨ev,he,rd,ans⟩
  obtain ⟨e0,_,r0,v0⟩ := vals ⟨0,by omega⟩
  obtain ⟨e1,_,r1,v1⟩ := vals ⟨1,by omega⟩
  obtain ⟨e2,_,r2,v2⟩ := vals ⟨2,by omega⟩
  have x0 := congrArg (Option.map Prod.snd) r0
  have x1 := congrArg (Option.map Prod.snd) r1
  have x2 := congrArg (Option.map Prod.snd) r2
  simp only [Block5.reads,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.map_some,Option.some.injEq] at x0 x1 x2
  have absorbed : rho.absorbed = g.answer10 112 := by simpa using x0.trans v0
  have squeezed : rho.squeezed = g.answer10 113 := by simpa using x1.trans v1
  have advanced : rho.advanced = g.answer10 114 := by simpa using x2.trans v2
  change rho.before = (match (scanner10 g).outcome with | .accepted _ state => state | .exhausted _ => zero) at hbefore
  have equal : (rhoRow10 g).reads = rho.reads := by
    simp only [rhoRow10,Block5.reads, ← pay, ← absorbed, ← squeezed, ← advanced, row]
    cases hs : (scanner10 g).outcome <;> simp only [hs] at hbefore ⊢ <;> rw [hbefore]
  obtain ⟨ev,he,lab,read,ans⟩ := opening_rho_phaseX t G k st reached pub q b qr rho start first salts tree second query qlen hrho phase
  exact ⟨ev,he,lab,by rw [equal]; exact read⟩

#print axioms opening_rho_memberX
end PTOP.ComposeReplayX
end
