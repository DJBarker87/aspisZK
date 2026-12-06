import ComposeReplayXue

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


/-- The reconstructed scanner is the publishing stage's query receipt. -/
theorem scanner_receiptX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    q.op.queries = some (scanner10 ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
      (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩) := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let g : GamePublication := ⟨pub,transcriptAnswersX (tcReader40 (guarded33 s store)
    (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1)⟩
  obtain ⟨qr,query,before,payload,root,pairs,vals⟩ := query_receipt_valuesX t G k st reached pub q
  have len : qr.pairs.length = 8 := by rw [pairs,pairsAnswers5_length]
  have point (i : Nat) (hi : i < 8) (p : Pair5) (seen : qr.pairs[i]? = some p) :
      p = scannerPair10 g i := by
    have pv := vals i hi p seen
    have seen' : (pairsAnswers5 H 8 qr.absorbed)[i]? = some p := by rw [← pairs]; exact seen
    have hb : p.before = g.answer10 (95+2*i) := by
      rcases pair_previousX H 8 qr.absorbed i p seen' with ⟨zero,first⟩ | ⟨prev,pos,seenprev,previous⟩
      · subst i
        simpa using first.trans root
      · have seenprev' : qr.pairs[i-1]? = some prev := by rw [pairs]; exact seenprev
        have prevval := (vals (i-1) (by omega) prev seenprev').2
        have idx : 97+2*(i-1) = 95+2*i := by omega
        rw [idx] at prevval
        exact previous.trans prevval
    cases p with
    | mk s0 s1 s2 =>
      change s0 = _ at hb
      change s1 = _ ∧ s2 = _ at pv
      simp only [scannerPair10]
      rw [hb,pv.1,pv.2]
  have reconstructed : qr.pairs = (List.range 8).map (scannerPair10 g) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_range,len]
    · intro i hi hj
      have ib : i < qr.pairs.length := by simpa using hi
      have seen : qr.pairs[i]? = some qr.pairs[i] := List.getElem?_eq_getElem ib
      simp only [List.getElem_map,List.getElem_range]
      exact point i (by omega) qr.pairs[i] seen
  have equal : scanner10 g = qr := by
    cases qr with
    | mk s0 p0 a0 ps =>
      simp only [scanner10, QueryReceipt5.mk.injEq] at *
      exact ⟨before.symm,payload.symm,root.symm,reconstructed.symm⟩
  rw [← equal] at query
  exact query

#print axioms scanner_receiptX
end PTOP.ComposeReplayX
end
