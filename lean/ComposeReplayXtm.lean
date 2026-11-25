import ComposeReplayXtl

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


/-- ADDED slot and TC hypotheses identify an opening read in the attempt slice. -/
theorem opening_tc_valueX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (j : Nat) (tc_added : tcIndex33 (.opening,j)) (a : Bytes) (v : State)
    (slot_added : (sourceOpening36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[j]? = some (a,v)) :
    v = tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 .opening j := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let domain := sourceWhole35 s store (cut38 store) (replay38 s store G.g) sigma
  obtain ⟨p,site,addr⟩ := source_opening_slot_point36s s store (cut38 store) (replay38 s store G.g) sigma
    G.guard G.precheck k st reached j (a,v) slot_added
  have shape : Shape35 s.publicInput.pubBytes.length (openingSlotKind36s p) a := by
    have h := opening_slot_shape36s H s store domain G.guard p
    simpa only [addr] using h
  have kne : openingSlotKind36s p ≠ .statement := by
    cases p with
    | start p => simp [openingSlotKind36s]
    | salt p =>
      cases p with
      | statement n =>
        have ns := (tc_not_stmt40 .opening j tc_added).1
        apply False.elim
        apply ns
        have hs := congrArg Prod.snd site
        simpa [openingSlotSite36s,preludePointSite36s] using hs.symm
      | precommit => simp [openingSlotKind36s,preludePointKind36s]
      | maskSeed => simp [openingSlotKind36s,preludePointKind36s]
      | maskBlock => simp [openingSlotKind36s,preludePointKind36s]
      | sourceSeed => simp [openingSlotKind36s,preludePointKind36s]
      | poolBinding => simp [openingSlotKind36s,preludePointKind36s]
      | dSeed => simp [openingSlotKind36s,preludePointKind36s]
      | dBlock => simp [openingSlotKind36s,preludePointKind36s]
      | salt => simp [openingSlotKind36s,preludePointKind36s]
    | tree p =>
      simp only [openingSlotKind36s,forestPointKind36s]
      split_ifs
      · cases p.source.tree <;> decide
      · decide
    | tail p =>
      cases p with
      | row p =>
        simp only [openingSlotKind36s,openingTailKind36s,openingPointKind36s,rawPhaseKind36s,openingKind35]
        split_ifs <;> decide
      | query p =>
        cases p <;> simp [openingSlotKind36s,openingTailKind36s,queryPointKind36s] <;> split_ifs <;> decide
      | rho p =>
        simp only [openingSlotKind36s,openingTailKind36s,rawPhaseKind36s]
        split_ifs <;> decide
  have val := opening_value40 G k st reached j tc_added a v slot_added (openingSlotKind36s p) shape kne
  have cover := slot_cover40 G k st reached .opening (Or.inr (Or.inr rfl)) j (a,v) slot_added
  rw [rhoT38_tc40 t k _ _ cover tc_added,
    ← tcReader40_eq _ (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 _ _ cover tc_added] at val
  exact val

#print axioms opening_tc_valueX
end PTOP.ComposeReplayX
end
