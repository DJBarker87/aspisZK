import ComposeReplayXt3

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


/-- Every native arithmetic phase has the corresponding attempt TC value. -/
theorem arithmetic_phase_valueX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (j : Nat) (hj : j < 12) (phase : Fin 3) (a : Bytes) (v : State)
    (slot_added : (sourceArithmetic36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[3*j+phase.val]? = some (a,v)) :
    v = tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 .arithmetic (3*j+phase.val) := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  obtain ⟨pre,z,seen,row,eq⟩ := source_arithmetic_slot36s H s k st (3*j+phase.val) (a,v) slot_added
  have div : (3*j+phase.val)/3 = j := by omega
  have mod : (3*j+phase.val)%3 = phase.val := by omega
  rw [div] at seen
  have heq : (a,v) = rowSlotRead36s s.publicInput z phase := by
    have hphase : (⟨(3*j+phase.val)%3, by omega⟩ : Fin 3) = phase := Fin.ext mod
    simpa only [hphase] using eq
  let p : ArithPoint36s H s store := ⟨k,st,reached,pre,j,z,seen,phase⟩
  have shape : Shape35 s.publicInput.pubBytes.length (arithPointKind36s p) a := by
    have h := arith_point_shape36s H s store p
    have ha := congrArg Prod.fst heq
    simpa only [arithPointAddress36s, p, ← ha] using h
  have kne : arithPointKind36s p ≠ .statement := by
    dsimp [arithPointKind36s, p, rawPhaseKind36s, semanticKind35]
    fin_cases phase <;> split_ifs <;> decide
  have site := arithmetic_site36s j phase
  have val := tc_slot_value40b G k st reached .arithmetic (Or.inr (Or.inl rfl)) _ a v slot_added
    (arithPointKind36s p) shape kne (by rw [site]; simp) (by rw [site]; simp) (by
      intro e0 he0 heq
      rw [site] at heq
      rcases site_arith_row40 _ _ _ _ (by omega) phase.isLt heq with ⟨hb,hi⟩ | ⟨hb,hi⟩
      · exact Prod.ext hb (by rw [hi]; omega)
      · exfalso
        have bound := prefix_event_bound40 G e0 he0 hb
        have hB := B40_eq
        omega)
  have cover := slot_cover40 G k st reached .arithmetic (Or.inr (Or.inl rfl)) _ (a,v) slot_added
  have ht : tcIndex33 (.arithmetic,3*j+phase.val) := by
    unfold tcIndex33
    rw [site]
    trivial
  rw [rhoT38_tc40 t k _ _ cover ht, ← tcReader40_eq _ (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 _ _ cover ht] at val
  exact val

#print axioms arithmetic_phase_valueX
end PTOP.ComposeReplayX
end
