import ValidJoin44n2
import ValidJoin44g

noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EarlyRows PTOP.LateRowsPivot
open PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.ComposeArithmetic22P PTOP.ComposeInstance42P PTOP.ComposeStop45P PTOP.ComposeStopV
open PTOP.SpecAttempt (Public)
open PVSim.Causal PVSim.Prelude
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- Exact restatement of ModelCopyJoin44; no new premise or row.
Field 1 is GenuineColumns44: each Boolean row of the emitted 136-link
copy fold is clear, and encoded lane 26 equals its genuine helper.
Field 2 is LaneSums31: the full lane-26 sum and its off-active sum vanish.
Both are requested at each covered, clear, passing issued challenge,
conditional on the same compilation return. -/
def ModelCopyJoinRestated45 {E C D : Type} [Field E]
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store)
    (sp : DigestPublic) : Prop :=
  let pre := preOf39 (canonicalEmbedding42 base) compiled
  CompileReturn32 payment compiled → ∀ tc : TCs42 s store,
    CovPrefix37 s store → ¬ poleTC45 s store rep pre index variant tc →
     specPassT pivot base (PTOP.ConcreteSources.aSource base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store tc)
      (PTOP.ConcreteSources2Pivot.bTyped pivot g base (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g)) →
    GenuineColumns44 sp
      (emittedChallenge42 (issued42 g rep ext queryPoint foldPoint s store tc).challenge
        (issued42 g rep ext queryPoint foldPoint s store tc).eta)
      (encodeColumns42 (W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc)) ∧
    LaneSums31 (encodeColumns42 (W42 pivot g rep ext pre index variant queryPoint foldPoint s store tc))

theorem model_copy_join_restatement45 {E C D : Type} [Field E]
    (pivot : Fin 10 → Bool) (g : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (base : Subfield QM31Exact) (rep : _root_.Equiv Q4 QM31Exact) (ext : _root_.Equiv E5 E)
    (payment : Payment32) (compiled : I1.Compilation) (index : ℕ) (variant : R0P.Variant)
    (queryPoint : Nat → QM31Exact × QM31Exact) (foldPoint : Nat → E × E)
    (s : CallInputs21 C D) (store : Store) (sp : DigestPublic) :
    ModelCopyJoin44 pivot g base rep ext payment compiled index variant queryPoint foldPoint s store sp ↔
    ModelCopyJoinRestated45 pivot g base rep ext payment compiled index variant queryPoint foldPoint s store sp :=
  Iff.rfl

#check @ModelCopyJoin44
#check @GenuineColumns44
#check @LaneSums31
#check @CompileReturn32
#check @model_helper_genuine44
#check @registry_equals_copy_links26
#check @copy_rows_vals25
#check @copy_helper_v1_rows
#check @helper_sum_zero25_of_paired
#check @hcolhelp_endpoint26
#check @active_zero_of_not_endpoint26
#print axioms model_copy_join_restatement45
end I3
