import AspisBlitzRustConvW14Step1
import AspisBlitzRustConvW5Caller
import AspisAcceptanceParserCut
import AspisSemanticVerifiedBegin
import AspisSemanticFinishArithmeticSource
import AspisSemanticTerminalCall

/-! STEP 2 (W15): Filter lemma for `TransitionConsistent sp`:
if `TransitionConsistent sp` fails then the emitted verifier rejects (`¬ ∃ input, RustAccepts c H input`
and `rustVerdict H c = false`) for every oracle `H` (under the inherited `sliceArrayNe` contract).
Defines `callerFilter2 := callerFilter ∨ ¬ EntryTransitionConsistent` and proves `callerFilter2_rejects`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW15
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1 OraclePortStoredExperimentC4
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Relation AspisRefine.Semantic
open AspisRefine.SemanticTranscript
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_tree_profile
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConvW5 AspisBlitzRustConvW14
attribute [local instance] Classical.propDecidable

private theorem pair_capacity_eq_w15 : POOL_V1_PAIR_CAPACITY = .ok 1048576#u64 := by
  unfold POOL_V1_PAIR_CAPACITY POOL_V1_PAIR_TREE_DEPTH
  simp [HShiftLeft.hShiftLeft, ShiftLeft.shiftLeft, UScalar.shiftLeft, BitVec.shiftLeft]
  rfl

private theorem bne_false_eq {α : Type} [BEq α] [LawfulBEq α] (a b : α)
    (h : ¬ (a != b) = true) : a = b := by
  by_contra hne
  exact h (bne_iff_ne.mpr hne)

theorem transitionConsistent_of_validate_transition (sp : SemanticPublic)
    (h : validate_transition sp = .ok (.Ok ())) :
    TransitionConsistent sp := by
  unfold validate_transition at h
  rw [pair_capacity_eq_w15] at h
  trace_success h
  all_goals
    dsimp only [TransitionConsistent, TransitionFrontierConsistent]
    have ⟨c0, hc, hloop⟩ : ∃ c0,
        bounded_append_carry sp.transition.live_snapshot.next_pair_index = .ok c0 ∧
        validate_transition_loop { start := 0#usize, «end» := 20#usize }
          sp.transition.live_snapshot.frontier
          sp.transition.candidate_afterstate.next_frontier
          sp.transition.live_snapshot.next_pair_index c0 = .ok (.Ok ()) := by
      apply Exists.intro
      constructor <;> assumption
    refine ⟨?_, ?_, ?_⟩
    · exact bne_false_eq sp.transition.live_snapshot.sequence
        sp.transition.live_snapshot.next_pair_index (by assumption)
    · have hge : ¬ (sp.transition.live_snapshot.next_pair_index ≥ 1048576#u64) := by assumption
      scalar_tac
    · intro carry hcarry
      have e := Result.ok_injective (hc.symm.trans hcarry)
      rw [← e]
      exact hloop

section
attribute [local irreducible] validate_transition

private theorem validate_transition_of_terminal_parts
    (sp : SemanticPublic)
    (selected : Array aspis_core.field.QM31 84#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta : aspis_core.field.QM31)
    (zc : Array aspis_core.field.QM31 10#usize)
    (mu : aspis_core.field.QM31)
    (out : aspis_core.field.QM31)
    (a : Array aspis_core.field.QM31 16#usize)
    (m : Array aspis_core.field.QM31 10#usize)
    (g : aspis_core.field.QM31)
    (ht : terminal_parts sp selected point lambda chi theta zc mu = .ok (.Ok (out, a, m, g))) :
    validate_transition sp = .ok (.Ok ()) := by
  unfold terminal_parts at ht
  trace_success ht
  all_goals
    have ⟨x1, x2, x3, x4, x5, x6, hcomp⟩ : ∃ x1 x2 x3 x4 x5 x6,
        composition_parts sp selected point lambda chi theta = .ok (.Ok (x1, x2, x3, x4, x5, x6)) := by
      apply Exists.intro; apply Exists.intro; apply Exists.intro
      apply Exists.intro; apply Exists.intro; apply Exists.intro; assumption
    unfold composition_parts at hcomp
    trace_success hcomp
    all_goals
      have ⟨u, hu⟩ : ∃ u : Unit, validate_transition sp = .ok (.Ok u) := by
        apply Exists.intro
        assumption
      cases u
      exact hu

end

theorem validate_transition_of_rustAccepts
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (c : EntryContext) (H : Bytes → State) (input : Input)
    (h : RustAccepts c H input) :
    ∀ s pub proof sp,
      callerInputs c = .ok (.Ok (s, pub, proof)) →
      r0.Public.semantic pub = .ok sp →
      validate_transition sp = .ok (.Ok ()) := by
  obtain ⟨o, ho, _⟩ := h
  obtain ⟨s0, pub0, proof0, hci0, hcap⟩ := entry_caller_inputs (captureFinish (dig H))
    c.program_id c.accounts c.data c.current_slot o ho
  obtain ⟨out0, rfl, hfin⟩ := capture_success (dig H) s0 pub0 proof0 o hcap
  have hvh := finish_success (dig H) s0 pub0 proof0 out0 hfin
  obtain ⟨hadmit, prepared, gout, hprep, _⟩ :=
    Parser.verify_success_prepare (dig H) pub0 proof0 () .NONE hvh
  obtain ⟨scratch, parsed', source, _, _, hpath, _, hcont⟩ :=
    (Parser.prepare_packed_ok_iff ContractNe (dig H) pub0 proof0 () .NONE _ gout prepared hadmit).mp hprep
  have hbuf := Parser.allocated_cut_buffered proof0 scratch source hpath
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprefix⟩ :=
    (Parser.packed_buffered_path_iff ContractNe proof0 source).mp hbuf
  obtain ⟨sem, hs, _⟩ := Parser.prepare_prefix_success (dig H) pub0 () .NONE _ gout source prepared hcont
  have hverify := Parser.prefix_semantic_call (dig H) pub0 () source sem hprefix hs
  obtain ⟨p, _, tr, challenges, _, _, _, hf⟩ :=
    verified_begin_source H pub0 source.1.semantic sem hverify
  obtain ⟨_, _, _, claims, terminal, _, _, _, _, _, _, _, _, _, _, _, _, _, hterm, _⟩ :=
    verify_finish_arithmetic_source H pub0 p tr challenges sem hf
  obtain ⟨selected, sp0, _, _, _, _, hp, ht⟩ :=
    terminal_qm31_source pub0 claims _ challenges terminal hterm
  have hvt0 := validate_transition_of_terminal_parts sp0 selected _ _ _ _ _ _ _ _ _ _ ht
  intro s pub proof sp hci hsp
  have e : (Result.ok (core.result.Result.Ok (s0, pub0, proof0)) :
      Result (core.result.Result CallerInputs solana_program_error.ProgramError)) =
      Result.ok (core.result.Result.Ok (s, pub, proof)) := hci0.symm.trans hci
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at e
  obtain ⟨_, rfl, _⟩ := e
  have esp : sp0 = sp := Result.ok_injective (hp.symm.trans hsp)
  rw [← esp]
  exact hvt0

def EntryTransitionConsistent (c : EntryContext) : Prop :=
  ∀ s pub proof sp,
    callerInputs c = .ok (.Ok (s, pub, proof)) →
    r0.Public.semantic pub = .ok sp →
    TransitionConsistent sp

def callerFilter2 (c : EntryContext) : Bool :=
  callerFilter c || decide (¬ EntryTransitionConsistent c)

theorem callerFilter2_rejects
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (c : EntryContext) (hS : callerFilter2 c = true) (H : Bytes → State) :
    ¬ ∃ input, RustAccepts c H input := by
  unfold callerFilter2 at hS
  rw [Bool.or_eq_true] at hS
  rcases hS with h1 | h2
  · exact callerFilter_rejects c h1 H
  · rintro ⟨input, hacc⟩
    apply of_decide_eq_true h2
    intro s pub proof sp hci hsp
    exact transitionConsistent_of_validate_transition sp
      (validate_transition_of_rustAccepts ContractNe c H input hacc s pub proof sp hci hsp)

theorem callerFilter2_verdict_false
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (c : EntryContext) (hS : callerFilter2 c = true) (H : Bytes → State) :
    rustVerdict H c = false := by
  unfold rustVerdict
  exact decide_eq_false (callerFilter2_rejects ContractNe c hS H)

theorem callerFilter2_false_parts (c : EntryContext) (hS : callerFilter2 c = false) :
    callerFilter c = false ∧ EntryTransitionConsistent c := by
  unfold callerFilter2 at hS
  cases h1 : callerFilter c <;> cases h2 : decide (¬ EntryTransitionConsistent c) <;> simp_all

#check @callerFilter2_rejects
#print axioms callerFilter2_rejects
#print axioms callerFilter2_verdict_false

end AspisBlitzRustConvW15
end
