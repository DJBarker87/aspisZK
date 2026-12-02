import AspisPrivacyCertificate63_68bm

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem query_first_three_length68 (H : Hash) (st : State) (payload : Bytes)
    (j : Nat) (bound_added : j < 3) (addr : Bytes) (value : State)
    (slot_added : (queryAnswers5 H st payload).reads[1+2*j]? = some (addr,value)) :
    addr.length = 33 := by
  interval_cases j <;>
    simp only [queryAnswers5,QueryReceipt5.reads,pairsAnswers5,Pair5.reads,
      List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      Nat.reduceAdd,Nat.reduceMul,List.getElem?_cons_zero,List.getElem?_cons_succ] at slot_added
  all_goals
    have width_added := congrArg (fun z : Bytes × State => z.1.length) (Option.some.inj slot_added)
    simpa only [(phase_lengths35 _).2.2.1] using width_added.symm

/-- Native scanner acceptance once its literal receipt segment is attached.
No local slot-value, freshness or producer premise remains. -/
theorem publication_query_accept68 {C D : Type} (s0 : CallInputs21 C D) (enabled changed : Bool)
    (guard_added : sourcePublicCheck s0.publicInput = true) (st : State) (payload : Bytes)
    (before after : List (Bytes × State))
    (late_added : 2200000 ≤ before.length+1)
    (range_added : before.length+5 < 28423216)
    (segment_added : (eval (switchedHash68 (publicationFixture68 s0 enabled) [] changed)
      (honestCallGuarded21 (withCoins50 (publicationFixture68 s0 enabled)
        (publicationCoins68 changed)) [])).1 =
      before ++ (queryAnswers5 (switchedHash68 (publicationFixture68 s0 enabled) [] changed)
        st payload).reads ++ after) :
    ∃ positions selected,
      (queryAnswers5 (switchedHash68 (publicationFixture68 s0 enabled) [] changed)
        st payload).outcome = .accepted positions selected := by
  let H := switchedHash68 (publicationFixture68 s0 enabled) [] changed
  apply query_wide_success68 H st payload (before.length+1) (by omega)
  intro j bound_added addr value slot_added
  have width_added := query_first_three_length68 H st payload j bound_added addr value slot_added
  have local_bound_added : 1+2*j < (queryAnswers5 H st payload).reads.length := by
    rw [queryAnswers5_reads_length]
    omega
  have global_slot_added : (eval H (honestCallGuarded21
      (withCoins50 (publicationFixture68 s0 enabled) (publicationCoins68 changed)) [])).1[before.length+(1+2*j)]? = some (addr,value) := by
    rw [segment_added,List.append_assoc,List.getElem?_append,
      if_neg (by omega : ¬ before.length+(1+2*j) < before.length),Nat.add_sub_cancel_left,
      List.getElem?_append,if_pos local_bound_added]
    exact slot_added
  have value_added := publication_phase_value68 s0 enabled changed guard_added
    (before.length+(1+2*j)) (by omega) (by omega) addr value width_added global_slot_added
  exact value_added.trans (congrArg wideIndex68 (by omega))

#print axioms query_first_three_length68
#print axioms publication_query_accept68
end PTOP.AspisPrivacyCertificate62
