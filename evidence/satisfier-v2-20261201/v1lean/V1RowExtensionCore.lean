import V1PrescribedArithmetic
import ComposeCheckZeroSuffixOracle

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeCheckZero PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
attribute [local irreducible] Finset.univ challengeState

/-- Keys whose phase address has already been read. This finite set is used
only in an existence proof; no concrete state enumeration is evaluated. -/
def phaseKeys (old : Finset Bytes) (phase : Bool) : Finset State :=
  Finset.univ.filter (fun s => phaseInput35 s phase ∈ old)

theorem phaseKeys_card (old : Finset Bytes) (phase : Bool) :
    (phaseKeys old phase).card ≤ old.card := by
  apply Finset.card_le_card_of_injOn (fun s => phaseInput35 s phase)
  · intro s hs
    exact (Finset.mem_filter.mp hs).2
  · intro s hs t ht he
    exact (phase_key35 s t phase phase he).1

theorem unused_phase_key (old : Finset Bytes) (room : 2*old.card < 2^128) :
    ∃ u : State, challengeInput u ∉ old ∧ advanceInput u ∉ old := by
  have hc : (phaseKeys old false ∪ phaseKeys old true).card < 2^128 := by
    have hu := Finset.card_union_le (phaseKeys old false) (phaseKeys old true)
    have h0 := phaseKeys_card old false
    have h1 := phaseKeys_card old true
    omega
  obtain ⟨u,_,hu⟩ := sample_avoiding Semantic.zero _ hc
  refine ⟨u,?_,?_⟩
  · intro hm
    apply hu
    apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
  · intro hm
    apply hu
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩

def rowAddresses (s u : State) (r : Nat) (tag : Fin 256) (payload : Bytes) : Fin 3 → Bytes :=
  ![semanticAbsorbAddress s r tag payload,challengeInput u,advanceInput u]

theorem rowAddresses_injective (s u : State) (r : Nat) (tag : Fin 256) (payload : Bytes) :
    Function.Injective (rowAddresses s u r tag payload) := by
  have hc : semanticAbsorbAddress s r tag payload ≠ challengeInput u := by
    intro he
    have hl := congrArg List.length he
    simp only [semantic_length35,challengeInput,List.length_append,bytes_length,List.length_singleton] at hl
    omega
  have ha : semanticAbsorbAddress s r tag payload ≠ advanceInput u := by
    intro he
    have hl := congrArg List.length he
    simp only [semantic_length35,advanceInput,List.length_append,bytes_length,List.length_singleton] at hl
    omega
  have hp : challengeInput u ≠ advanceInput u := by
    intro he
    have hf := (phase_key35 u u false true he).2
    cases hf
  intro i j he
  fin_cases i <;> fin_cases j <;>
    simp only [rowAddresses,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons] at he ⊢
  all_goals first | rfl | exact (hc he).elim | exact (hc he.symm).elim |
    exact (ha he).elim | exact (ha he.symm).elim | exact (hp he).elim | exact (hp he.symm).elim

/-- Pure three-answer computation, with the oracle abstract and no finite
table or sampler term unfolded. -/
theorem row_answers_exact (H : Hash) (x : AspisRR.Public) (state absorbed squeezed next : State)
    (r : Nat) (tag : Fin 256) (payload : Bytes)
    (h0 : H (semanticAbsorbAddress state r tag payload) = absorbed)
    (h1 : H (challengeInput absorbed) = squeezed) (h2 : H (advanceInput absorbed) = next) :
    (eval H (rowCode4 x state r tag payload)).2.challenge = Semantic.sample squeezed ∧
    (eval H (rowCode4 x state r tag payload)).2.advanced = next := by
  rw [rowCode4_eval]
  constructor
  · change Semantic.sample (H (challengeInput (H (semanticAbsorbAddress state r tag payload)))) = _
    rw [h0,h1]
  · change H (advanceInput (H (semanticAbsorbAddress state r tag payload))) = next
    rw [h0,h2]

#print axioms phaseKeys_card
#print axioms unused_phase_key
#print axioms rowAddresses_injective
#print axioms row_answers_exact
end V1Close
