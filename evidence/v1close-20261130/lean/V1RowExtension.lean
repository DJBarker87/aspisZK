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

/-- Extend any bounded earlier execution with a prescribed row challenge,
preserving the ENTIRE earlier eval. Only the new absorb's freshness remains
as a source-shape obligation. Challenge/advance freshness is derived. -/
theorem extend_row_preserving {O : Type} (H : Hash) (p : Program Bytes State O)
    (x : AspisRR.Public) (state next : State) (r : Nat) (tag : Fin 256) (payload : Bytes) (q : Q4)
    (fresh : ∀ av ∈ (eval H p).1, av.1 ≠ semanticAbsorbAddress state r tag payload)
    (room : 2*(eval H p).1.length < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      (eval K (rowCode4 x state r tag payload)).2.challenge = q ∧
      (eval K (rowCode4 x state r tag payload)).2.advanced = next := by
  let old := ((eval H p).1.map Prod.fst).toFinset
  have hc : 2*old.card < 2^128 := by
    dsimp only [old]
    have hl := List.toFinset_card_le ((eval H p).1.map Prod.fst)
    simp only [List.length_map] at hl
    omega
  obtain ⟨u,hc,ha⟩ := unused_phase_key old hc
  let addr := rowAddresses state u r tag payload
  let answers : Fin 3 → State := ![u,challengeState q 0,next]
  let K := finiteOracle addr answers H
  have assigned :=  finiteOracle_at addr answers H (rowAddresses_injective state u r tag payload)
  have keep : ∀ av ∈ (eval H p).1, K av.1 = H av.1 := by
    intro av hav
    apply finiteOracle_else
    intro i he
    have hm : av.1 ∈ old := List.mem_toFinset.mpr (List.mem_map.mpr ⟨av,hav,rfl⟩)
    fin_cases i
    · exact fresh av hav he.symm
    · exact hc (he.symm ▸ hm)
    · exact ha (he.symm ▸ hm)
  have h0 : K (semanticAbsorbAddress state r tag payload) = u := assigned 0
  have h1 : K (challengeInput u) = challengeState q 0 := assigned 1
  have h2 : K (advanceInput u) = next := assigned 2
  refine ⟨K,eval_agree8 H K p keep,?_,?_⟩
  · simp only [rowCode4_eval,rowAnswers4,frameAddress,h0,h1,Row4.challenge]
    exact sample_challengeState q 0
  · simp only [rowCode4_eval,rowAnswers4,frameAddress,h0,h2]

#print axioms phaseKeys_card
#print axioms unused_phase_key
#print axioms rowAddresses_injective
#print axioms extend_row_preserving
end V1Close
