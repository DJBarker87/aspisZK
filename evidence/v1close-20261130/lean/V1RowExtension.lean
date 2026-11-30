import V1RowExtensionCore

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
    · apply hc
      change challengeInput u = av.1 at he
      rw [he]
      exact hm
    · apply ha
      change advanceInput u = av.1 at he
      rw [he]
      exact hm
  have h0 : K (semanticAbsorbAddress state r tag payload) = u := assigned 0
  have h1 : K (challengeInput u) = challengeState q 0 := assigned 1
  have h2 : K (advanceInput u) = next := assigned 2
  have hr := row_answers_exact K x state u (challengeState q 0) next r tag payload h0 h1 h2
  exact ⟨K,eval_agree8 H K p keep,hr.1.trans (sample_challengeState q 0),hr.2⟩

#print axioms extend_row_preserving
end V1Close
