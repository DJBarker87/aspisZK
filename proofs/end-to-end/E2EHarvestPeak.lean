import E2EHarvestQuadratic
import E2EPortHG1MorningRootOrder
set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G3
open AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisE2E.CostK AspisE2E.PortH.G1.RootOrder
open AspisE2E.PortH.G1.DepositOccurrences

/-- Finite branching of an adaptive SHA program. No finiteness assumption
on the selector state, query alphabet, or transaction projection. -/
theorem observed_range {X : Type} (p : Program Bytes State X) :
    (Set.range fun H : Bytes → State => (eval H p).2).Finite := by
  induction p with
  | done x =>
    apply (Set.finite_singleton x).subset
    rintro _ ⟨H,rfl⟩
    exact Set.mem_singleton _
  | ask i k ih =>
    apply (Set.finite_iUnion ih).subset
    rintro _ ⟨H,rfl⟩
    exact Set.mem_iUnion.mpr ⟨H i,H,rfl⟩

/-- The maximum is witnessed by one consistent oracle. Taking the full
syntactic query tree could combine incompatible answers to the same key. -/
theorem reached_peak {X : Type} (p : Program Bytes State X) (cost : X → Nat) :
    ∃ G : Bytes → State, ∀ H, cost (eval H p).2 ≤ cost (eval G p).2 := by
  classical
  have finite := observed_range p
  have ne : finite.toFinset.Nonempty :=
    ⟨_,finite.mem_toFinset.mpr ⟨fun _ => default,rfl⟩⟩
  obtain ⟨x,h,maximum⟩ := Finset.exists_max_image finite.toFinset cost ne
  obtain ⟨G,rfl⟩ := finite.mem_toFinset.mp h
  exact ⟨G,fun H => maximum _ (finite.mem_toFinset.mpr ⟨H,rfl⟩)⟩

variable {X : Type} (p : Program Bytes State X) (tx : X → List ObservedTransaction13)
    (pool : solana_pubkey.Pubkey) (B : Nat)

def recoveryWidth : Nat :=
  let cost := fun x => max B (topPool pool (tx x)).length
  cost (eval (Classical.choose (reached_peak p cost)) p).2

theorem recoveryWidth_spec :
    let K := recoveryWidth p tx pool B
    B ≤ K ∧
    (∀ H, (topPool pool (tx (eval H p).2)).length ≤ K ∧
          (committedPoolRoots pool (tx (eval H p).2)).length ≤ K) ∧
    ∃ G, K = max B (topPool pool (tx (eval G p).2)).length := by
  let cost := fun x => max B (topPool pool (tx x)).length
  refine ⟨le_max_left _ _, ?_, Classical.choose (reached_peak p cost), rfl⟩
  intro H
  have top := (le_max_right B _).trans (Classical.choose_spec (reached_peak p cost) H)
  exact ⟨top, (marker_account pool _).2.2.length_le.trans top⟩

theorem recoveryWidth_le (K : Nat) :
    recoveryWidth p tx pool B ≤ K ↔
      B ≤ K ∧ ∀ H, (topPool pool (tx (eval H p).2)).length ≤ K := by
  obtain ⟨left,each,⟨G,exactG⟩⟩ := recoveryWidth_spec p tx pool B
  constructor
  · intro bound
    exact ⟨left.trans bound,fun H => (each H).1.trans bound⟩
  · rintro ⟨h,k⟩
    rw [exactG]
    exact max_le h (k G)

attribute [local instance] Classical.propDecidable

theorem recoveryWidth_of_messages (K : Nat) (width : B ≤ K)
    (submitted : (Bytes → State) → List (List solana_pubkey.Pubkey))
    (paired : ∀ H, List.Forall₂ (fun t message =>
      ∀ (j : Nat) (ix : solana_instruction.Instruction),
        ((t.1.instructions.flatMap directCalls22).filterMap rootIx)[j]? = some ix →
          message[j]? = some ix.program_id) (tx (eval H p).2) (submitted H))
    (slots : ∀ H, ((submitted H).flatten.filter (fun pid => decide (pid = pool))).length ≤ K) :
    recoveryWidth p tx pool B ≤ K :=
  (recoveryWidth_le p tx pool B K).mpr
    ⟨width,fun H => (charged_roots_of_indexed_programs pool K (paired H) (slots H)).1⟩

theorem recoveryWidth_room (Q P : Nat) :
    permutationRoom (Q + P + B) (P + 8064 * recoveryWidth p tx pool B) ↔
      ∀ H, permutationRoom (Q + P + B)
        (P + 8064 * max B (topPool pool (tx (eval H p).2)).length) := by
  obtain ⟨base,runs,⟨G,peak⟩⟩ := recoveryWidth_spec p tx pool B
  constructor
  · intro room H small
    have cap := max_le base (runs H).1
    exact (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left 8064 cap) P) 2).trans
      (room small)
  · intro each
    rw [peak]
    exact each G

#print axioms recoveryWidth_room
#print axioms reached_peak
#print axioms recoveryWidth_spec
#print axioms recoveryWidth_le
#print axioms recoveryWidth_of_messages
end AspisE2E.PortH.G3
