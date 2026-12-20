import E2EHarvestCallLevels
import E2EPortHG1MorningNestedStack

set_option autoImplicit false
noncomputable section
namespace AspisE2E.PortH.G3
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.InvocationEnv7 AspisE2E.PortH.Night.AttemptedCalls
open AspisE2E.PortH.G1.DepositOccurrences

attribute [local instance] Classical.propDecidable
variable (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)

theorem levels_at {e : Execution21} {d n : Nat}
    (mem : ((e,d),n) ∈ poolLevels pool ts) :
    (allLevels ts)[n]? = some (e,d) ∧ (physicalCalls ts)[n]? = some e ∧
      atProgram pool e = true := by
  obtain ⟨inside, selected⟩ := List.mem_filter.mp mem
  obtain ⟨_,lt,atIndex⟩ := List.mem_zipIdx inside
  simp only [Nat.zero_add, Nat.sub_zero] at lt atIndex
  have he : (allLevels ts)[n]? = some (e,d) := by
    rw [List.getElem?_eq_getElem lt, ← atIndex]
  refine ⟨he, ?_, selected⟩
  rw [← allLevels_calls, List.getElem?_map, he]
  rfl

/-- Full runtime observation indexed by the original call position. The
physical depth is computed from the tree. The equality to a Usize value
requires representability and cannot silently wrap. -/
def physicalStack (env : Nat → InvocationSyscalls7) : Prop :=
  ∃ top : Usize, solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
    ∀ n ix infos sg before after ok body d,
      (allLevels ts)[n]? = some (.call ix infos sg before after ok body, d) →
      ix.program_id = pool → d ≠ 0 →
      ∃ height : Usize, height.val = top.val + d ∧
        AspisContracts.RuntimeStackHeight.stackHeightAt (fun j => (env j).stackHeight)
          (physicalCalls ts) n ix infos (.call ix infos sg before after ok body) height

theorem poolLevels_length :
    (poolLevels pool ts).length = (observedPoolAttempts pool ts).length := by
  simpa only [List.length_map] using congrArg List.length (poolLevels_calls pool ts)

def poolEnv (env : Nat → InvocationSyscalls7)
    (i : Fin (observedPoolAttempts pool ts).length) : InvocationSyscalls7 :=
  env ((poolLevels pool ts)[i.val]'((poolLevels_length pool ts).symm ▸ i.isLt)).2

theorem nested_of_physical (env : Nat → InvocationSyscalls7) (row : physicalStack pool ts env) :
    nestedDepth pool ts (poolEnv pool ts env) := by
  obtain ⟨top,constant,read⟩ := row
  intro i marker
  have lt : i.val < (poolLevels pool ts).length := by rw [poolLevels_length]; exact i.isLt
  rw [← poolLevels_markers, List.getElem?_map, List.getElem?_eq_getElem lt] at marker
  unfold poolEnv
  have mem := List.getElem_mem (l := poolLevels pool ts) lt
  generalize (poolLevels pool ts)[i.val] = r at marker mem ⊢
  rcases r with ⟨⟨e,d⟩,n⟩
  obtain ⟨index,actual,selected⟩ := levels_at pool ts mem
  have nonzero : d ≠ 0 := by
    intro zero
    subst d
    cases marker
  cases e with
  | atom => cases selected
  | seq => cases selected
  | call ix infos sg before after ok body =>
    obtain ⟨height,eq,stack⟩ := read n ix infos sg before after ok body d index
      (of_decide_eq_true selected) nonzero
    refine ⟨height, top, stack ⟨actual, sg, before, after, ok, body, rfl⟩, constant, ?_⟩
    intro same
    rw [same] at eq
    omega

#print axioms levels_at
#print axioms nested_of_physical
end AspisE2E.PortH.G3
