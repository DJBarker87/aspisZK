import E2EHarvestSubmitted
import E2EPortHL5NightLegacyProjection

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.RootOrder

open Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.G3
open AspisE2E.PortH.G1.DepositOccurrences
open AspisE2E.PortH.L5.Night.LegacyMessage

attribute [local instance] Classical.propDecidable

private theorem ordered_prefix {A : Type} {ran submitted : List A}
    (atSlot : ∀ (j : Nat) a, ran[j]? = some a → submitted[j]? = some a) :
    ∃ tail, submitted = ran ++ tail := by
  induction ran generalizing submitted with
  | nil => exact ⟨submitted, rfl⟩
  | cons a rest ih =>
    have first := atSlot 0 a rfl
    cases submitted with
    | nil => cases first
    | cons b more =>
      have head : b = a := Option.some.inj first
      subst b
      obtain ⟨tail, suffix⟩ := ih (fun j v hv => atSlot (j + 1) v hv)
      exact ⟨tail, congrArg (List.cons a) suffix⟩

/-- Compose exact per-transaction instruction observations, preserving
positions and duplicates. An unreached submitted suffix remains in
the submitted list. -/
theorem executedRoots_sublist_of_indexed
    {ts : List ObservedTransaction13} {submitted : List (List solana_instruction.Instruction)}
    (paired : List.Forall₂ (fun tx message =>
      ∀ (j : Nat) (ix : solana_instruction.Instruction), ((tx.1.instructions.flatMap directCalls22).filterMap rootIx)[j]? = some ix →
        message[j]? = some ix) ts submitted) :
    (executedRoots ts).Sublist submitted.flatten := by
  induction paired with
  | nil => exact .slnil
  | @cons tx msg ts submitted head tail ih =>
    obtain ⟨suffix, equal⟩ := ordered_prefix head
    simpa only [executedRoots, List.flatMap_cons, List.flatten_cons] using
      (show ((tx.1.instructions.flatMap directCalls22).filterMap rootIx ++ executedRoots ts).Sublist
          (msg ++ submitted.flatten) from
        (show ((tx.1.instructions.flatMap directCalls22).filterMap rootIx).Sublist msg from
          equal ▸ List.sublist_append_left _ _).append ih)

/-- Only the program ID is needed to transport the root allowance.
This admits direct observations of the loaded program key from each
submitted message row without requiring reconstruction of its metas. -/
theorem executedRootPrograms_sublist_of_indexed
    {ts : List ObservedTransaction13} {submitted : List (List solana_pubkey.Pubkey)}
    (paired : List.Forall₂ (fun tx message =>
      ∀ (j : Nat) (ix : solana_instruction.Instruction), ((tx.1.instructions.flatMap directCalls22).filterMap rootIx)[j]? = some ix →
        message[j]? = some ix.program_id) ts submitted) :
    ((executedRoots ts).map solana_instruction.Instruction.program_id).Sublist submitted.flatten := by
  induction paired with
  | nil => exact .slnil
  | @cons tx msg ts submitted head tail ih =>
    let localPrograms :=
      ((tx.1.instructions.flatMap directCalls22).filterMap rootIx).map
        solana_instruction.Instruction.program_id
    have aligned : ∀ (j : Nat) p, localPrograms[j]? = some p → msg[j]? = some p := by
      intro j p found
      simp only [localPrograms, List.getElem?_map] at found
      obtain ⟨ix, atRoot, link⟩ := Option.map_eq_some_iff.mp found
      exact (head j ix atRoot).trans (congrArg some link)
    obtain ⟨suffix, equal⟩ := ordered_prefix aligned
    have front : localPrograms.Sublist msg := equal ▸ List.sublist_append_left _ _
    simpa only [executedRoots, List.flatMap_cons, List.map_append, List.flatten_cons, localPrograms] using
      front.append ih

/-- A decoded legacy row's resolved program key is at the same ordinal.
The wire row and its loaded-key alignment already occur in the local
legacy account/return proofs. -/
theorem legacy_program_at {count : Nat} (keys : Fin count → solana_pubkey.Pubkey)
    {message : Message} {compiled : List (Compiled count)}
    (resolved : message.resolve count = some compiled)
    {j : Nat} {wire : Instruction} (wireAt : message.instructions[j]? = some wire)
    (ix : solana_instruction.Instruction)
    (loaded : ∀ i : Fin count, i.val = wire.program.val → keys i = ix.program_id) :
    (compiled.map (fun row => keys row.1))[j]? = some ix.program_id := by
  obtain ⟨row, atRow, read⟩ := resolve_at resolved wireAt
  have linked := loaded row.1 (Instruction.resolve_accounts read).1
  simp only [List.getElem?_map, atRow, Option.map_some, linked]

theorem charged_roots_of_indexed_programs (pool : solana_pubkey.Pubkey) (K : Nat)
    {ts : List ObservedTransaction13} {submitted : List (List solana_pubkey.Pubkey)}
    (paired : List.Forall₂ (fun tx message =>
      ∀ (j : Nat) (ix : solana_instruction.Instruction), ((tx.1.instructions.flatMap directCalls22).filterMap rootIx)[j]? = some ix →
        message[j]? = some ix.program_id) ts submitted)
    (cap : (submitted.flatten.filter (fun p => decide (p = pool))).length ≤ K) :
    (topPool pool ts).length ≤ K ∧ (committedPoolRoots pool ts).length ≤ K := by
  have filtered := (executedRootPrograms_sublist_of_indexed paired).filter (fun p => decide (p = pool))
  have count := filtered.length_le.trans cap
  simp only [List.filter_map, List.length_map, Function.comp_def] at count
  have bound : (topPool pool ts).length ≤ K := by
    simpa only [top_count, submittedPool] using count
  exact ⟨bound, (marker_account pool ts).2.2.length_le.trans bound⟩

/-- Even with threaded endpoints and an exact submitted-instruction
prefix, the transaction count alone need not bound the Pool instruction
count in the admitted transaction model. -/
theorem one_transaction_two_pool_roots
    (ix : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo) (s : PhysicalAccountState) :
    ∃ tx : ObservedTransaction13,
      Transactions13 [tx] s s ∧ Thread21 tx.1.instructions s s ∧
      executedRoots [tx] = [ix, ix] ∧ (topPool ix.program_id [tx]).length = 2 := by
  let root := Execution21.call ix infos [] s s true (.atom s s)
  let tx : ObservedTransaction13 := (⟨[root, root], s, s, s, s, true⟩, [])
  refine ⟨tx, ⟨rfl, rfl⟩, .cons root [root] s s rfl (.cons root [] s s rfl (.nil s)), rfl, ?_⟩
  rw [top_count]
  simp [tx, root, executedRoots, directCalls22, rootIx, submittedPool]

#print axioms executedRoots_sublist_of_indexed
#print axioms legacy_program_at
#print axioms charged_roots_of_indexed_programs
#print axioms one_transaction_two_pool_roots
end AspisE2E.PortH.G1.RootOrder
