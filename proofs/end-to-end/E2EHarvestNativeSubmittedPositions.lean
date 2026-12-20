import E2EHarvestNativeReceiptReplay
import E2EHarvestSubmitted

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Payment AspisRefine.Pool.VaultConfig.Sequence13
open AspisE2E.PortH.G3

attribute [local instance] Classical.propDecidable

/-- A sublist proof assigns a distinct increasing source ordinal to
each retained occurrence, even when the list contains equal values. -/
theorem sublist_positions {A : Type} {xs ys : List A} (sub : xs.Sublist ys) :
    ∃ position : Fin xs.length → Fin ys.length,
      StrictMono position ∧ ∀ i, ys.get (position i) = xs.get i := by
  induction sub with
  | slnil =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons a sub ih =>
    obtain ⟨position, ordered, aligned⟩ := ih
    refine ⟨fun i => (position i).succ, ?_, ?_⟩
    · intro i j before
      exact Fin.succ_lt_succ_iff.mpr (ordered before)
    · intro i
      exact aligned i
  | cons_cons a sub ih =>
    obtain ⟨position, ordered, aligned⟩ := ih
    let lifted : Fin (_ + 1) → Fin (_ + 1) := Fin.cases 0 (fun i => (position i).succ)
    refine ⟨lifted, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Fin.cases (fun impossible => False.elim ((lt_irrefl _) impossible))
          (fun j _ => Fin.succ_pos _) j
      · refine Fin.cases ?_ (fun j before => ?_) j
        · exact fun impossible => False.elim (Fin.not_lt_zero _ impossible)
        · exact Fin.succ_lt_succ_iff.mpr (ordered (Fin.succ_lt_succ_iff.mp before))
    · intro i
      refine Fin.cases rfl (fun j => ?_) i
      exact aligned j

/-- The Pool's terminal program and discriminator as seen in the
submitted instruction. The source receipt still carries runtime infos. -/
def submittedTerminal (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction) : Prop :=
  ix.program_id = pool ∧ ix.data.slice.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8]

private theorem terminal_roots_sublist (pool : solana_pubkey.Pubkey) (roots : List Execution21) :
    ((roots.filter (fun e => decide (terminalRoot pool e))).filterMap rootIx).Sublist
      ((roots.flatMap directCalls22).filterMap rootIx) := by
  induction roots with
  | nil => exact .slnil
  | cons root tail ih =>
    cases root with
    | atom b a =>
      have rejected : ¬ terminalRoot pool (.atom b a) := fun h => h
      simpa only [List.filter_cons, rejected, decide_false, Bool.false_eq_true,
        ite_false, List.flatMap_cons, directCalls22, List.nil_append] using ih
    | seq a b =>
      have rejected : ¬ terminalRoot pool (.seq a b) := fun h => h
      simpa only [List.filter_cons, rejected, decide_false, Bool.false_eq_true,
        ite_false, List.flatMap_cons, directCalls22, List.filterMap_append, List.append_assoc] using
        ih.trans (List.sublist_append_right
          ((directCalls22 a ++ directCalls22 b).filterMap rootIx) _)
    | call ix infos signers before after success body =>
      have same : terminalRoot pool (.call ix infos signers before after success body) =
          submittedTerminal pool ix := rfl
      by_cases terminal : submittedTerminal pool ix
      · simpa only [List.filter_cons, same, terminal, decide_true,
          ite_true, List.flatMap_cons, directCalls22, List.singleton_append, List.filterMap_cons, rootIx]
          using ih.cons_cons ix
      · simpa only [List.filter_cons, same, terminal, decide_false,
          Bool.false_eq_true, ite_false, List.flatMap_cons, directCalls22, List.singleton_append,
          List.filterMap_cons, rootIx] using ih.cons ix

/-- Restrict the physical execution order to the exact committed ASQ8
instruction occurrences. Nonterminal roots and failed transactions
can be skipped only through the explicit sublist construction. -/
theorem committed_terminal_instructions_sublist_executed
    (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) :
    ((committedTerminals pool ts).filterMap rootIx).Sublist (executedRoots ts) := by
  induction ts with
  | nil => exact .slnil
  | cons tx tail ih =>
    unfold committedTerminals executedRoots at *
    simp only [List.flatMap_cons, List.filterMap_append]
    cases committed : tx.1.committed with
    | false =>
      simp only [committed, Bool.false_eq_true, ite_false, List.nil_append, List.filterMap_nil]
      exact ih.trans (List.sublist_append_right _ _)
    | true =>
      simp only [committed, ite_true]
      exact (terminal_roots_sublist pool tx.1.instructions).append ih

/-- The original physical submission contract yields a strictly
increasing injection into submitted terminal instruction ordinals. -/
theorem committed_terminal_submitted_positions
    (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (submitted : List solana_instruction.Instruction)
    (physical : (executedRoots ts).Sublist submitted) :
    let landed := (committedTerminals pool ts).filterMap rootIx
    let terminalSubmissions := submitted.filter (fun ix => decide (submittedTerminal pool ix))
    ∃ position : Fin landed.length → Fin terminalSubmissions.length,
      StrictMono position ∧ ∀ i, terminalSubmissions.get (position i) = landed.get i := by
  let landed := (committedTerminals pool ts).filterMap rootIx
  have kept : landed.filter (fun ix => decide (submittedTerminal pool ix)) = landed := by
    apply List.filter_eq_self.mpr
    intro ix mem
    obtain ⟨root, rootMem, selected⟩ := List.mem_filterMap.mp mem
    obtain ⟨tx, _, termMem⟩ := List.mem_flatMap.mp rootMem
    cases committed : tx.1.committed with
    | false => simp [committed] at termMem
    | true =>
      have own : root ∈ tx.1.instructions.filter (fun e => decide (terminalRoot pool e)) := by
        simpa only [committed, ite_true] using termMem
      have terminal : terminalRoot pool root := of_decide_eq_true (List.mem_filter.mp own).2
      cases root with
      | atom => contradiction
      | seq => contradiction
      | call actual infos sg before after ok body =>
        have same : actual = ix := Option.some.inj selected
        subst ix
        exact decide_eq_true terminal
  have link := ((committed_terminal_instructions_sublist_executed pool ts).trans physical).filter
    (fun ix => decide (submittedTerminal pool ix))
  rw [kept] at link
  exact sublist_positions link

private theorem committed_terminal_selected {pool : solana_pubkey.Pubkey}
    {ts : List ObservedTransaction13} {root : Execution21}
    (member : root ∈ committedTerminals pool ts) : terminalRoot pool root := by
  obtain ⟨tx, _, inTx⟩ := List.mem_flatMap.mp member
  cases committed : tx.1.committed with
  | false => simp [committed] at inTx
  | true =>
    have found : root ∈ tx.1.instructions.filter (fun e => decide (terminalRoot pool e)) := by
      simpa only [committed, ite_true] using inTx
    exact of_decide_eq_true (List.mem_filter.mp found).2

private theorem map_rootIx_eq {pool : solana_pubkey.Pubkey} {roots : List Execution21}
    (selected : ∀ e ∈ roots, terminalRoot pool e) :
    roots.map rootIx = (roots.filterMap rootIx).map some := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    have terminal := selected root List.mem_cons_self
    have equal := ih (fun e member => selected e (List.mem_cons_of_mem _ member))
    cases root with
    | atom => contradiction
    | seq => contradiction
    | call ix infos sg b a ok body =>
      simp only [List.map_cons, rootIx, List.filterMap_cons, equal]

/-- Match actual committed root ordinals to the full submitted
instruction list, without discarding foreign or skipped submissions
from the index space. The root instruction equality is at each index. -/
theorem committed_native_roots_at_submitted_positions
    (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (submitted : List solana_instruction.Instruction)
    (physical : (executedRoots ts).Sublist submitted) :
    let roots := committedTerminals pool ts
    ∃ position : Fin roots.length → Fin submitted.length,
      StrictMono position ∧ ∀ i, rootIx (roots.get i) = some (submitted.get (position i)) := by
  let roots := committedTerminals pool ts
  have mapped := (((committed_terminal_instructions_sublist_executed pool ts).trans physical).map some)
  change ((roots.filterMap rootIx).map some).Sublist (submitted.map some) at mapped
  rw [← map_rootIx_eq (fun e member => committed_terminal_selected member)] at mapped
  obtain ⟨ord, increasing, agrees⟩ := sublist_positions mapped
  let indexed (i : Fin roots.length) : Fin (roots.map rootIx).length :=
    ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
  let position (i : Fin roots.length) : Fin submitted.length :=
    ⟨(ord (indexed i)).val, by simpa only [List.length_map] using (ord (indexed i)).isLt⟩
  refine ⟨position, ?_, ?_⟩
  · intro i j before
    exact increasing before
  · intro i
    have row := (agrees (indexed i)).symm
    change (roots.map rootIx)[(indexed i).val] = (submitted.map some)[(ord (indexed i)).val] at row
    rw [List.getElem_map, List.getElem_map] at row
    exact row

/-- Successful driver occurrence positions are distinct and ordered
whenever the receipt premise is known. The matching event retains the
same actual terminal inputs and successful result. -/
theorem receipt_order_at_visible_positions (pool : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (stream : List VisibleCall)
    (observed : receiptOrder pool ts stream) :
    let roots := committedTerminals pool ts
    ∃ position : Fin roots.length → Fin stream.length,
      StrictMono position ∧ ∀ i, delivered pool (roots.get i) (stream.get (position i)) := by
  let roots := committedTerminals pool ts
  obtain ⟨ord, increasing, agrees⟩ := sublist_positions observed
  let indexed (i : Fin roots.length) : Fin (roots.map (rootKey pool)).length :=
    ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
  let position (i : Fin roots.length) : Fin stream.length :=
    ⟨(ord (indexed i)).val, by simpa only [List.length_map] using (ord (indexed i)).isLt⟩
  refine ⟨position, ?_, ?_⟩
  · intro i j before
    exact increasing before
  · intro i
    have eq : rootKey pool (roots.get i) = returnKey (stream.get (position i)) := by
      have row := (agrees (indexed i)).symm
      change (roots.map (rootKey pool))[(indexed i).val] = (stream.map returnKey)[(ord (indexed i)).val] at row
      rw [List.getElem_map, List.getElem_map] at row
      exact row
    exact delivery_of_key (committed_terminal_selected (List.get_mem roots i)) eq

open AspisE2E.PortH.Night.Sha
open AspisE2E.F16BoundCorollary.PortS (answer_ok)

/-- The program and data projection shared by physical instructions
and driver calls. It forgets the prepared runtime account infos. -/
def visibleInstructionHeader (event : VisibleCall) : solana_pubkey.Pubkey × Slice U8 :=
  match event.1 with
  | .terminal terminal => (terminal.pool, terminal.data)
  | .direct ix _ => (ix.program_id, ix.data.slice)

/-- Even a matching successful header at the exact ordinal cannot
establish receipt order without the observed runtime infos. This is
a counterexample about the interfaces on observations. -/
theorem same_ordered_headers_can_miss_receipt
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (physicalInfos driverInfos : Slice solana_account_info.AccountInfo)
    (state : PhysicalAccountState) (slot : U64) (rent : solana_rent.Rent)
    (program : ix.program_id = pool) (terminal : submittedTerminal pool ix)
    (different : physicalInfos ≠ driverInfos) :
    ∃ (ts : List ObservedTransaction13) (stream : List VisibleCall),
      executedRoots ts = [ix] ∧
      stream.map visibleInstructionHeader = [(ix.program_id, ix.data.slice)] ∧
      ¬ receiptOrder pool ts stream := by
  let root : Execution21 := .call ix physicalInfos [] state state true (.atom state state)
  let tx : ObservedTransaction13 := (⟨[root], state, state, state, state, true⟩, [])
  let returned : VisibleCall :=
    ⟨.terminal (terminalInput pool driverInfos ix.data.slice slot rent), .ok ((.Ok (), (), ()), []), []⟩
  refine ⟨[tx], [returned], rfl, ?_, ?_⟩
  · simp only [returned, visibleInstructionHeader, terminalInput, program, List.map_cons, List.map_nil]
  · have isTerminal : terminalRoot pool root := terminal
    have selectedRoots : committedTerminals pool [tx] = [root] := by
      simp only [committedTerminals, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        tx, ite_true, List.filter_cons, isTerminal, decide_true, List.filter_nil]
    intro order
    unfold receiptOrder at order
    rw [selectedRoots] at order
    have equal := List.mem_singleton.mp (List.singleton_sublist.mp order)
    simp only [root, rootKey, returned, returnKey, terminalInput, answer_ok,
      Option.some.injEq, Prod.mk.injEq] at equal
    exact different equal.2.2.1

#print axioms committed_terminal_submitted_positions
#print axioms committed_native_roots_at_submitted_positions
#print axioms receipt_order_at_visible_positions
#print axioms same_ordered_headers_can_miss_receipt
end AspisE2E.PortH.RuntimeNP
