import SPL_LEGACY_EXEC21_ownerChange8

/-! Round 10: committed-effect prefix before the first vault CloseAccount.
Failed invocation subtrees contribute neither writes nor receipts. Pending
RuntimeOwnerChange8 is used at individual raw mutations; pending EntryOwner
and RuntimeAtomic6 are not discharged. No close exclusion, Frozen extension,
transaction composition or conservation theorem is asserted here. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Owner8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment Trace6 Write7
attribute [local instance] Classical.propDecidable

def Closes8 (ix : solana_instruction.Instruction) (key : solana_pubkey.Pubkey) : Prop :=
  instructionOp3 (ix,[]) = some (.close key)

/-- The adopted owner-only DATA rule and the PENDING owner-change rule at
individual mutations, with the immediate executing program and privileges. -/
def Runtime8 (writable : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool)
    (program : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom b a => OwnerOnlyData7 program b a ∧
      ∀ key, (a key).copied_owner ≠ (b key).copied_owner →
        AspisContracts.RuntimeOwnerChange8 program (b key).copied_owner
          (writable program key) (b key).copied_data.deref.val
  | .seq x y => Runtime8 writable program x ∧ Runtime8 writable program y
  | .call ix _ _ _ _ _ body => Runtime8 writable ix.program_id body

/-- True iff a successful committed-effect CloseAccount of this vault is
encountered. Foreign enclosing receipts do not change the stopping point. -/
def stops8 (token key : solana_pubkey.Pubkey) : Execution21 → Bool
  | .atom .. => false
  | .seq x y => stops8 token key x || stops8 token key y
  | .call ix _ _ _ _ success body => if success then
      if ix.program_id = token then decide (Closes8 ix key) else stops8 token key body
    else false

def prefixEnd8 (token key : solana_pubkey.Pubkey) : Execution21 → PhysicalAccountState
  | .atom _ a => a
  | .seq x y => if stops8 token key x then prefixEnd8 token key x else prefixEnd8 token key y
  | .call ix _ _ b a success body => if success then
      if ix.program_id = token then if Closes8 ix key then b else a
      else prefixEnd8 token key body
    else b

/-- Complete unfiltered entry-order receipts of the prefix. All ancestors,
positions and duplicates are retained. Non-Token receipts have identity effect.
Token has no child invocations by the explicit processor projection. The
first selected close and its whole body are excluded, not reclassified. -/
def prefixReceipts8 (token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → List Receipt1
  | .atom .. => []
  | .seq x y => prefixReceipts8 token key ancestors x ++
      if stops8 token key x then [] else prefixReceipts8 token key ancestors y
  | .call ix _ _ _ _ success body => if success then
      if ix.program_id = token then if Closes8 ix key then [] else [(ix,ancestors)]
      else (ix,ancestors) :: prefixReceipts8 token key (ancestors ++ [ix.program_id]) body
    else []

def AllOwners8 (token key : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom b _ => (b key).copied_owner = token
  | .seq x y => AllOwners8 token key x ∧ AllOwners8 token key y
  | .call .. => False

/-- Ownership at EVERY retained atom predecessor, including every internal
Token mutation before the first selected close. Stronger than data-writes only. -/
def PrefixOwners8 (token key : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom b _ => (b key).copied_owner = token
  | .seq x y => PrefixOwners8 token key x ∧
      (stops8 token key x = false → PrefixOwners8 token key y)
  | .call ix _ _ _ _ success body => if success then
      if ix.program_id = token then if Closes8 ix key then True else AllOwners8 token key body
      else PrefixOwners8 token key body
    else True

theorem direct_owner8 (writes : Writes6) (exec : Exec6)
    (token key : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (e : Execution21) (raw : Raw6 writes exec e) (source : TokenWrites8 ix e)
    (notClose : ¬ Closes8 ix key) (entry : (e.pre key).copied_owner = token) :
    (e.post key).copied_owner = token ∧ AllOwners8 token key e := by
  induction e with
  | atom b a =>
    have same : (a key).copied_owner = (b key).copied_owner := by
      by_contra changed
      exact notClose (source key changed)
    exact ⟨same.trans entry,entry⟩
  | seq x y hx hy =>
    have first := hx raw.1 source.1 entry
    have second := hy raw.2.1 source.2 (by rw [← raw.2.2]; exact first.1)
    exact ⟨second.1,first.2,second.2⟩
  | call => exact False.elim source

theorem end_unstopped8 (writes : Writes6) (exec : Exec6)
    (token key : solana_pubkey.Pubkey) (e : Execution21)
    (raw : Raw6 writes exec e) (notStopped : stops8 token key e = false) :
    prefixEnd8 token key e = e.post := by
  induction e with
  | atom => rfl
  | seq x y hx hy =>
    have h := Bool.or_eq_false_iff.mp notStopped
    simpa [prefixEnd8,h.1,Execution21.post] using hy raw.2.1 h.2
  | call ix infos signers b a success body ih =>
    cases success with
    | false => rfl
    | true =>
      by_cases program : ix.program_id = token
      · have nc : ¬ Closes8 ix key := by simpa [stops8,program] using notStopped
        simp [prefixEnd8,program,nc,Execution21.post]
      · have child : stops8 token key body = false := by simpa [stops8,program] using notStopped
        simpa [prefixEnd8,program,Execution21.post,raw.2.2.2] using ih raw.2.1 child

theorem receipt_append8 (token key : solana_pubkey.Pubkey) (xs ys : List Receipt1)
    (a b c : Option Nat) (first : ReceiptFold7 token key xs a b)
    (second : ReceiptFold7 token key ys b c) : ReceiptFold7 token key (xs ++ ys) a c := by
  induction xs generalizing a with
  | nil => change b = a at first; subst b; exact second
  | cons r rs ih =>
    obtain ⟨mid,step,tail⟩ := first
    exact ⟨mid,step,ih mid tail⟩

/-- ONE reduction: per-write prefix ownership AND a receipt-only amount fold.
RuntimeOwnerChange8 is pending inside runtime. Source is the adopted SPL raw
mutation/no-CPI projection; G1 retains its Initialized/non-native domain.
No prefix-owner or endpoint amount equation is a hypothesis. -/
theorem close_prefix10 (writes : Writes6) (exec : Exec6)
    (writable : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool)
    (token key program : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (e : Execution21) (raw : Raw6 writes exec e)
    (runtime : Runtime8 writable program e)
    (source : AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token e)
    (domain : AmountDomain6 token key e)
    (foreign : program ≠ token) (entry : (e.pre key).copied_owner = token)
    (ancestors : List solana_pubkey.Pubkey) :
    (prefixEnd8 token key e key).copied_owner = token ∧
    PrefixOwners8 token key e ∧
    ReceiptFold7 token key (prefixReceipts8 token key ancestors e)
      (vaultAmount1 (e.pre key)) (vaultAmount1 (prefixEnd8 token key e key)) := by
  induction e generalizing program ancestors with
  | atom b a =>
    have owner : (a key).copied_owner = token := by
      by_cases same : (a key).copied_owner = (b key).copied_owner
      · exact same.trans entry
      · exact False.elim (foreign ((runtime.2 key same).1.trans entry))
    exact ⟨owner,entry,foreign_write_amount7 program token key b a runtime.1 entry foreign⟩
  | seq x y hx hy =>
    have first := hx program raw.1 runtime.1 source.1 domain.1 foreign entry ancestors
    by_cases stop : stops8 token key x = true
    · simp only [prefixEnd8,stop,ite_true,prefixReceipts8,List.append_nil]
      exact ⟨first.1,⟨first.2.1,by simp [stop]⟩,first.2.2⟩
    · have ns : stops8 token key x = false := Bool.eq_false_iff.mpr stop
      have endpoint := end_unstopped8 writes exec token key x raw.1 ns
      have nextOwner : (y.pre key).copied_owner = token := by
        rw [← raw.2.2,← endpoint]; exact first.1
      have second := hy program raw.2.1 runtime.2 source.2 domain.2 foreign nextOwner ancestors
      refine ⟨?_,⟨first.2.1,fun _ => second.2.1⟩,?_⟩
      · simpa [prefixEnd8,ns] using second.1
      · have fold := receipt_append8 token key _ _ _ _ _ first.2.2
          (by rw [endpoint,raw.2.2]; exact second.2.2)
        simpa [prefixReceipts8,prefixEnd8,ns,Execution21.pre] using fold
  | call ix infos signers b a success body ih =>
    cases success with
    | false => exact ⟨entry,True.intro,rfl⟩
    | true =>
      by_cases programEq : ix.program_id = token
      · by_cases close : Closes8 ix key
        · simp [prefixEnd8,prefixReceipts8,PrefixOwners8,programEq,close,ReceiptFold7,Execution21.pre]
          exact entry
        · have direct := direct_owner8 writes exec token key ix body raw.2.1 (source.1 programEq)
            close (by rw [raw.2.2.1]; exact entry)
          have owner : (a key).copied_owner = token := by rw [← raw.2.2.2]; exact direct.1
          obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key programEq
            (domain.1 programEq) raw.1
          simp only [prefixEnd8,prefixReceipts8,PrefixOwners8,ite_true,programEq,
            if_neg close,Execution21.pre]
          refine ⟨owner,direct.2,?_⟩
          exact ⟨vaultAmount1 (a key),by
            simp only [ReceiptStep7,programEq,ite_true]
            exact ⟨op,b key,a key,decoded,effect,rfl,rfl⟩,rfl⟩
      · have child := ih ix.program_id raw.2.1 runtime source.2 domain.2 programEq
          (by rw [raw.2.2.1]; exact entry) (ancestors ++ [ix.program_id])
        simp only [prefixEnd8,prefixReceipts8,PrefixOwners8,ite_true,if_neg programEq,
          Execution21.pre]
        refine ⟨child.1,child.2.1,vaultAmount1 (b key),?_,?_⟩
        · simp [ReceiptStep7,programEq]
        · rw [raw.2.2.1] at child
          exact child.2.2

/-- Unfiltered receipts of the unchanged complete occurrence traversal. -/
def allReceipts10 (ancestors : List solana_pubkey.Pubkey) : Execution21 → List Receipt1
  | .atom .. => []
  | .seq x y => allReceipts10 ancestors x ++ allReceipts10 ancestors y
  | .call ix _ _ _ _ success body => if success then
      (ix,ancestors) :: allReceipts10 (ancestors ++ [ix.program_id]) body else []

theorem all_occurrences10 (path : List Nat) (ancestors : List solana_pubkey.Pubkey)
    (e : Execution21) :
    allReceipts10 ancestors e = (occurrences6 path ancestors e).map Occurrence6.receipt := by
  induction e generalizing path ancestors with
  | atom => rfl
  | seq x y hx hy =>
    simp only [allReceipts10,occurrences6,List.map_append]
    rw [← hx (path ++ [0]) ancestors,← hy (path ++ [1]) ancestors]
  | call ix infos signers b a success body ih =>
    cases success with
    | false => rfl
    | true =>
      simp only [allReceipts10,occurrences6,ite_true,List.map_cons]
      rw [← ih (path ++ [0]) (ancestors ++ [ix.program_id])]
      rfl

theorem direct_receipts10 (ix : solana_instruction.Instruction) (e : Execution21)
    (source : TokenWrites8 ix e) (ancestors : List solana_pubkey.Pubkey) :
    allReceipts10 ancestors e = [] := by
  induction e with
  | atom => rfl
  | seq x y hx hy => simp [allReceipts10,hx source.1,hy source.2]
  | call => exact False.elim source

/-- No invented receipts: exact ordered prefix of the FULL unchanged
occurrence traversal, including non-vault receipts (their effects are zero).
When no selected close occurs the list is the entire traversal. -/
theorem receipt_prefix10 (token key : solana_pubkey.Pubkey) (e : Execution21)
    (source : AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token e)
    (ancestors : List solana_pubkey.Pubkey) :
    (∃ tail, allReceipts10 ancestors e = prefixReceipts8 token key ancestors e ++ tail) ∧
    (stops8 token key e = false → allReceipts10 ancestors e = prefixReceipts8 token key ancestors e) := by
  induction e generalizing ancestors with
  | atom => exact ⟨⟨[],rfl⟩,fun _ => rfl⟩
  | seq x y hx hy =>
    have first := hx source.1 ancestors
    have second := hy source.2 ancestors
    by_cases stop : stops8 token key x = true
    · obtain ⟨tail,eq⟩ := first.1
      refine ⟨⟨tail ++ allReceipts10 ancestors y,?_⟩,?_⟩
      · simp [allReceipts10,prefixReceipts8,stop,eq,List.append_assoc]
      · simp [stops8,stop]
    · have ns : stops8 token key x = false := Bool.eq_false_iff.mpr stop
      obtain ⟨tail,eq⟩ := second.1
      refine ⟨⟨tail,?_⟩,?_⟩
      · simp [allReceipts10,prefixReceipts8,ns,first.2 ns,eq,List.append_assoc]
      · intro noStop
        have ny := (Bool.or_eq_false_iff.mp noStop).2
        simp [allReceipts10,prefixReceipts8,ns,first.2 ns,second.2 ny]
  | call ix infos signers b a success body ih =>
    cases success with
    | false => exact ⟨⟨[],rfl⟩,fun _ => rfl⟩
    | true =>
      by_cases program : ix.program_id = token
      · have noChildren := direct_receipts10 ix body (source.1 program) (ancestors ++ [ix.program_id])
        simp only [program] at noChildren
        by_cases close : Closes8 ix key
        · refine ⟨⟨[(ix,ancestors)],?_⟩,?_⟩
          · simp [allReceipts10,prefixReceipts8,program,close,noChildren]
          · simp [stops8,program,close]
        · simp [allReceipts10,prefixReceipts8,program,close,noChildren]
      · have child := ih source.2 (ancestors ++ [ix.program_id])
        obtain ⟨tail,eq⟩ := child.1
        refine ⟨⟨tail,?_⟩,?_⟩
        · simp [allReceipts10,prefixReceipts8,program,eq]
        · intro noStop
          have childStop : stops8 token key body = false := by simpa [stops8,program] using noStop
          simp [allReceipts10,prefixReceipts8,program,child.2 childStop]

/-- Physical observation bridge. The accepted Transactions13/CommittedTrace13/
Root13 packages supply root-entry ownership via committed_sequence13; it is
not an extra prefix-custody premise. Pending EntryOwner is retained in Root13.
No transaction amount composition or unmatched-close exclusion is concluded. -/
theorem committed_root_prefix10 (writes : Writes6) (exec : Exec6)
    (writable : solana_pubkey.Pubkey → solana_pubkey.Pubkey → Bool)
    (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (initialization : AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial)
    (canonical : AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda)
    (distinct : token ≠ system)
    (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
    (source : ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t)
    (before after : PhysicalAccountState)
    (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after)
    (postInitialization : before key = initial)
    (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) (tx : t ∈ ts)
    (r : AspisRefine.Pool.VaultConfig.Sequence13.ObservedRoot13) (root : r ∈ t.2)
    (validator : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator r.1)
    (runtime : Runtime8 writable system r.1)
    (tokenSource : AspisContracts.SPL_LEGACY_EXEC21.ownerChange8 token r.1)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (domain : AmountDomain6 token key r.1) :
    (prefixEnd8 token key r.1 key).copied_owner = token ∧
    PrefixOwners8 token key r.1 ∧
    ReceiptFold7 token key (prefixReceipts8 token key [] r.1)
      (vaultAmount1 (r.1.pre key)) (vaultAmount1 (prefixEnd8 token key r.1 key)) := by
  have sequence := AspisRefine.Pool.VaultConfig.Sequence13.committed_sequence13
    pool system token mint pda key initial initialization canonical distinct ts source
    before after thread postInitialization
  have boundary := ((sequence.2.2.2 t tx).2.2.2.2 r root).1
  have entry : (r.1.pre key).copied_owner = token :=
    (congrArg Prod.fst boundary).trans initialization.1
  exact close_prefix10 writes exec writable token key system spl r.1
    (complete.1.symm ▸ complete.2) runtime tokenSource domain
    (Ne.symm distinct) entry []

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @close_prefix10
#check @receipt_prefix10
#check @committed_root_prefix10
#print axioms direct_owner8
#print axioms end_unstopped8
#print axioms receipt_append8
#print axioms close_prefix10
#print axioms all_occurrences10
#print axioms direct_receipts10
#print axioms receipt_prefix10
#print axioms committed_root_prefix10
end AspisRefine.Pool.VaultCons.Owner8
end
