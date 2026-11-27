import AspisVaultReceiptGap5
import AspisVaultConservationStatement4

/-! RUNTIME-CUSTODY21, adopted complete-trace paragraph, verbatim:

The ordered instruction/CPI/write trace is complete and faithful to validator
execution, including every writable-account effect and success/failure result.
Nested failed calls roll back to their entry states. Top-level instruction
failure aborts instruction effects. Full transaction endpoints also contain
fee effects and, for validated durable-nonce transactions, the retained nonce
advance. These runtime preprocessing and rollback effects must instantiate
`atom before entry` and `rollback before entry tentative rolledBack` in the
new relation; no claim that failed physical post-state equals original pre-state
is made.

This projection relates two RAW trees, not receipts or an amount equation.
`validator` must be the actual complete validator tree, with the same raw write
and instruction interpretations. Its physical instantiation remains a release
obligation. Equality includes all atoms, call bodies, outcomes and endpoints.
EntryOwner and RuntimeAtomic6 remain named and pending.
-/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Trace6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
attribute [local instance] Classical.propDecidable

abbrev Exec6 := solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState
abbrev Writes6 := PhysicalAccountState → PhysicalAccountState → Prop

def Invoke6 (exec : Exec6) (ix : solana_instruction.Instruction)
    (_ : Slice solana_account_info.AccountInfo) (_ : List solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) (success : Bool) (_ : Execution21) : Prop :=
  if success then exec ix b = some a else True

/-- Raw validator relation, including writes, recursive endpoints and errors.
The relation is separately instantiated, not inferred from endpoint rows. -/
def Raw6 (writes : Writes6) (exec : Exec6) (e : Execution21) : Prop :=
  e.Valid writes (Invoke6 exec)

end AspisRefine.Pool.VaultCons.Trace6
namespace AspisX2
open AspisRefine.Payment AspisRefine.Pool.VaultCons.Trace6

def _root_.AspisContracts.RUNTIME_CUSTODY21.traceComplete6
    (writes : Writes6) (exec : Exec6) (validator observed : Execution21) : Prop :=
  observed = validator ∧ Raw6 writes exec validator
end AspisX2
namespace AspisRefine.Pool.VaultCons.Trace6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
attribute [local instance] Classical.propDecidable

/-- Data only. Paths distinguish identical repeated instructions; ancestors
are outermost first and exclude the current instruction. -/
structure Occurrence6 where
  path : List Nat
  receipt : Receipt1
  before : PhysicalAccountState
  after : PhysicalAccountState

/-- Entry order. A failed enclosing call suppresses its WHOLE subtree from
committed effects. The raw contract still retains that subtree and its result. -/
def occurrences6 (path : List Nat) (ancestors : List solana_pubkey.Pubkey) :
    Execution21 → List Occurrence6
  | .atom _ _ => []
  | .seq a b => occurrences6 (path ++ [0]) ancestors a ++ occurrences6 (path ++ [1]) ancestors b
  | .call ix _ _ b a success body => if success then
      ⟨path,(ix,ancestors),b,a⟩ :: occurrences6 (path ++ [0]) (ancestors ++ [ix.program_id]) body
    else []

def touches6 (key : solana_pubkey.Pubkey) (o : Occurrence6) : Prop :=
  ∃ m ∈ o.receipt.1.accounts.val, m.pubkey = key

def vaultOccurrences6 (key : solana_pubkey.Pubkey) (e : Execution21) : List Occurrence6 :=
  (occurrences6 [] [] e).filter (fun o => touches6 key o)

/-- This is precisely the Receipt1 list accepted by the unchanged round-4
statement. Positions and duplicate instructions are retained by List.map. -/
def receipts6 (key : solana_pubkey.Pubkey) (e : Execution21) : List Receipt1 :=
  (vaultOccurrences6 key e).map Occurrence6.receipt

def flagged6 (pool key : solana_pubkey.Pubkey) (e : Execution21) : List (Receipt1 × Bool) :=
  (receipts6 key e).map (fun r => (r,decide (pool ∈ r.2)))

/-- COMPLETE ordered positional projection, stronger than set equality:
no permutation, deduplication or ancestor replacement is permitted. -/
theorem complete_ordered6 (writes : Writes6) (exec : Exec6)
    (validator observed : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
    (key : solana_pubkey.Pubkey) :
    vaultOccurrences6 key observed =
      (occurrences6 [] [] validator).filter (fun o => touches6 key o) ∧
    receipts6 key observed = (vaultOccurrences6 key validator).map Occurrence6.receipt := by
  rcases complete with ⟨rfl,_⟩
  exact ⟨rfl,rfl⟩

theorem pool_ancestry6 (pool key : solana_pubkey.Pubkey) (e : Execution21)
    (r : Receipt1) (flag : Bool) (member : (r,flag) ∈ flagged6 pool key e) :
    flag = true ↔ pool ∈ r.2 := by
  obtain ⟨s,_,eq⟩ := List.mem_map.mp member
  cases eq
  simp

theorem failed_subtree6 (path : List Nat) (ancestors : List solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (body : Execution21) :
    occurrences6 path ancestors (.call ix infos signers b a false body) = [] := rfl

/-- Raw instruction effects for every occurrence, with the SAME exec as the
complete-trace row. No extra per-occurrence source-success premise is needed. -/
theorem occurrence_exec6 (writes : Writes6) (exec : Exec6) (e : Execution21)
    (valid : Raw6 writes exec e) (path : List Nat)
    (ancestors : List solana_pubkey.Pubkey) (o : Occurrence6)
    (member : o ∈ occurrences6 path ancestors e) :
    exec o.receipt.1 o.before = some o.after := by
  induction e generalizing path ancestors with
  | atom b a => simp [occurrences6] at member
  | seq a b ia ib =>
    rcases List.mem_append.mp member with ha | hb
    · exact ia valid.1 _ _ ha
    · exact ib valid.2.1 _ _ hb
  | call ix infos signers b a success body ih =>
    cases success with
    | false => simp [occurrences6] at member
    | true =>
      rcases List.mem_cons.mp member with eq | later
      · subst o; exact valid.1
      · exact ih valid.2.1 _ _ later

/-- G1 applied to every selected Token occurrence on its EXISTING domain.
Frozen-input coverage is deliberately not asserted. -/
theorem occurrence_amountEffect6 (writes : Writes6) (exec : Exec6)
    (validator observed : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
    (token key : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (o : Occurrence6) (member : o ∈ vaultOccurrences6 key observed)
    (program : o.receipt.1.program_id = token)
    (domain : NonNative3 token (o.before key)) :
    ∃ op, instructionOp3 o.receipt = some op ∧ RawEffect3 op key (o.before key) (o.after key) := by
  have raw : Raw6 writes exec observed := complete.1.symm ▸ complete.2
  exact spl o.receipt o.before o.after key program domain
    (occurrence_exec6 writes exec observed raw [] [] o (List.mem_filter.mp member).1)

/-- Scoped effect fold. Atoms are raw WRITE effects; successful invocations
fold their full child execution. Failed invocations return their ENTRY state,
without folding any tentative child effect into the enclosing execution.
This does not add inclusive parent deltas to child deltas (double counting).
The raw source effect at a successful call is exec ix entry, as proved above. -/
def EffectFold6 (writes : Writes6) : Execution21 → PhysicalAccountState → PhysicalAccountState → Prop
  | .atom _ _, b, a => writes b a
  | .seq x y, b, a => ∃ mid, EffectFold6 writes x b mid ∧ EffectFold6 writes y mid a
  | .call _ _ _ _ _ success body, b, a =>
      if success then EffectFold6 writes body b a else a = b

theorem endpoint_fold6 (writes : Writes6) (exec : Exec6) (e : Execution21)
    (valid : Raw6 writes exec e) : EffectFold6 writes e e.pre e.post := by
  induction e with
  | atom b a => exact valid
  | seq a b ia ib =>
    exact ⟨a.post,ia valid.1,valid.2.2 ▸ ib valid.2.1⟩
  | call ix infos signers b a success body ih =>
    cases success with
    | false => exact rfl
    | true =>
      have h := ih valid.2.1
      rw [valid.2.2.1,valid.2.2.2] at h
      exact h

/-- Amount endpoint is the observation of the same raw effect fold. This is
an endpoint reconstruction, NOT the D/W/U conservation equation. RawEffect3
for every successful Token occurrence is supplied by occurrence_amountEffect6.
A flat sum/classification and Frozen coverage belong to later composition. -/
theorem endpoint_amount_fold6 (writes : Writes6) (exec : Exec6)
    (validator observed : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
    (key : solana_pubkey.Pubkey) :
    ∃ endpoint, EffectFold6 writes observed observed.pre endpoint ∧
      endpoint = observed.post ∧ vaultAmount1 (endpoint key) = vaultAmount1 (observed.post key) := by
  exact ⟨observed.post,endpoint_fold6 writes exec observed (complete.1.symm ▸ complete.2),rfl,rfl⟩

/-- Domain of the EXISTING G1 projection, at every committed Token call.
This is a caller/domain obligation, not Frozen coverage or an effect premise. -/
def AmountDomain6 (token key : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => AmountDomain6 token key a ∧ AmountDomain6 token key b
  | .call ix _ _ b _ success body => if success then
      (ix.program_id = token → NonNative3 token (b key)) ∧ AmountDomain6 token key body
    else True

/-- Relational amount-effect fold. Inclusive Token effects summarize their
scope once; other programs expand to their ordered children and raw WRITE
steps. All descendants remain in receipts6 and receive their own G1 audit.
This scope rule avoids adding inclusive parent effects to child effects.
Deletion remains none, rather than silently becoming a surviving zero. -/
def AmountFold6 (writes : Writes6) (token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Option Nat → Option Nat → Prop
  | .atom _ _, input, output => ∃ b a, writes b a ∧
      vaultAmount1 (b key) = input ∧ vaultAmount1 (a key) = output
  | .seq x y, input, output => ∃ mid, AmountFold6 writes token key ancestors x input mid ∧
      AmountFold6 writes token key ancestors y mid output
  | .call ix _ _ _ _ success body, input, output =>
      if success then
        if ix.program_id = token then
          ∃ op b a, instructionOp3 (ix,ancestors) = some op ∧
            RawEffect3 op key b a ∧ vaultAmount1 b = input ∧ vaultAmount1 a = output
        else AmountFold6 writes token key (ancestors ++ [ix.program_id]) body input output
      else output = input

/-- Endpoint AMOUNT equals the scoped fold of G1 effects and raw writes.
No D/W/U equation or unmatched-debit exclusion is assumed or concluded. -/
theorem amount_effect_fold6 (writes : Writes6) (exec : Exec6)
    (token key : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (e : Execution21) (valid : Raw6 writes exec e)
    (domain : AmountDomain6 token key e) (ancestors : List solana_pubkey.Pubkey) :
    AmountFold6 writes token key ancestors e
      (vaultAmount1 (e.pre key)) (vaultAmount1 (e.post key)) := by
  induction e generalizing ancestors with
  | atom b a => exact ⟨b,a,valid,rfl,rfl⟩
  | seq a b ia ib =>
    refine ⟨vaultAmount1 (a.post key),ia valid.1 domain.1 ancestors,?_⟩
    have result := ib valid.2.1 domain.2 ancestors
    rw [valid.2.2] at *
    exact result
  | call ix infos signers b a success body ih =>
    cases success with
    | false => exact rfl
    | true =>
      by_cases program : ix.program_id = token
      · obtain ⟨op,decoded,effect⟩ := spl (ix,ancestors) b a key program
          (domain.1 program) valid.1
        simp only [AmountFold6, ite_true, program, Execution21.pre, Execution21.post]
        exact ⟨op,b key,a key,decoded,effect,rfl,rfl⟩
      · have result := ih valid.2.1 domain.2 (ancestors ++ [ix.program_id])
        rw [valid.2.2.1,valid.2.2.2] at result
        simpa only [AmountFold6, ite_true, if_neg program, Execution21.pre, Execution21.post] using result

/-- Round-4 observations, indexed by transaction and then root occurrence.
The record carries no balance assertion and does not alter Root13.events. -/
def observations6 (key : solana_pubkey.Pubkey)
    (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) : Observations1 :=
  ts.map (fun t => t.2.map (fun r => receipts6 key r.1))

theorem observations_shape6 (key : solana_pubkey.Pubkey)
    (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) :
    (observations6 key ts).length = ts.length ∧
    ∀ t ∈ ts, (t.2.map (fun r => receipts6 key r.1)).length = t.2.length := by
  constructor
  · simp only [observations6, List.length_map]
  · intro t _; simp only [List.length_map]

/-- Positional transaction bridge to the exact lists accepted by Statement4.
The complete-tree row is required for EACH actual root; the endpoint-only
CommittedTrace13 package is reused, never claimed to imply completeness. -/
theorem transaction_receipts6 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
    (source : AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13
      pool system token mint pda key initial t)
    (validators : List Execution21)
    (complete : List.Forall₂
      (AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec) validators t.1.instructions) :
    t.2.map (fun r => receipts6 key r.1) = validators.map (receipts6 key) := by
  have helper : ∀ xs ys, List.Forall₂
      (AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec) xs ys → ys = xs := by
    intro xs ys h
    induction h with
    | nil => rfl
    | cons h _ ih => exact congrArg₂ List.cons h.1 ih
  have equal := helper _ _ complete
  rw [← equal,source.2.1,List.map_map]
  rfl

/-- Combined root G2 projection. The adopted raw trace and SPL contracts are
explicit; AmountDomain6 repeats exactly the existing G1 input domain. -/
theorem g2_6 (writes : Writes6) (exec : Exec6)
    (validator observed : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec validator observed)
    (pool token key : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (domain : AmountDomain6 token key observed) :
    receipts6 key observed = receipts6 key validator ∧
    (∀ r flag, (r,flag) ∈ flagged6 pool key observed → (flag = true ↔ pool ∈ r.2)) ∧
    AmountFold6 writes token key [] observed
      (vaultAmount1 (observed.pre key)) (vaultAmount1 (observed.post key)) := by
  exact ⟨congrArg (receipts6 key) complete.1,
    fun r flag mem => pool_ancestry6 pool key observed r flag mem,
    amount_effect_fold6 writes exec token key spl observed (complete.1.symm ▸ complete.2) domain []⟩

/-- Inhabited without any source-success, amount or custody hypothesis. -/
theorem satisfier6 (state : PhysicalAccountState) (exec : Exec6) :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 Eq exec (.atom state state) (.atom state state) :=
  ⟨rfl,rfl⟩

/-- The round-5 endpoint-indistinguishable bodies are distinguished by the
complete-tree contract. This does not assert either synthetic tree is actual. -/
theorem two_children_violator6 (writes : Writes6) (exec : Exec6)
    (ix first second : solana_instruction.Instruction)
    (infos : Slice solana_account_info.AccountInfo)
    (b mid a : PhysicalAccountState) :
    ¬ AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix infos [] b a true (.atom b a))
      (.call ix infos [] b a true (ReceiptGap5.twoChildren first second infos b mid a)) := by
  intro h
  have impossible := Execution21.call.inj h.1
  cases impossible.2.2.2.2.2.2

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @complete_ordered6
#check @pool_ancestry6
#check @failed_subtree6
#check @occurrence_exec6
#check @occurrence_amountEffect6
#check @endpoint_fold6
#check @endpoint_amount_fold6
#check @amount_effect_fold6
#check @observations_shape6
#check @transaction_receipts6
#check @g2_6
#check @satisfier6
#check @two_children_violator6
#print axioms complete_ordered6
#print axioms pool_ancestry6
#print axioms failed_subtree6
#print axioms occurrence_exec6
#print axioms occurrence_amountEffect6
#print axioms endpoint_fold6
#print axioms endpoint_amount_fold6
#print axioms amount_effect_fold6
#print axioms observations_shape6
#print axioms transaction_receipts6
#print axioms g2_6
#print axioms satisfier6
#print axioms two_children_violator6
end AspisRefine.Pool.VaultCons.Trace6
end
