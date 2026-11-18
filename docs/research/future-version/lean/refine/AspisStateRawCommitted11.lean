import AspisStateRawInduction11

/-! F8 on the exact round-1 domain; failed attempts may also be inserted in
the physical sequence. All roots remain the original Execution21 values. -/
noncomputable section
namespace AspisRefine.State.RawSequence11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1

/-- Exact round-1 domain specialization. Primitive row instances and F2's
Pool/System distinction are the retained physical application obligations.
No assumption of marker preservation or no-reselection is introduced. -/
theorem f8_from_domain11 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1)
    (before after : PhysicalAccountState)
    (domain : Domain1 writes exec pool system token mint pda vault initial ts observations before after)
    (distinct : pool ≠ system)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r) :
    MarkerSafety1 pool ts ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Withdrawal1 pool r key nf →
      Recorded1 pool after key nf) := by
  obtain ⟨_,_,_,source,_,thread,_,complete⟩ := domain
  exact f8_marker_safety11 writes exec pool system token mint pda vault initial distinct ts
    source complete rows before after thread

/-- Ordered effective roots select the original instructions only when the
transaction commits. Attempted roots of a rolled-back transaction contribute
no committed withdrawal; the physical sequence still includes that attempt. -/
def committedRoots11 (ts : List ObservedTransaction13) : List Execution21 :=
  ts.flatMap (fun t => if t.1.committed then t.1.instructions else [])

/-- Sequence induction including arbitrary failed transactions between
committed ones. Atomicity is consumed ONLY in the failed branch. Successful
branches reuse the existing committed_sequence13 domain and F1/F5/F6/F7.
This proves preservation and positional no-reselection across failures rather
than merely stating a standalone rollback lemma. -/
theorem attempts_induction11 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, t.1.committed = true →
      CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      RootRows11 pool system r)
    (atomic : ∀ t ∈ ts, t.1.committed = false → AspisContracts.RuntimeAtomic6 t.1)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    Interval11 pool (committedRoots11 ts) before after := by
  induction ts generalizing before after with
  | nil =>
    change before = after at thread
    subst after
    exact empty_interval11 pool _ _ (fun _ _ h => h)
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := thread
    have rest := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
      (fun x hx => complete x (List.mem_cons_of_mem _ hx))
      (fun x hx => rows x (List.mem_cons_of_mem _ hx))
      (fun x hx => atomic x (List.mem_cons_of_mem _ hx)) t.1.after after tail
    cases committed : t.1.committed with
    | false =>
      have one := failed_interval11 pool t.1 (atomic t List.mem_cons_self committed) committed
      rw [first] at one
      have result := compose_interval11 pool [] (committedRoots11 ts) before t.1.after after one rest
      simpa only [committedRoots11,List.flatMap_cons,committed,Bool.false_eq_true,ite_false,
        List.nil_append] using result
    | true =>
      have one := committed_induction11 writes exec pool system token mint pda vault initial distinct [t]
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact source t List.mem_cons_self committed)
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact complete t List.mem_cons_self committed)
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact rows t List.mem_cons_self committed)
        before t.1.after ⟨first,rfl⟩
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at one
      have result := compose_interval11 pool t.1.instructions (committedRoots11 ts)
        before t.1.after after one rest
      simpa only [committedRoots11,List.flatMap_cons,committed,ite_true] using result

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @f8_from_domain11
#check @attempts_induction11
#print axioms f8_from_domain11
#print axioms attempts_induction11
end AspisRefine.State.RawSequence11
end
