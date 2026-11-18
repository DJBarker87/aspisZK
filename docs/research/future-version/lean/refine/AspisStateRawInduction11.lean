import AspisStateRawSequence11

/-! F8 ordered roots and committed transactions. Interval11 is a derived
induction result, never an operational hypothesis of the principal theorem.
Its two composition premises are proved from primitive rows below. -/
noncomputable section
namespace AspisRefine.State.RawSequence11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1

/-- Positional relation in round 1, with arbitrary original/later nullifiers. -/
def NoReselect11 (pool : solana_pubkey.Pubkey) (earlier later : Execution21) : Prop :=
  ∀ key first second, Withdrawal1 pool earlier key first → Withdrawal1 pool later key second → False

/-- Outputs: incoming and newly recorded markers persist with their original
nullifiers; incoming records cannot be selected; each write is nonvacuous;
ordered positions never reselect a key. -/
def Interval11 (pool : solana_pubkey.Pubkey) (roots : List Execution21)
    (before after : PhysicalAccountState) : Prop :=
  (∀ key nf, Recorded1 pool before key nf → Recorded1 pool after key nf) ∧
  (∀ r ∈ roots, ∀ key nf, Withdrawal1 pool r key nf → Recorded1 pool after key nf) ∧
  (∀ key nf, Recorded1 pool before key nf →
    ∀ r ∈ roots, ∀ later, Withdrawal1 pool r key later → False) ∧
  (∀ r ∈ roots, ∀ key nf, Withdrawal1 pool r key nf → Recorded1 pool r.post key nf) ∧
  roots.Pairwise (NoReselect11 pool)

/-- Empty intervals include preprocessing-only intervals. Only this helper
consumes a derived field-preservation implication; the operational theorem
discharges it with F1, reflexivity or adopted rollback. -/
theorem empty_interval11 (pool : solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (preserve : ∀ key nf, Recorded1 pool before key nf → Recorded1 pool after key nf) :
    Interval11 pool [] before after := by
  exact ⟨preserve,by simp,by simp,by simp,List.Pairwise.nil⟩

/-- Pure composition of proved intervals, including the cross-position
contradiction. No runtime interpretation or new trace is constructed. -/
theorem compose_interval11 (pool : solana_pubkey.Pubkey) (xs ys : List Execution21)
    (a b c : PhysicalAccountState) (left : Interval11 pool xs a b)
    (right : Interval11 pool ys b c) : Interval11 pool (xs ++ ys) a c := by
  refine ⟨fun key nf h => right.1 key nf (left.1 key nf h),?_,?_,?_,?_⟩
  · intro r member key nf withdrawal
    rcases List.mem_append.mp member with first | later
    · exact right.1 key nf (left.2.1 r first key nf withdrawal)
    · exact right.2.1 r later key nf withdrawal
  · intro key nf marker r member later withdrawal
    rcases List.mem_append.mp member with first | last
    · exact left.2.2.1 key nf marker r first later withdrawal
    · exact right.2.2.1 key nf (left.1 key nf marker) r last later withdrawal
  · intro r member key nf withdrawal
    rcases List.mem_append.mp member with first | last
    · exact left.2.2.2.1 r first key nf withdrawal
    · exact right.2.2.2.1 r last key nf withdrawal
  · apply List.pairwise_append.mpr
    refine ⟨left.2.2.2.2,right.2.2.2.2,?_⟩
    intro earlier he later hl key first second hw₁ hw₂
    exact right.2.2.1 key first (left.2.1 earlier he key first hw₁) later hl second hw₂

/-- The root step's admission excludes a marker that is already recorded.
This is F6's no-recreation contradiction, not an assumed freshness field. -/
theorem root_interval11 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (r : Execution21) (success : r.RootSuccess)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : RootRows11 pool system r) : Interval11 pool [r] r.pre r.post := by
  have step := root_step11 writes exec pool system distinct r success complete rows
  refine ⟨step.1,?_,?_,?_,by simp⟩
  · intro x hx key nf hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key nf hw).2
  · intro key nf marker x hx later hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key later hw).1 marker.1
  · intro x hx key nf hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key nf hw).2

/-- Structural induction over ordered raw roots, retaining every original
nullifier at the interval endpoint and all positional cross-root exclusions. -/
theorem roots_induction11 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (roots : List Execution21)
    (success : ∀ r ∈ roots, r.RootSuccess)
    (complete : ∀ r ∈ roots, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ r ∈ roots, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Thread21 roots before after) :
    Interval11 pool roots before after := by
  induction roots generalizing before after with
  | nil =>
    cases thread
    exact empty_interval11 pool _ _ (fun _ _ h => h)
  | cons r rs ih =>
    cases thread with
    | cons _ _ _ _ first tail =>
      have one := root_interval11 writes exec pool system distinct r
        (success r List.mem_cons_self) (complete r List.mem_cons_self) (rows r List.mem_cons_self)
      rw [first] at one
      have rest := ih (fun x hx => success x (List.mem_cons_of_mem _ hx))
        (fun x hx => complete x (List.mem_cons_of_mem _ hx))
        (fun x hx => rows x (List.mem_cons_of_mem _ hx)) r.post after tail
      exact compose_interval11 pool [r] rs before r.post after one rest

/-- The existing committed_sequence13 / VAULT-CONS domain. No Root13
observation is transported into a source call; only its existing success,
root order, preprocessing and transaction endpoints are projected. -/
theorem committed_induction11 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    Interval11 pool (ts.flatMap (fun t => t.1.instructions)) before after := by
  induction ts generalizing before after with
  | nil =>
    change before = after at thread
    subst after
    exact empty_interval11 pool _ _ (fun _ _ h => h)
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := thread
    obtain ⟨committed,roots,rootThread,evidence,preprocess⟩ := source t List.mem_cons_self
    have success : ∀ r ∈ t.1.instructions, r.RootSuccess := by
      intro r member
      rw [roots] at member
      obtain ⟨observed,hm,eq⟩ := List.mem_map.mp member
      subst r
      exact (evidence observed hm).2
    have pre := empty_interval11 pool t.1.before t.1.entry
      (fun key nf h => preprocessing_recorded1 pool system key t.1 nf preprocess distinct h)
    have one := roots_induction11 writes exec pool system distinct t.1.instructions success
      (complete t List.mem_cons_self) (rows t List.mem_cons_self) _ _ rootThread
    have endpoint : t.1.tentative = t.1.after := by simp [Transaction21.after,committed]
    rw [endpoint] at one
    have localResult := compose_interval11 pool [] t.1.instructions _ _ _ pre one
    simp only [List.nil_append] at localResult
    rw [first] at localResult
    have rest := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
      (fun x hx => complete x (List.mem_cons_of_mem _ hx))
      (fun x hx => rows x (List.mem_cons_of_mem _ hx)) t.1.after after tail
    exact compose_interval11 pool t.1.instructions _ _ _ _ localResult rest

/-- F8: round 1's exact nonvacuous marker safety and positional Pairwise
conjunct, on arbitrary finite committed sequences with the adopted primitive
rows instantiated at the SAME complete raw roots. F9 is not used. -/
theorem f8_marker_safety11 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    MarkerSafety1 pool ts ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Withdrawal1 pool r key nf →
      Recorded1 pool after key nf) := by
  have result := committed_induction11 writes exec pool system token mint pda vault initial distinct
    ts source complete rows before after thread
  have member : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      r ∈ ts.flatMap (fun t => t.1.instructions) := by
    intro t ht r hr
    exact List.mem_flatMap.mpr ⟨t,ht,hr⟩
  exact ⟨⟨fun t ht r hr => result.2.2.2.1 r (member t ht r hr),result.2.2.2.2⟩,
    fun t ht r hr => result.2.1 r (member t ht r hr)⟩

/-- Failed transactions do not contribute attempted Withdrawal1 roots to the
committed list. The separate ADOPTED atomic row preserves every prior record,
including its original nullifier, through an arbitrary failed transaction. -/
theorem failed_interval11 (pool : solana_pubkey.Pubkey) (t : Transaction21)
    (atomic : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) :
    Interval11 pool [] t.before t.after := by
  apply empty_interval11
  intro key nf marker
  exact (failed_recorded1 pool key t atomic failed nf).2 marker

set_option pp.fullNames true
set_option pp.piBinderNames true
#print Interval11
#check @roots_induction11
#check @committed_induction11
#check @f8_marker_safety11
#check @failed_interval11
#print axioms empty_interval11
#print axioms compose_interval11
#print axioms root_interval11
#print axioms roots_induction11
#print axioms committed_induction11
#print axioms f8_marker_safety11
#print axioms failed_interval11
end AspisRefine.State.RawSequence11
end
