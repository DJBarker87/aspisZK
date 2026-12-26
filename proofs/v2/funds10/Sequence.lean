import Processor

set_option autoImplicit false
namespace V2.Funds10
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds5 V2.Funds5P

-- Events are in execution order. Failed transactions contribute no events.
inductive HistoryW24 (p sys : PK) (v : Vault) (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    State → State → List Event → Prop where
  | nil (s) : HistoryW24 p sys v cb cl s s []
  | root {s t u e es} : processAtW24 p v cb cl s t e → HistoryW24 p sys v cb cl t u es →
      HistoryW24 p sys v cb cl s u (e :: es)
  | fees {s t u es} : PreprocessFeePayerOwnerRow24 sys s t →
      (v.native = true → (s v.key).copied_owner ≠ sys) → HistoryW24 p sys v cb cl t u es →
      HistoryW24 p sys v cb cl s u es
  | rollback {s t u es} : FailedTransactionRollbackRow24 sys s t →
      (v.native = true → (s v.key).copied_owner ≠ sys) → HistoryW24 p sys v cb cl t u es →
      HistoryW24 p sys v cb cl s u es

def logOf (es : List Event) := es.flatMap queries

structure FundsW24 (p : PK) (v : Vault) (s t : State) (es : List Event) : Prop where
  balance : cash v t + (es.map outgoing).sum = cash v s + (es.map incoming).sum
  unique : ((logOf es).map ident).Nodup
  authorisation : ∀ q ∈ logOf es, AcceptedW24 p q
  fresh : ∀ q ∈ logOf es, ¬ Spent p s (ident q)
  occupied : ∀ q ∈ logOf es, Spent p t (ident q)
  retained : Keeps p s t

variable {p sys : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb : PoolRefBytes24}
    {v : Vault} {s t u : State} {e : Event} {es : List Event}

theorem Spent.mono {id} (old : Spent p s id) (keep : Keeps p s t) : Spent p t id := by
  obtain ⟨k,h,hk⟩ := old
  exact ⟨k,h,keep k hk⟩

theorem FundsW24.prepend (head : LocalW24 p v s t e) (tail : FundsW24 p v t u es) :
    FundsW24 p v s u (e :: es) := by
  obtain ⟨bal,keep,one⟩ := head
  have mem : ∀ q, q ∈ logOf (e :: es) ↔ q ∈ queries e ∨ q ∈ logOf es := by
    simp [logOf]
  constructor
  · have rest := tail.balance
    simp only [List.map_cons,List.sum_cons]
    omega
  · have nodup : ((queries e).map ident).Nodup := by cases e <;> simp [queries]
    rw [show logOf (e :: es) = queries e ++ logOf es from List.flatMap_cons,
      List.map_append,List.nodup_append]
    refine ⟨nodup,tail.unique,?_⟩
    intro id h1 id2 h2 ne
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp h1
    obtain ⟨r,n,eq⟩ := List.mem_map.mp h2
    exact tail.fresh r n (by rw [eq, ← ne]; exact (one q m).2.2)
  · intro q h
    exact ((mem q).mp h).elim (fun m => (one q m).1) (tail.authorisation q)
  · intro q h
    exact ((mem q).mp h).elim (fun m => (one q m).2.1)
      (fun m old => tail.fresh q m (old.mono keep))
  · intro q h
    exact ((mem q).mp h).elim (fun m => (one q m).2.2.mono tail.retained) (tail.occupied q)
  · exact fun k hk => tail.retained k (keep k hk)

theorem FundsW24.frame (row : FailedTransactionRollbackRow24 sys s t)
    (nv : v.native = true → (s v.key).copied_owner ≠ sys)
    (tail : FundsW24 p v t u es) : FundsW24 p v s u es := by
  have keep : Keeps p s t := fun _ hk => markerOccupied_preserved_rollback row hk
  have same : cash v t = cash v s := by
    unfold cash
    split
    · rename_i kind
      have eq := by_contra fun ne => nv kind (row.2.2 v.key ne)
      rw [eq]
    · unfold V2.Funds5.balance
      rw [row.2.1]
  exact ⟨by rw [← same]; exact tail.balance,tail.unique,tail.authorisation,
    fun q h old => tail.fresh q h (old.mono keep),tail.occupied,
    fun k hk => tail.retained k (keep k hk)⟩

theorem funds_pin5_w24 (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : HistoryW24 p sys v cb cl s t es) : FundsW24 p v s t es := by
  induction run with
  | nil s =>
    exact ⟨rfl,by simp [logOf],by simp [logOf],by simp [logOf],by simp [logOf],fun _ h => h⟩
  | root h _ ih => exact ih.prepend (processAtW24_sound sdk h)
  | fees row nv _ ih | rollback row nv _ ih => exact ih.frame row nv

theorem payout_requires_proof_w24 (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : HistoryW24 p sys v cb cl s t es)
    (drop : cash v t < cash v s) :
    ∃ q ∈ logOf es, 0 < paid q.withdrawal + paid q.fee ∧ AcceptedW24 p q := by
  have f := funds_pin5_w24 sdk run
  have pos : 0 < (es.map outgoing).sum := by have := f.balance; omega
  obtain ⟨event,mem,h⟩ : ∃ x ∈ es, 0 < outgoing x := by
    by_contra! h
    have zero : (es.map outgoing).sum = 0 := List.sum_eq_zero fun x hx => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact Nat.eq_zero_of_le_zero (h y hy)
    omega
  cases event with
  | spend q =>
    have m : q ∈ logOf es := List.mem_flatMap.mpr ⟨_,mem,by simp [queries]⟩
    exact ⟨q,m,h,f.authorisation _ m⟩
  | _ => simp [outgoing] at h

#print axioms funds_pin5_w24
#print axioms payout_requires_proof_w24
end V2.Funds10
