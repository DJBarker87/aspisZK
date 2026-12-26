import Cuts12
noncomputable section
namespace V2.Coupling.History
open Aeneas Sound.RO Sound.RO.Exchange Refine Settlement
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 420000

-- A rollback drops every committed effect of this transaction. The accounting
-- log retains each invocation, including completed calls before an interruption.
inductive Entry where
  | commit (e : Funds10.Event) (a b d f : Exchange.Bytes)
  | fees
  | rollback (attempts : List Invocation)

def effects : Entry → List Funds10.Event
  | .commit e .. => [e]
  | _ => []

def lost : Entry → List Invocation
  | .rollback attempts => attempts
  | _ => []

inductive Recorded (p sys : PK) (v : Vault) (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    Funds5P.State → Funds5P.State → List Entry → Prop where
  | nil (s) : Recorded p sys v cb cl s s []
  | root {s t u e xs} (a b d f : Exchange.Bytes) : processAtW24 p v cb cl s t e →
      Recorded p sys v cb cl t u xs → Recorded p sys v cb cl s u (.commit e a b d f :: xs)
  | fees {s t u xs} : PreprocessFeePayerOwnerRow24 sys s t →
      (v.native = true → (s v.key).copied_owner ≠ sys) → Recorded p sys v cb cl t u xs →
      Recorded p sys v cb cl s u (.fees :: xs)
  | rollback {s t u xs} (attempts : List Invocation) : FailedTransactionRollbackRow24 sys s t →
      (v.native = true → (s v.key).copied_owner ≠ sys) → Recorded p sys v cb cl t u xs →
      Recorded p sys v cb cl s u (.rollback attempts :: xs)

variable {p sys : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb : PoolRefBytes24}
    {v : Vault} {s t : Funds5P.State} {xs : List Entry}

theorem erase (run : Recorded p sys v cb cl s t xs) :
    HistoryW24 p sys v cb cl s t (xs.flatMap effects) := by
  induction run with
  | nil => exact .nil _
  | root _ _ _ _ step _ ih => exact .root step ih
  | fees step nv _ ih => exact .fees step nv ih
  | rollback _ step nv _ ih => exact .rollback step nv ih

def attempts (xs : List Entry) :=
  (Funds10.logOf (xs.flatMap effects)).length + (xs.flatMap lost).length

theorem charge (ts : List Invocation) :
    attempts (.rollback ts :: xs) = ts.length + attempts xs := by
  simp only [attempts,List.flatMap_cons,effects,List.nil_append,lost,List.length_append]
  omega

variable (H : MultiRho3.Hash)

-- Relate every surviving query to a successful translated call in order.
-- A rollback consumes no successful query from the committed list.
inductive Expand : List Entry → List Invocation → Prop where
  | nil : Expand [] []
  | spend {xs ts q c a b d f} (ok : responds H q c)
      (live : runs (.returned a b (inner c) d f)) :
      Expand xs ts → Expand (.commit (.spend q) a b d f :: xs)
        (.outer (.returned a b (inner c) d f) live :: ts)
  | other {xs ts e a b d f} : Funds10.queries e = [] →
      Expand xs ts → Expand (.commit e a b d f :: xs) ts
  | fees {xs ts} : Expand xs ts → Expand (.fees :: xs) ts
  | rollback {xs ts} (rs : List Invocation) : Expand xs ts → Expand (.rollback rs :: xs) (rs ++ ts)

theorem account {ts} (h : Expand H xs ts) :
    ts.length = attempts xs ∧ (xs.flatMap lost).Sublist ts := by
  induction h with
  | nil => exact ⟨rfl,.slnil⟩
  | spend _ _ _ ih =>
    refine ⟨?_,ih.2.cons _⟩
    simp only [attempts,Funds10.logOf,List.flatMap_cons,effects,lost,List.nil_append,
      List.singleton_append,Funds10.queries,List.length_cons] at *
    omega
  | other empty _ ih =>
    simpa only [attempts,Funds10.logOf,List.flatMap_cons,effects,lost,List.nil_append,
      List.singleton_append,empty] using ih
  | fees _ ih => exact ih
  | rollback rs _ ih =>
    rw [charge,List.length_append,List.flatMap_cons,lost]
    exact ⟨by rw [ih.1],ih.2.append_left rs⟩

theorem expand (spec : SHA (block ∘ H))
    (ok : ∀ q ∈ Funds10.logOf (xs.flatMap effects), AcceptedW24 p q) :
    ∃ ts, Expand H xs ts := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,Funds10.logOf,List.flatMap_append,List.forall_mem_append] at ok
    obtain ⟨ts,tail⟩ := ih ok.2
    cases x with
    | fees => exact ⟨_,.fees tail⟩
    | rollback rs => exact ⟨_,.rollback rs tail⟩
    | commit e a b d f =>
      cases e with
      | spend q =>
        obtain ⟨cs,rel,live,_⟩ := extract H spec p [q] ok.1
        cases rel with
        | cons hit _ =>
          refine ⟨_,.spend hit ?_ tail⟩
          intro k mem
          have eq := List.mem_singleton.mp mem
          rw [eq]
          exact live _ (.head _)
      | _ => exact ⟨_,.other rfl tail⟩

theorem counted (spec : SHA (block ∘ H)) (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : Recorded p sys v cb cl s t xs) :
    FundsW24 p v s t (xs.flatMap effects) ∧ (∃ ts, Expand H xs ts) ∧
    ∀ ts, Expand H xs ts → ∀ z, Consistent (block ∘ H) z →
      (xs.flatMap lost).Sublist ts ∧ ts.length = attempts xs ∧
      replay H ts z = events H (ts.flatMap (recorded H)) ++ z ∧
      Consistent (block ∘ H) (replay H ts z) ∧
      (replay H ts z).length ≤ z.length + 1373 * attempts xs ∧
      ∀ other : ℕ, attempts xs ≤ 2^20 → z.length ≤ 2^96 →
        other + 4 * attempts xs ≤ 2^28 * 2^20 →
        (replay H ts z).length + other ≤ 2^96 + 1369 * 2^20 + 2^28 * 2^20 := by
  have funds := funds_pin5_w24 sdk (erase run)
  refine ⟨funds,expand H spec funds.authorisation,?_⟩
  intro ts h z hz
  obtain ⟨n,sub⟩ := account H h
  obtain ⟨eq,con,cost⟩ := countHistory H spec ts z hz
  rw [n] at cost
  exact ⟨sub,n,eq,con,cost,fun _ _ _ _ => by omega⟩

#print axioms erase
#print axioms charge
#print axioms account
#print axioms expand
#print axioms counted
end V2.Coupling.History
