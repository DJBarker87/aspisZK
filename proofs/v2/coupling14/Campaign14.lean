import Journal13
import Reserve14

noncomputable section
namespace V2.Coupling.Fourteen
open Sound.RO Sound.RO.Exchange Refine Settlement History
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 480000

-- Separate the supported invocation trace from the ordered list of other
-- shared reads. The combined list retains the actual chronological order.
inductive Interleave : List Exchange.Bytes → List Exchange.Bytes → List Exchange.Bytes → Prop
  | nil : Interleave [] [] []
  | main {a b c} (k) : Interleave a b c → Interleave (k::a) b (k::c)
  | extra {a b c} (k) : Interleave a b c → Interleave a (k::b) (k::c)

theorem merge {a b c : List Exchange.Bytes} (m : Interleave a b c) :
    c.length = a.length + b.length ∧ a.Sublist c ∧ b.Sublist c := by
  induction m with
  | nil => exact ⟨rfl,.slnil,.slnil⟩
  | main k _ ih =>
    exact ⟨by simp [ih.1,Nat.succ_add],ih.2.1.cons_cons _,ih.2.2.cons _⟩
  | extra k _ ih =>
    exact ⟨by simp [ih.1,add_assoc],ih.2.1.cons _,ih.2.2.cons_cons _⟩

-- Account for every append and every validated record on reopen. Each open
-- scans both files. Include old records, even across separate wallet calls.
inductive Nonces : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | done (size) : Nonces size 0 0 size 0
  | start {size opens calls final cost} : Nonces size opens calls final cost →
      Nonces size (opens+1) calls final (size+cost)
  | pay {size opens calls final cost used} : used ≤ 8 →
      Nonces (size+used) opens calls final cost →
      Nonces size opens (calls+1) final (used+cost)

theorem checksumCost {size opens calls final cost}
    (h : Nonces size opens calls final cost) :
    size ≤ final ∧ final ≤ size + 8*calls ∧ cost + size ≤ final + opens*final := by
  induction h with
  | done => simp
  | start _ ih => rw [Nat.add_mul,one_mul]; omega
  | pay _ _ ih => omega

def capacity := 2^96 + 1369 * 2^20 + 2^28 * 2^20
def poolBytes (H : MultiRho3.Hash) (ts : List Invocation) := ts.flatMap (recorded H)

variable {p sys : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb : PoolRefBytes24}
  {v : Vault} {s t : Funds5P.State} {xs : List Entry} (H : MultiRho3.Hash)

-- Finished and interrupted invocations, with verifier-only replays charged
-- separately. No deduplication, including for two identical binding inputs.
theorem runtime (spec : SHA (block ∘ H)) (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : Recorded p sys v cb cl s t xs) :
    FundsW24 p v s t (xs.flatMap effects) ∧ (∃ ts, Expand H xs ts) ∧
    ∀ ts, Expand H xs ts → ∀ cs : List Settlement.Call,
    (∀ c ∈ cs, Settlement.actual c ≠ .div) →
    ∀ (aux other full : List Exchange.Bytes) (z : Trace), Consistent (block ∘ H) z →
    Interleave (cs.flatMap (Settlement.keys H)) aux other →
    Interleave (poolBytes H ts) other full →
    let final := events H full ++ z
    Consistent (block ∘ H) final ∧ (replay H ts z).Sublist final ∧
    (xs.flatMap lost).Sublist ts ∧
    full.length ≤ 1373 * attempts xs + 1369 * cs.length + aux.length ∧
    (z.length + 1373 * attempts xs + 1369 * cs.length + aux.length ≤ capacity →
      final.length ≤ capacity) := by
  obtain ⟨funds,exist,all⟩ := counted H spec sdk run
  refine ⟨funds,exist,?_⟩
  intro ts exp cs live aux other full z good logs order final
  obtain ⟨lostSub,n,eq,_,cost,_⟩ := all ts exp z good
  obtain ⟨n₁,_,_⟩ := merge logs
  obtain ⟨n₂,sub,_⟩ := merge order
  have cn := reads H spec cs live
  have pool : (poolBytes H ts).length ≤ 1373 * attempts xs := by
    rw [eq,List.length_append,events,List.length_map,List.length_reverse] at cost
    rw [Nat.add_comm z.length] at cost
    exact Nat.le_of_add_le_add_right cost
  have total : full.length ≤ 1373 * attempts xs + 1369 * cs.length + aux.length := by omega
  refine ⟨Settlement.extend H full z good,?_,lostSub,total,?_⟩
  · rw [eq]
    exact (sub.reverse.map _).append_right z
  · simp only [final,events,List.length_append,List.length_map,List.length_reverse]
    omega

-- Example allocation within the published budget. The general theorem above
-- also allows many more failed submissions when other costs are smaller.
theorem allocation {q m c a size opens calls final cost : ℕ}
    (n : Nonces size opens calls final cost) (initial : size = 0)
    (ext : q ≤ 2^96) (inv : m ≤ 2^20) (localChecks : c ≤ 2 * 2^20)
    (paid : calls ≤ 2^20) (opened : opens ≤ 2^20)
    (remaining : a ≤ 260044098 * 2^20) :
    q + 1373*m + 1369*c + (cost + a) ≤ capacity := by
  obtain ⟨_,f,h⟩ := checksumCost n
  have cap : final ≤ 8 * 2^20 := by omega
  have product := Nat.mul_le_mul opened cap
  unfold capacity
  omega

#print axioms merge
#print axioms checksumCost
#print axioms runtime
#print axioms allocation
end V2.Coupling.Fourteen
