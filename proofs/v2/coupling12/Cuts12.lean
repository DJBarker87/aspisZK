import Prefixes12
noncomputable section
namespace V2.Coupling.History
open Sound.RO Sound.RO.Exchange Settlement Refine
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

-- A runtime abort may interrupt a digest loop. No completion or termination
-- assumption is needed in this case. Before dispatch there are two outer reads.
inductive Invocation where
  | outer (p : Prefix) (ok : runs p)
  | paused (a b : Bytes) (v : V2.Campaign.Meter.Prefix)

variable (H : MultiRho3.Hash)
def recorded : Invocation → List Bytes
  | .outer p _ => inputs H p
  | .paused a b v => a :: b :: (requests v.reads).map keyBytes

theorem countInvocation (spec : SHA (block ∘ H)) (v : Invocation) :
    (recorded H v).length ≤ 1373 := by
  cases v with
  | outer p ok => exact bound H spec p ok
  | paused a b t =>
    have size := V2.Campaign.Meter.prefix_bound t.run
    simp only [recorded,requests,List.length_cons,List.length_map]
    omega

theorem cutAtVerifier (spec : SHA (block ∘ H)) (a b : Bytes) (c : Settlement.Call)
    {l o} (cut : V2.Campaign.Meter.Trail (program c) l o)
    (same : faithful H l) (live : Settlement.actual c ≠ .div) :
    a :: b :: (requests l).map keyBytes <+: inputs H (.verifier a b c) := by
  obtain ⟨tail,ht⟩ := ((interrupted H spec c cut same).2 live).1
  exact ⟨tail,by simp [inputs,split,ht]⟩

def replay (ts : List Invocation) (z : Trace) :=
  ts.foldl (fun t v => events H (recorded H v) ++ t) z

theorem countHistory (spec : SHA (block ∘ H)) (ts : List Invocation)
    (z : Trace) (ok : Consistent (block ∘ H) z) :
    replay H ts z = events H (ts.flatMap (recorded H)) ++ z ∧
    Consistent (block ∘ H) (replay H ts z) ∧
    (replay H ts z).length ≤ z.length + 1373 * ts.length := by
  induction ts generalizing z with
  | nil => exact ⟨rfl,ok,by simp [replay]⟩
  | cons t ts ih =>
    obtain ⟨e,s,h⟩ := ih _ (Settlement.extend H (recorded H t) z ok)
    change replay H ts (events H (recorded H t) ++ z) = _ ∧ _
    refine ⟨?_,s,?_⟩
    · rw [e,List.flatMap_cons]
      simp only [events,List.reverse_append,List.map_append,List.append_assoc]
    · have ht := countInvocation H spec t
      simp only [events,List.length_append,List.length_map,List.length_reverse] at h
      simp only [replay,List.foldl_cons,List.length_cons,events] at *
      omega

theorem combined (spec : SHA (block ∘ H)) (ts : List Invocation)
    (z : Trace) (ok : Consistent (block ∘ H) z)
    (n : ts.length ≤ 2^20) (q : z.length ≤ 2^96) (other : ℕ)
    (room : other + 4 * ts.length ≤ 2^28 * 2^20) :
    (replay H ts z).length + other ≤ 2^96 + 1369 * 2^20 + 2^28 * 2^20 := by
  have h := (countHistory H spec ts z ok).2.2
  omega

open Funds2.RuntimeRows24 Funds5 Funds5P Funds10 in
theorem noRollbackCount (p sys : PK) (v : Vault) (cb : PoolCellBytes24)
    (cl : PoolCellLamports24) (s : Funds5P.State)
    (owner : v.native = true → (s v.key).copied_owner ≠ sys) :
    let T := HistoryW24 p sys v cb cl s s []
    let stay : FailedTransactionRollbackRow24 sys s s :=
      ⟨fun _ => rfl,fun _ => rfl,fun _ h => (h rfl).elim⟩
    ¬∃ count : T → ℕ, count (.nil s) = 0 ∧
      ∀ h : T, count (.rollback stay owner h) = count h + 1 := by
  intro T stay
  rintro ⟨f,zero,step⟩
  have h := step (.nil s)
  have same : f (.rollback stay owner (.nil s)) = f (.nil s) := rfl
  omega

#print axioms noRollbackCount
#print axioms countInvocation
#print axioms cutAtVerifier
#print axioms countHistory
#print axioms combined
end V2.Coupling.History
