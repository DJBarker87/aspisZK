import Order11
noncomputable section
namespace V2.Coupling.History
open Aeneas Sound.RO Sound.RO.Exchange Refine Settlement
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 230000

-- Each committed spend contributes one full path. An aborted invocation
-- can occur at any position, including after the final spend.
inductive Weave : List Compose.Call → List Prefix → Prop
  | nil : Weave [] []
  | abort {cs ps p} : runs p → Weave cs ps → Weave cs (p :: ps)
  | spend {cs ps c} (a b d e : Exchange.Bytes) : Weave cs ps →
      Weave (c :: cs) (.returned a b (inner c) d e :: ps)

variable (H : MultiRho3.Hash)
theorem running {cs : List Compose.Call} {ps : List Prefix} (w : Weave cs ps)
    {qs} (calls : List.Forall₂ (responds H) qs cs) :
    cs.length ≤ ps.length ∧ ∀ p ∈ ps, runs p := by
  induction w generalizing qs with
  | nil => simp
  | abort live _ ih =>
    obtain ⟨n,rest⟩ := ih calls
    rw [List.forall_mem_cons,List.length_cons]
    exact ⟨Nat.le.step n,live,rest⟩
  | @spend cs ps c a b d e _ ih =>
    cases calls with
    | cons hit more =>
      obtain ⟨n,rest⟩ := ih more
      rw [List.forall_mem_cons,List.length_cons,List.length_cons]
      refine ⟨Nat.succ_le_succ n,?_,rest⟩
      intro x mem
      have same : x = inner c := List.mem_singleton.mp mem
      have ok : Settlement.actual (inner c) = .ok (.Ok ()) := hit.2.1
      rw [same,ok]
      exact Std.ok_not_div

theorem historyBudget {p sys : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24}
    {rb : PoolRefBytes24} {v : Vault} {s t : Funds5P.State} {es : List Funds10.Event}
    (spec : SHA (block ∘ H)) (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : HistoryW24 p sys v cb cl s t es) :
    FundsW24 p v s t es ∧ ∃ cs, List.Forall₂ (responds H) (Funds10.logOf es) cs ∧
    ∀ ps, Weave cs ps → ∀ z, Consistent (block ∘ H) z →
      let tr := ps.foldl (fun u a => step H a u) z
      (Funds10.logOf es).length ≤ ps.length ∧
      tr = events H (ps.flatMap (inputs H)) ++ z ∧ Consistent (block ∘ H) tr ∧
      tr.length ≤ z.length + 1373 * ps.length ∧
      ∀ other : ℕ, ps.length ≤ 2^20 → z.length ≤ 2^96 →
        other + 4 * ps.length ≤ 2^28 * 2^20 →
        tr.length + other ≤ 2^96 + 1369 * 2^20 + 2^28 * 2^20 := by
  obtain ⟨funds,cs,calls,len,_⟩ := campaign H spec sdk run
  refine ⟨funds,cs,calls,?_⟩
  intro ps woven z good
  obtain ⟨n,live⟩ := running H woven calls
  obtain ⟨ordered,consistent,cost⟩ := sequence H spec ps live z good
  exact ⟨len ▸ n,ordered,consistent,cost,
    fun other m q room => budget H spec ps live z good m q other room⟩

#print axioms running
#print axioms historyBudget
end V2.Coupling.History
