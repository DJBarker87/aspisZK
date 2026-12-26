import Meter10
import compose6.Withdrawal

noncomputable section
namespace V2.Coupling.History
open Aeneas Aeneas.Std Sound.RO Sound.RO.Exchange Refine
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10 Compose
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def inner (c : Compose.Call) : Settlement.Call := ⟨c.pub,c.slices,c.proof⟩
variable (H : MultiRho3.Hash)
def responds (q : Query) (c : Compose.Call) :=
  Invoked q c ∧ c.actual ∧ ∃ ps, Executes (Settlement.program (inner c)) ps (.ok (.Ok ())) ∧
    ps.map keyBytes = Settlement.keys H (inner c)

theorem extract (spec : SHA (block ∘ H)) (p : PK) (qs : List Query)
    (ok : ∀ q ∈ qs, AcceptedW24 p q) :
    ∃ calls, List.Forall₂ (responds H) qs calls ∧
      (∀ c ∈ calls, Settlement.actual (inner c) ≠ .div) ∧ calls.length = qs.length := by
  induction qs with
  | nil => exact ⟨[],.nil,by simp,rfl⟩
  | cons q qs ih =>
    obtain ⟨c,h,hit⟩ := invoked_of_accepted (ok q (.head _))
    have eq : Settlement.actual (inner c) = .ok (.Ok ()) := hit
    have run := (Settlement.hostCalls H (inner c) spec (eq ▸ Aeneas.Std.ok_not_div) _).mpr rfl
    rw [eq] at run
    obtain ⟨cs,rel,live,len⟩ := ih (fun a m => ok a (.tail _ m))
    refine ⟨c::cs,.cons ⟨h,hit,run⟩ rel,?_,by simp [len]⟩
    rw [List.forall_mem_cons]
    exact ⟨by rw [eq]; exact Aeneas.Std.ok_not_div,live⟩

-- All callers, including a terminating verifier error, pay for every read.
theorem reads (spec : SHA (block ∘ H)) (cs : List Settlement.Call)
    (live : ∀ c ∈ cs, Settlement.actual c ≠ .div) :
    (cs.flatMap (Settlement.keys H)).length ≤ 1369 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.forall_mem_cons] at live
    have h := Settlement.count H c spec live.1
    have t := ih live.2
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem campaign {p sys : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb : PoolRefBytes24}
    {v : Vault} {s t : Funds5P.State} {es : List Funds10.Event}
    (spec : SHA (block ∘ H)) (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : HistoryW24 p sys v cb cl s t es) :
    FundsW24 p v s t es ∧ ∃ cs, List.Forall₂ (responds H) (Funds10.logOf es) cs ∧
    cs.length = (Funds10.logOf es).length ∧
    let vs := cs.map inner
    let ks := vs.flatMap (Settlement.keys H)
    ks.length ≤ 1369 * (Funds10.logOf es).length ∧
    ∀ z, Consistent (block ∘ H) z →
      Settlement.replayList H vs z = Settlement.events H ks ++ z ∧
      Consistent (block ∘ H) (Settlement.replayList H vs z) := by
  have funds := funds_pin5_w24 sdk run
  obtain ⟨cs,rel,live,len⟩ := extract H spec p _ funds.authorisation
  have alive : ∀ c ∈ cs.map inner, Settlement.actual c ≠ .div := by
    intro c m
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
    exact live a h
  refine ⟨funds,cs,rel,len,?_,fun z hz => ?_⟩
  · simpa only [List.length_map,len] using reads H spec _ alive
  · have eq := Settlement.ordered H spec _ alive z hz
    exact ⟨eq,eq.symm ▸ Settlement.extend H _ z hz⟩

#print axioms extract
#print axioms reads
#print axioms campaign
end V2.Coupling.History
