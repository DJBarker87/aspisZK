import Meter10
import compose6.Withdrawal

noncomputable section
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

namespace V2.Compose.Step3.Capture
open V2.Sound.RO V2.Sound.RO.Exchange V2.Refine V2.Refine.Fwd8 V2.Refine.Rev
open V2.Refine.Iff.Fixture V2.Refine.Iff.Accepting
open V2Model.B3Replay V2.ZK V2.Funds10 V2.Funds10.Sample V2.Funds2.RuntimeRows24
open V2.Redirect2 V2.Refine.OnlineProof
open V2.Funds5 V2.Funds5P V2.Compose.Step3.Linked.Withdrawal
open V2.Coupling

def oracle10 := value ∘ extendLog poolContinuation
def inner10 : Settlement.Call := ⟨signedCall.pub,signedCall.slices,signedCall.proof⟩
def requests10 := [carrierKey,seedKey] ++ Settlement.keys oracle10 inner10 ++ [bindingKey]
def history10 := Settlement.events oracle10 requests10

theorem blocks10 : block ∘ oracle10 = extendLog poolContinuation := by
  funext k
  exact value_inj (roundtrip _)

private theorem union10 (H : Exchange.Bytes → V2.Sound.RO.Digest) (a b c : Exchange.Bytes) (ks : List Exchange.Bytes) (z : Trace)
    (seen : TraceContains z H ks) :
    (Settlement.events H ([a,b] ++ ks ++ [c])).toFinset.card ≤ 3 + z.length := by
  let more := Settlement.events H [a,b,c]
  have sub : (Settlement.events H ([a,b] ++ ks ++ [c])).toFinset ⊆ (more ++ z).toFinset := by
    intro x hx
    simp only [List.mem_toFinset,Settlement.events,List.mem_map,List.mem_reverse,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    obtain ⟨k,h,rfl⟩ := hx
    rw [List.mem_toFinset,List.mem_append]
    by_cases hm : k ∈ ks
    · exact .inr (seen k hm)
    · left
      apply List.mem_map.mpr
      exact ⟨k,List.mem_reverse.mpr (by simp; tauto),rfl⟩
  refine (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_append]
  exact le_rfl

theorem logged10 (spec : SHA (extendLog poolContinuation)) (alloc : VerifierAllocations)
    (ok : signedCall.actual) :
    (∃ ps, Executes (Settlement.program inner10) ps (Settlement.actual inner10) ∧
      ps.map keyBytes = Settlement.keys oracle10 inner10) ∧
    TraceContains frozenTrace oracle10 (Settlement.keys oracle10 inner10) ∧
    Consistent (extendLog poolContinuation) history10 ∧
    history10.length ≤ 1372 ∧ history10.toFinset.card ≤ 1266 ∧
    ∀ z, Consistent (extendLog poolContinuation) z →
      Settlement.events oracle10 [bindingKey] ++ Settlement.replayList oracle10 [inner10]
        (Settlement.events oracle10 [carrierKey,seedKey] ++ z) = history10 ++ z := by
  have hs : SHA (block ∘ oracle10) := blocks10.symm ▸ spec
  have live : Settlement.actual inner10 ≠ .div := by
    have eq : Settlement.actual inner10 = .ok (.Ok ()) := ok
    rw [eq]; exact Aeneas.Std.ok_not_div
  have seen : TraceContains frozenTrace oracle10 (Settlement.keys oracle10 inner10) := by
    unfold Settlement.keys
    rw [blocks10]
    exact (acceptance spec alloc (agrees _) clean (accepted alloc)).2.2
  refine ⟨(Settlement.hostCalls oracle10 inner10 hs live _).mpr rfl,seen,?_,?_,?_,?_⟩
  · rw [← blocks10]
    unfold history10
    simpa only [List.append_nil] using Settlement.extend oracle10 requests10 []
      (by intro k d h; cases h)
  · have n := Settlement.count oracle10 inner10 hs live
    simp only [history10,Settlement.events,requests10,List.length_map,List.length_reverse,
      List.length_append,List.length_cons,List.length_nil]
    omega
  · have sub := union10 oracle10 carrierKey seedKey bindingKey (Settlement.keys oracle10 inner10) frozenTrace seen
    rw [frozenTrace_length] at sub
    exact sub
  · intro z hz
    rw [← blocks10] at hz
    rw [Settlement.ordered oracle10 hs [inner10] (by simpa only [List.mem_singleton,forall_eq] using live) _
      (Settlement.extend oracle10 _ _ hz)]
    simp only [history10,requests10,Settlement.events,List.reverse_append,List.map_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

#print axioms blocks10
#print axioms logged10
end V2.Compose.Step3.Capture
