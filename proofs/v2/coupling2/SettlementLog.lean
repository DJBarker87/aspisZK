import Logged
import HostVerifier
import ExecutionTotal
import VerifierHistory

noncomputable section
namespace V2.Coupling.Settlement
open Aeneas Aeneas.Std AspisV2 aspis_r1_cost_probe V2.Refine
open Sound.RO Sound.RO.Exchange
open ZK3.Campaign.Seeded.Online Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

structure Call where
  pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24
  slices : f5w24_verify.CanonicalPublicSlices
  proof : Slice U8

variable (H : MultiRho3.Hash) (c : Call)

def actual := f5w24_one_tx.verify_unobserved_with_slices sha c.pub (some c.slices) c.proof ()
def program := Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
  c.pub (some c.slices) c.proof ()
def plan := Observed.verify_unobserved_with_slices c.pub (some c.slices) c.proof ()
def keys := callsOf (plan c) (block ∘ H)

theorem hostCalls (spec : SHA (block ∘ H)) (live : actual c ≠ .div) (ks : List Bytes) :
    (∃ ps, Executes (program c) ps (actual c) ∧ ps.map keyBytes = ks) ↔ keys H c = ks := by
  rw [operational _ _ spec,program,obs_verify_unobserved_with_slices,
    Observed.back_verify_unobserved_with_slices]
  exact ⟨fun h => h.2.2, fun h => ⟨rfl,live,h⟩⟩

def events (ks : List Bytes) : Trace := ks.reverse.map fun k => (k,H k)

theorem logEq (ks : List Bytes) : Refine.history (block ∘ H) ks = events H ks := by
  unfold Refine.history events
  apply List.map_congr_left
  intro k _
  exact Prod.ext rfl (roundtrip (H k))

theorem online (spec : SHA (block ∘ H)) (live : actual c ≠ .div)
    (z : Trace) (hz : Consistent (block ∘ H) z) :
    byteRun (onlineUser (plan c) z.length) (keys H c).length z
      (answersFor (block ∘ H) (keys H c)) = events H (keys H c) ++ z := by
  rw [← logEq]
  exact (verifier_history _ spec c.pub (some c.slices) c.proof () z hz _ live rfl).2

theorem extend (ks : List Bytes) (z : Trace) (hz : Consistent (block ∘ H) z) :
    Consistent (block ∘ H) (events H ks ++ z) := by
  rw [← logEq]
  unfold Refine.history
  induction ks.reverse with
  | nil => exact hz
  | cons k xs ih => exact consistent_cons _ _ ih k

def replayList : List Call → Trace → Trace
  | [], z => z
  | x::xs, z => replayList xs (byteRun (onlineUser (plan x) z.length) (keys H x).length z
      (answersFor (block ∘ H) (keys H x)))

theorem ordered (spec : SHA (block ∘ H)) (cs : List Call) (live : ∀ x ∈ cs, actual x ≠ .div)
    (z : Trace) (hz : Consistent (block ∘ H) z) :
    replayList H cs z = events H (cs.flatMap (keys H)) ++ z := by
  induction cs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [replayList,online H x spec (live x (by simp)) z hz,
      ih (fun y m => live y (by simp [m])) _ (extend H _ _ hz)]
    simp [events]

variable {I V E Q : Type} {n r : ℕ} (input : I → InputPair) (other : Retry5.Output → Wire.Result)
    (extra : MultiRho3.Hash → I → Digest → List Bytes)

theorem consistent (t : Client I V n r) (seeds : Fin n → Digest)
    (tr : Trace) (qs : List I) (full : Trace) (h : tr.Sublist full)
    (hf : Consistent (block ∘ H) full) (x : Recorded I V)
    (mem : x ∈ (logged input other extra H t seeds tr qs full h).support) :
    Consistent (block ∘ H) x.full := by
  induction t generalizing tr qs full with
  | done v =>
    rw [logged,PMF.support_map] at mem
    obtain ⟨_,_,rfl⟩ := mem
    exact hf
  | ask k contn ih =>
    rw [logged] at mem
    exact ih _ _ _ _ _ _ (extend H [k] full hf) mem
  | pay j contn ih =>
    rw [logged] at mem
    have more := extend H (extra H j (seeds 0)).reverse full hf
    simp only [events,List.reverse_reverse] at more
    exact ih _ _ _ _ _ _ more mem

variable (execution : Trace × List I × V → List E) (queries : E → List Q) (invoke : Q → Call)

def calls (x : Recorded I V) := ((execution x.out).flatMap queries).map invoke

def attach (x : Recorded I V) : Recorded I V :=
  ⟨x.out,events H ((calls execution queries invoke x).flatMap (keys H)) ++ x.full,
    x.asks.trans (List.sublist_append_right _ _)⟩

theorem marginal (t : Client I V n r) (seeds : Fin n → Digest) :
    ((logged input other extra H t seeds [] [] [] (.refl [])).map
      (attach H execution queries invoke)).map Recorded.out =
    play input other H (SimSound3.record t [] []) seeds := by
  rw [PMF.map_comp]
  exact erase _ _ _ _ _ _ _ _ _ _

theorem settlement (spec : SHA (block ∘ H)) (t : Client I V n r) (seeds : Fin n → Digest)
    (x : Recorded I V) (mem : x ∈ (logged input other extra H t seeds [] [] [] (.refl [])).support)
    (live : ∀ a ∈ calls execution queries invoke x, actual a ≠ .div) :
    let y := attach H execution queries invoke x
    y.out.1.Sublist y.full ∧
    replayList H (calls execution queries invoke x) x.full = y.full ∧
    ∀ a ∈ calls execution queries invoke x, ∃ ps,
      Executes (program a) ps (actual a) ∧ ps.map keyBytes = keys H a := by
  intro y
  exact ⟨y.asks,ordered H spec _ live _ (consistent H input other extra t seeds [] [] []
    (.refl []) (by intro k d e; cases e) x mem),
    fun a h => (hostCalls H a spec (live a h) _).mpr rfl⟩

#print axioms hostCalls
#print axioms online
#print axioms ordered
#print axioms consistent
#print axioms marginal
#print axioms settlement
end V2.Coupling.Settlement
