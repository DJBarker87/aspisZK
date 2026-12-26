import Join
import Priv3.Priv.P16.SimOracle

noncomputable section
namespace V2.Coupling
open PMF Sound.RO Sound.RO.Exchange ZK3.Campaign.Seeded.Online ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

structure Recorded (I V : Type) where
  out : Trace × List I × V
  full : Trace
  asks : out.1.Sublist full

variable {I V : Type} {n r : ℕ} (input : I → InputPair) (other : Retry5.Output → Wire.Result)
  (extra : MultiRho3.Hash → I → Digest → List Bytes) (H : MultiRho3.Hash)

/-- Additional queries are supplied in log order. Both kinds of query use H. -/
def logged : {n r : ℕ} → Client I V n r → (Fin n → Digest) →
    (tr : Trace) → List I → (full : Trace) → tr.Sublist full → PMF (Recorded I V)
  | _,_,.done v,_,tr,qs,full,h => v.map fun x => ⟨(tr,qs,x),full,h⟩
  | _,_,.ask k contn,seeds,tr,qs,full,h =>
    logged (contn (H k)) seeds ((k,H k)::tr) qs ((k,H k)::full) (h.cons_cons _)
  | _,_,.pay j contn,seeds,tr,qs,full,h =>
    let p := input j
    let more := (extra H j (seeds 0)).map fun k => (k,H k)
    logged (contn (observe other (driver H p.pub p.trace (seeds 0)))) (Fin.tail seeds)
      tr (j::qs) (more ++ full) (h.trans (List.sublist_append_right _ _))

theorem erase (t : Client I V n r) (seeds : Fin n → Digest)
    (tr : Trace) (qs : List I) (full : Trace) (h : tr.Sublist full) :
    (logged input other extra H t seeds tr qs full h).map Recorded.out =
    play input other H (SimSound3.record t tr qs) seeds := by
  induction t generalizing tr qs full with
  | done v => rw [logged,SimSound3.record,play,PMF.map_comp]; rfl
  | ask k contn ih => rw [logged,SimSound3.record,play]; exact ih _ _ _ _ _ _
  | pay j contn ih => rw [logged,SimSound3.record,play]; exact ih _ _ _ _ _ _

#print axioms erase
end V2.Coupling
