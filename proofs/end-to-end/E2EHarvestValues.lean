import E2EHarvestOrder
import E2EHarvestReplay

set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.LeafTreeCore AspisE2E.PoolPoseidonBridge AspisE2E.UtxoConservation
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisE2E.HarvestOrder

def valueOf (ev : InsertedLeafEvent) : Fin 8 × DigestM31 :=
  (ev.lane, digest12ToM31 ev.pairLeaf)

def counts (xs : Raw) : Fin 8 → Nat := fun i => (xs i).length

def finishValues (t : Lanes) : Prog Lanes :=
  bind (upper t) fun _ => .done t

def valueStep (i : Fin 8) (n : Nat) (v : DigestM31) (t : Lanes)
    (next : Lanes → Prog Lanes) : Prog Lanes :=
  bind (upper t) fun _ => bind (advance t i n v) fun u => next (replaceLane t i u)

def fromValues (xs : List (Fin 8 × DigestM31)) : Prog Lanes :=
  bind (start 20) fun tree =>
    replayValues finishValues valueStep xs (fun _ => tree) (fun _ => 0)

theorem fromValues_exact (es : List InsertedLeafEvent) :
    fromValues (es.reverse.map valueOf) = replay es := by
  have update : ∀ x e, counts (push x e) = increment (counts x) (valueOf e).1 := by
    intro x e
    funext j
    by_cases hj : j = e.lane <;> simp [counts, push, replaceLane, increment, valueOf, hj]
  unfold fromValues replay
  apply congrArg (bind (start 20))
  funext tree
  exact replayValues_eq finishValues valueStep valueOf counts push update scan
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) es.reverse _ (fun _ => [])

#print axioms fromValues_exact
end AspisE2E.HarvestCache
