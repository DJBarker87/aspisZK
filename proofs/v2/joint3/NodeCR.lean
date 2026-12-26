import histext.Joint

/-!
# Atomic `NodeHashCR_24` reduction for `Comparison.node`

Replaces the composite 52-call `Comparison.node` collision predicate from `histext/Tree.lean`
with an atomic single-call Poseidon2-24 node-compression collision game `NodeHashCR_24`
(final check cost `2`: one `nodeHash` evaluation on each pair, plus `50` prior path-folding
calls recorded before the final check so the total stays `t + 52`).
-/

noncomputable section
namespace V2Model.B3.Joint3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.Funds.MerkleForest24
open V2Model.B3.Hist V2Model.B3.Together
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pair of two-child `nodeCompress` inputs. -/
abbrev NodePair := (Digest24 × Digest24) × (Digest24 × Digest24)

/-- Atomic single-call collision predicate for `modelPoseidon24Ops.nodeCompress`. -/
def NodeHashCR_24 (p : NodePair) : Prop :=
  p.1 ≠ p.2 ∧ nodeHash p.1.1 p.1.2 = nodeHash p.2.1 p.2.2

/-- Orient `(current, sibling)` according to `side` (`false` = left, `true` = right). -/
def stepInputs (l : Digest24) (side : Bool) (sib : Digest24) : Digest24 × Digest24 :=
  if side then (sib, l) else (l, sib)

theorem nodeHash_stepInputs (l : Digest24) (side : Bool) (sib : Digest24) :
    nodeHash (stepInputs l side sib).1 (stepInputs l side sib).2 =
      merkleStep nodeHash l side sib := by
  cases side <;> rfl

theorem stepInputs_ne_of_left_ne {l r x y : Digest24} (side : Bool) (hne : l ≠ r) :
    stepInputs l side x ≠ stepInputs r side y := by
  cases side <;> simp only [stepInputs, ↓reduceIte, Bool.false_eq_true, ne_eq, Prod.mk.injEq]
  · rintro ⟨h, _⟩; exact hne h
  · rintro ⟨_, h⟩; exact hne h

/-- Recursively walk two aligned Merkle paths from top to bottom and return the first
distinct input pair whose `nodeHash` outputs agree. -/
def findNodePair (left right : Digest24) : {d : ℕ} → B3.Path d → B3.Path d → Option NodePair
  | 0, _, _ => none
  | d + 1, a, b =>
    let loA : B3.Path d := fun i => a i.castSucc
    let loB : B3.Path d := fun i => b i.castSucc
    let l := merklePathFold nodeHash left d loA
    let r := merklePathFold nodeHash right d loB
    if l = r then
      findNodePair left right loA loB
    else
      let side := (b (Fin.last d)).1
      let x := (a (Fin.last d)).2
      let y := (b (Fin.last d)).2
      some (stepInputs l side x, stepInputs r side y)

theorem findNodePair_correct (left right : Digest24) {d : ℕ}
    (a b : B3.Path d) (dir : ∀ i, (a i).1 = (b i).1)
    (eq : merklePathFold nodeHash left d a = merklePathFold nodeHash right d b)
    (hne : left ≠ right) :
    ∃ p, findNodePair left right a b = some p ∧ NodeHashCR_24 p := by
  induction d with
  | zero => exact (hne eq).elim
  | succ d ih =>
    let loA : B3.Path d := fun i => a i.castSucc
    let loB : B3.Path d := fun i => b i.castSucc
    let l := merklePathFold nodeHash left d loA
    let r := merklePathFold nodeHash right d loB
    simp only [findNodePair]
    by_cases h : l = r
    · rw [ite_eq_left h]
      exact ih loA loB (fun i => dir i.castSucc) h
    · rw [ite_eq_right h]
      refine ⟨_, rfl, stepInputs_ne_of_left_ne (b (Fin.last d)).1 h, ?_⟩
      rw [nodeHash_stepInputs, nodeHash_stepInputs]
      rw [merklePathFold, merklePathFold] at eq
      rw [dir] at eq
      exact eq

/-- Extract an atomic `NodeHashCR_24` pair from a `Comparison`. -/
def extractNodePair (a : Comparison) : Option NodePair :=
  findNodePair a.current.pair.hash (historical a.earlier) a.submitted a.stored

theorem extractNodePair_correct {a : Comparison} (h : a.node) :
    ∃ p, extractNodePair a = some p ∧ NodeHashCR_24 p :=
  findNodePair_correct a.current.pair.hash (historical a.earlier) a.submitted a.stored
    h.1 h.2.1 h.2.2

/-- Compose `Hist.nodes` with `extractNodePair` to emit an atomic `NodePair` directly. -/
def nodePairs (xs : List Action) : Option NodePair :=
  (nodes xs).bind extractNodePair

theorem nodePairs_of_node {xs : List Action} (h : success nodes Comparison.node xs) :
    success nodePairs NodeHashCR_24 xs := by
  obtain ⟨a, ha, hnode⟩ := h
  obtain ⟨p, hp, hcr⟩ := extractNodePair_correct hnode
  exact ⟨p, by simp only [nodePairs, ha, Option.bind_some, hp], hcr⟩

/-- Linear history cost using `cappedWork level` across all three history searches:
`50 + 2 = 52` calls for `NodeHashCR_24`, `6` calls for `PairLeafCR`, and `3` calls
for `PairLeafZeroPreimage`. -/
def treeCostLinear (level t : ℕ) : ℝ :=
  cappedWork level (t + 52) + (cappedWork level (t + 6) + cappedWork level (t + 3))

/-- Reduced tree bound using atomic `NodeHashCR_24` (check cost `2`, with `50` prior
path-folding calls charged into the auxiliary budget so `Q + u + 50 + 2 = Q + u + 52`). -/
theorem treeBoundNode {Ω : Type} {k Q u : ℕ} (level : ℕ) (μ : PMF Ω) (xs : Ω → List Action)
    (nodeRun : Runs Ω NodePair k) (pairRun : Runs Ω (Child × Child) k)
    (zeroRun : Runs Ω Child k)
    (nodeCR : CR nodeRun NodeHashCR_24 2 (cappedWork level))
    (pairCR : PairAssumptions pairRun zeroRun (cappedWork level) (cappedWork level))
    (branches : Costed nodeRun μ (nodePairs ∘ xs) Q (u + 50))
    (occupied : Costed pairRun μ (pairs ∘ xs) Q u)
    (vacant : Costed zeroRun μ (zeros ∘ xs) Q u) :
    mass μ (breaks ∘ xs) ≤ treeCostLinear level (Q + u) := by
  have hnode : mass μ (success (nodes ∘ xs) Comparison.node) ≤ cappedWork level (Q + u + 52) := by
    have h1 := yes_pure_decide_le μ (success (nodes ∘ xs) Comparison.node)
      (success (nodePairs ∘ xs) NodeHashCR_24) (fun _ h => nodePairs_of_node h)
    have h2 := budget nodeCR branches
    rw [show Q + (u + 50) + 2 = Q + u + 52 by omega] at h2
    exact h1.trans h2
  exact (union μ (success (nodes ∘ xs) Comparison.node) _).trans
    (add_le_add hnode
      ((union μ (success (pairs ∘ xs) PairLeafCR) (success (zeros ∘ xs) PairLeafZeroPreimage)).trans
        (add_le_add (budget pairCR.collision occupied) (budget pairCR.preimage vacant))))

#print axioms findNodePair_correct
#print axioms extractNodePair_correct
#print axioms nodePairs_of_node
#print axioms treeBoundNode
end V2Model.B3.Joint3
