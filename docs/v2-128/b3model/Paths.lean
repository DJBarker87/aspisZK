import b3model.Bridge

noncomputable section
namespace V2Model.B3
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The fixed-width relation used for the row lemmas encodes a conjunction.
Here each of the 138 actual equations has its own index. -/
def Air (geo : Geometry M F G) (s : Statement) (a : Witness M) :=
  let v := ordered geo a
  (∀ i j, lanesB3 s v i j = 0) ∧
  ∀ i, enabledB3 s i = true → patternB3 v i (edgeB3 i).src = patternB3 v i (edgeB3 i).dst

theorem exactAir (geo : Geometry M F G) (s : Statement) (a : Witness M) :
    Air geo s a ↔ Valid (baseB3 s geo) a := by
  unfold Air Valid baseB3 differenceB3
  dsimp only
  constructor
  · rintro ⟨h,c⟩
    exact ⟨h,fun _ => ite_eq_left c⟩
  · rintro ⟨h,c⟩
    have e := c 0
    split at e
    · exact ⟨h,by assumption⟩
    · exact (one_ne_zero e).elim

abbrev nodeHash := modelPoseidon24Ops.nodeCompress
abbrev Path (d : ℕ) := Fin d → Bool × Digest24

theorem shift (o : Bool) (a : Digest24) (d : ℕ) (p : Path (d+1)) :
    fold o a (d+1) p = merklePathFold nodeHash (fold o a 1 (fun _ => p 0)) d
      (fun i => p i.succ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fold,merklePathFold]
    rw [ih]
    rfl

/-- A node collision with a computed child on each side. Both paths
start at a witnessed pair or an unused position. -/
def NodeCollision (left right : Option Child) :=
  ∃ d < 23, ∃ a b : Path d, ∃ x y : Digest24, ∃ side : Bool,
    let l := merklePathFold nodeHash (historical left) d a
    let r := merklePathFold nodeHash (historical right) d b
    l ≠ r ∧ merkleStep nodeHash l side x = merkleStep nodeHash r side y

theorem compare (left right : Option Child) {d : ℕ} (small : d ≤ 23)
    (a b : Path d) (dir : ∀ i, (a i).1 = (b i).1)
    (eq : merklePathFold nodeHash (historical left) d a =
          merklePathFold nodeHash (historical right) d b) :
    NodeCollision left right ∨ historical left = historical right := by
  induction d with
  | zero => exact .inr eq
  | succ d ih =>
    let l := fun i : Fin d => a i.castSucc
    let r := fun i : Fin d => b i.castSucc
    by_cases h : merklePathFold nodeHash (historical left) d l =
        merklePathFold nodeHash (historical right) d r
    · exact ih (by omega) l r (fun i => dir i.castSucc) h
    · left
      refine ⟨d,small,l,r,(a (Fin.last d)).2,(b (Fin.last d)).2,(b (Fin.last d)).1,h,?_⟩
      rw [merklePathFold,merklePathFold] at eq
      rw [dir] at eq
      exact eq

theorem atAnchor {p : PublicPayment24} {w : SpendWitnessB3} (h : Spend p w)
    (past : Option Child) (old : Path 23) (pos : ∀ i, (w.path i.succ).1 = (old i).1)
    (anchor : p.anchorRoot = merklePathFold nodeHash (historical past) 23 old) :
    NodeCollision (some (extracted h)) past ∨ PairLeafZeroPreimage (extracted h) ∨
    ∃ c, past = some c ∧ (PairLeafCR (extracted h,c) ∨
      (w.pair = c.pair ∧ ((w.path 0).1 = true → c.pair.secondOccupied = true) ∧
       c.pair.selectedCommitment (w.path 0).1 = inputCommitmentB3 modelPoseidon24Ops p w)) := by
  have eq := h.1.anchorEq.trans anchor
  rw [shift _ _ 23,pairLevel h] at eq
  exact (compare (some (extracted h)) past le_rfl (fun i => w.path i.succ) old pos eq).imp_right
    (identify h past)

/-- Campaign hypotheses for the fixed permutation. Evaluation costs two note
permutations and one pair permutation per witnessed child. -/
structure PairAssumptions {Ω : Type} {k : ℕ}
    (cr : FG.Runs Ω (Child × Child) k) (zero : FG.Runs Ω Child k)
    (collisionCurve zeroCurve : ℕ → ℝ) : Prop where
  collision : FG.CR cr PairLeafCR 6 collisionCurve
  preimage : FG.CR zero PairLeafZeroPreimage 3 zeroCurve

#print axioms exactAir
#print axioms shift
#print axioms compare
#print axioms atAnchor
end V2Model.B3
