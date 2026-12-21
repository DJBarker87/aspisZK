import model4.ReductionWork

noncomputable section
namespace V2Model.Work
open V2.Redirect V2.Redirect2 V2.Campaign V2.Sound.IOP V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Evaluate the two width-24 blocks once each, sharing the state across
all ten output coordinates. Each evaluation costs one permutation. -/
private def serial (x : Input20) : Payment.Digest × ℕ :=
  let a := ((blockState initial25 (first x) 11, 1) : StateM × ℕ)
  let b := ((blockState a.1 (second x) 11, 1) : StateM × ℕ)
  (fun i => b.1 i.val, a.2 + b.2)

private def testPair (x y : Input20) : Option NullifierPair × ℕ :=
  let a := serial x
  let b := serial y
  (if x ≠ y ∧ a.1 = b.1 then some ⟨x,y⟩ else none, a.2 + b.2)

private def search {α β : Type} (f : α → Option β × ℕ) : List α → Option β × ℕ
  | [] => (none,0)
  | i::is =>
    let a := f i
    match a.1 with
    | some _ => a
    | none =>
      let b := search f is
      (b.1,a.2 + b.2)

private theorem searchValue {α β : Type} (f : α → Option β × ℕ) (xs : List α) :
    (search f xs).1 = xs.findSome? (fun i => (f i).1) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [search,List.findSome?_cons]
    cases hi : (f i).1 <;> simp [hi,ih]

private theorem searchCost {α β : Type} (f : α → Option β × ℕ) (xs : List α)
    (c : ℕ) (cap : ∀ i, (f i).2 ≤ c) : (search f xs).2 ≤ xs.length * c := by
  induction xs with
  | nil => simp [search]
  | cons i xs ih =>
    rw [search,List.length_cons, Nat.succ_mul]
    have := cap i
    cases (f i).1 <;> simp only <;> omega

variable {h m k : ℕ} (d : Schedule h m) (x : Keys h) (a : Answers k)

private def candidate (i : Fin k) : Option NullifierPair × ℕ :=
  match a i with
  | none => (none,0)
  | some y => search (fun j => testPair y (input d x j)) (List.finRange m)

private def fallback : DupClaim → Option NullifierPair × ℕ
  | none => (none,0)
  | some (n₁,s₁,n₂,s₂) => testPair (joinInput s₁ n₁.salt) (joinInput s₂ n₂.salt)

def comparisons (claim : DupClaim) :=
  let z := search (candidate d x a) (List.finRange k)
  match z.1 with
  | some _ => z
  | none => ((fallback claim).1,z.2 + (fallback claim).2)

theorem comparisonCost (claim : DupClaim) :
    (comparisons d x a claim).2 ≤ 4*k*m + 4 := by
  have each (i) : (candidate d x a i).2 ≤ m * 4 := by
    unfold candidate
    cases a i with
    | none => exact Nat.zero_le _
    | some y =>
      simpa using searchCost (fun j => testPair y (input d x j)) (List.finRange m) 4
        (fun _ => le_rfl)
  have top := searchCost (candidate d x a) (List.finRange k) _ each
  rw [List.length_finRange, show k*(m*4) = 4*k*m by ring] at top
  have last : (fallback claim).2 ≤ 4 := by
    cases claim with
    | none => exact Nat.zero_le _
    | some t => obtain ⟨_,_,_,_⟩ := t; exact le_rfl
  unfold comparisons
  dsimp only
  split
  · exact top.trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add top last

/-- The inputs to this calculation are already materialised. The bound
excludes publication, extraction, claim generation and the game's final test. -/
theorem comparisonResult {I V : Type} {n r : ℕ} (build : Public h m → Live.Plan I V n r k)
    (claim : View I → DupClaim) (sw : Live.Tape n r) :
    let b := build (publish d x)
    (comparisons d x (Live.algorithm build (publish d x) sw)
      (claim (Live.seen b.family b.client sw))).1 = Live.nfReduction d build claim (x,sw) := by
  intro b
  have row (i : Fin k) :
      (candidate d x (Live.algorithm build (publish d x) sw) i).1 =
      match Live.algorithm build (publish d x) sw i with
      | some y => (List.finRange m).findSome? fun j =>
        if y ≠ input d x j ∧ nf y = nf (input d x j) then some (NullifierPair.mk y (input d x j))
        else none
      | none => none := by
    unfold candidate
    cases Live.algorithm build (publish d x) sw i with
    | none => rfl
    | some y => exact searchValue (fun j => testPair y (input d x j)) (List.finRange m)
  unfold comparisons
  dsimp only
  have eq := searchValue (candidate d x (Live.algorithm build (publish d x) sw)) (List.finRange k)
  simp only [row] at eq
  have rhs : Live.nfReduction d build claim (x,sw) =
      match (search (candidate d x (Live.algorithm build (publish d x) sw)) (List.finRange k)).1 with
      | some z => some z
      | none => (fallback (claim (Live.seen b.family b.client sw))).1 := by
    rw [eq,Live.nfReduction]
    dsimp only
    split <;> rename_i hfound <;> erw [hfound]
    unfold b
    cases claim (Live.seen (build (publish d x)).family (build (publish d x)).client sw) with
    | none => rfl
    | some t => obtain ⟨_,_,_,_⟩ := t; rfl
  rw [rhs]
  cases hz : (search (candidate d x (Live.algorithm build (publish d x) sw)) (List.finRange k)).1 with
  | some z => exact hz
  | none => rfl

#print axioms comparisonCost
#print axioms comparisonResult
end V2Model.Work
