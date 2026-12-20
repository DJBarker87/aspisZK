import E2EHarvestReplay

/-! Search logged permutation calls for a compression collision. The inverse
input layout is total. The search never invokes the permutation. -/
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation AspisE2E.MerkleForest
open AspisV8R19.MemoizedProgramLaw
attribute [local irreducible] R0P.poseidonPermutation

def unpack (x : State) : Pair :=
  (fun i => x ⟨i.val, by omega⟩, fun i =>
    if i.val = 7 then x 15 + (1051521018 : M31) else x ⟨i.val+8, by omega⟩)

theorem unpack_block (p : Pair) : unpack (block p.1 p.2) = p := by
  apply Prod.ext
  · funext i
    simp only [unpack, block, i.isLt, dite_true]
  · funext i
    by_cases h : i.val = 7
    · have eq : i = 7 := Fin.ext h
      subst i
      change block p.1 p.2 15 + (1051521018 : M31) = p.2 7
      exact sub_add_cancel _ _
    · simp only [unpack, ite_eq_right h, block, dite_eq_right (by omega : ¬ i.val+8 < 8),
        ite_eq_right (by omega : i.val+8 ≠ 15)]
      exact congrArg p.2 (Fin.ext (by simp))

theorem block_unpack (x : State) : block (unpack x).1 (unpack x).2 = x := by
  funext i
  unfold block
  split
  · rfl
  next hi =>
    split
    next he =>
      have eq : i = 15 := Fin.ext he
      subst i
      exact add_sub_cancel_right _ _
    next he =>
      simp only [unpack, ite_eq_right (by omega : i.val-8 ≠ 7)]
      exact congrArg x (Fin.ext (by simp; omega))

abbrev Row := State × State

def equalImage (x y : Row) : Bool :=
  decide (x.1 ≠ y.1 ∧ digestOf x.2 = digestOf y.2)

def search (a : Log) : Log → Option (Row × Row)
  | [] => none
  | x :: xs =>
    match a.find? (equalImage x) with
    | some y => some (x,y)
    | none => search a xs

theorem search_sound (a b : Log) (x y : Row) (hit : search a b = some (x,y)) :
    x ∈ b ∧ y ∈ a ∧ equalImage x y = true := by
  induction b with
  | nil => cases hit
  | cons z zs ih =>
    rw [search] at hit
    split at hit
    next w found =>
      cases hit
      exact ⟨List.mem_cons_self, List.mem_of_find?_eq_some found, List.find?_some found⟩
    next =>
      obtain ⟨mem, rest⟩ := ih hit
      exact ⟨List.mem_cons_of_mem _ mem, rest⟩

theorem search_complete (a b : Log) (x y : Row)
    (hx : x ∈ b) (hy : y ∈ a) (ok : equalImage x y = true) :
    ∃ u v, search a b = some (u,v) := by
  induction b with
  | nil => cases hx
  | cons z zs ih =>
    rw [search]
    split
    next w _ => exact ⟨z,w,rfl⟩
    next miss =>
      rcases List.mem_cons.mp hx with rfl | mem
      · have no := List.find?_eq_none.mp miss y hy
        simp [ok] at no
      · exact ih mem

def recover (a : Log) : Option (Pair × Pair) :=
  (search a a).map fun xy => (unpack xy.1.1, unpack xy.2.1)

def ValidLog (a : Log) := ∀ x ∈ a, x.2 = R0P.poseidonPermutation x.1

theorem valid_eval {X : Type} (p : Prog X) :
    ValidLog (eval R0P.poseidonPermutation p).1 := by
  induction p with
  | done => intro x hx; cases hx
  | ask i k ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · rfl
    · exact ih _ x mem

def Collision (p q : Pair) : Prop :=
  p ≠ q ∧ nodeCompress p.1 p.2 = nodeCompress q.1 q.2

theorem decoded (x : Row) (valid : x.2 = R0P.poseidonPermutation x.1) :
    nodeCompress (unpack x.1).1 (unpack x.1).2 = digestOf x.2 := by
  change digestOf (R0P.poseidonPermutation (block (unpack x.1).1 (unpack x.1).2)) = _
  rw [block_unpack, valid]

theorem recover_sound (a : Log) (valid : ValidLog a) {p q : Pair}
    (hit : recover a = some (p,q)) : Collision p q := by
  obtain ⟨⟨x,y⟩, found, eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  obtain ⟨hx, hy, ok⟩ := search_sound _ _ _ _ found
  unfold equalImage at ok
  obtain ⟨ne,same⟩ := of_decide_eq_true ok
  refine ⟨fun h => ne ?_, ?_⟩
  · rw [← block_unpack x.1, h, block_unpack]
  · exact (decoded x (valid x hx)).trans (same.trans (decoded y (valid y hy)).symm)

theorem recover_complete (a : Log) (p q : Pair) (hp : Seen a p) (hq : Seen a q)
    (bad : Collision p q) : ∃ u v, recover a = some (u,v) := by
  have ne : block p.1 p.2 ≠ block q.1 q.2 := by
    intro eq
    exact bad.1 ((unpack_block p).symm.trans ((congrArg unpack eq).trans (unpack_block q)))
  obtain ⟨x,y,found⟩ := search_complete a a _ _ hp hq (decide_eq_true ⟨ne, bad.2⟩)
  exact ⟨unpack x.1, unpack y.1, by rw [recover, found]; rfl⟩

/-- Make each oracle reply available to the finder at the actual call site. -/
def record {X : Type} : Prog X → Prog (Log × X)
  | .done v => .done ([],v)
  | .ask i k => .ask i fun answer =>
    AspisV8R19.OracleProgramOps.bind (record (k answer)) fun out =>
      .done ((i,answer) :: out.1, out.2)

theorem record_exact {X : Type} (f : State → State) (p : Prog X) :
    eval f (record p) = ((eval f p).1, eval f p) := by
  induction p with
  | done => rfl
  | ask i k ih =>
    simp only [record, eval, AspisV8R19.OracleProgramOps.eval_bind, ih, List.append_nil]

def finder {X : Type} (p : Prog X) : Prog (Option (Pair × Pair)) :=
  AspisV8R19.OracleProgramOps.bind (record p) fun out => .done (recover out.1)

theorem finder_exact {X : Type} (f : State → State) (p : Prog X) :
    eval f (finder p) = ((eval f p).1, recover (eval f p).1) := by
  rw [finder, AspisV8R19.OracleProgramOps.eval_bind, record_exact]
  simp only [eval, List.append_nil]

#print axioms finder_exact
#print axioms recover_sound
#print axioms recover_complete
end AspisE2E.HarvestCache
