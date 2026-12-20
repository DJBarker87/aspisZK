import E2EHarvestCache

/-! Recompute the seven upper nodes using recorded lane roots. -/
set_option autoImplicit false
namespace AspisE2E.HarvestCache
open AspisE2E.UtxoConservation AspisE2E.MerkleForest
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] R0P.poseidonPermutation

def parallelJoin (p q : Prog Tree) : Prog Tree :=
  bind p fun l => bind q fun r => join l r

def Builds (a : Log) (p : Prog Tree) (t : Tree) (n : Nat) : Prop :=
  (run p).1.length = n ∧ (run p).2 = t ∧ Covered (a ++ (run p).1) t

theorem builds_join {a : Log} {p q : Prog Tree} {l r : Tree} {m n : Nat}
    (left : Builds a p l m) (right : Builds a q r n) :
    Builds a (parallelJoin p q) (combine l r) (m+n+1) := by
  unfold Builds run at *
  obtain ⟨lp, ep, cp⟩ := left
  obtain ⟨lq, eq, cq⟩ := right
  rw [parallelJoin, eval_bind]
  dsimp only
  rw [eval_bind]
  dsimp only
  rw [ep, eq, join_spec, List.length_append, List.length_append, lp, lq, join_count]
  refine ⟨by omega, rfl, ?_⟩
  rw [← List.append_assoc, ← List.append_assoc]
  have cl := extend (b := (a ++ (run p).1) ++ (run q).1)
    (fun _ h => List.mem_append.mpr (Or.inl h)) l cp
  have cr := extend (b := (a ++ (run p).1) ++ (run q).1)
    (fun _ h => by
      rcases List.mem_append.mp h with u | v
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl u)))
      · exact List.mem_append.mpr (Or.inr v)) r cq
  have done := finish _ _ _ cl cr
  unfold run at done
  rw [join_spec] at done
  exact done

abbrev Lanes := Fin 8 → Tree

def upper (t : Lanes) : Prog Tree :=
  let v := fun i => Program.done (I := State) (A := State) (t i)
  parallelJoin (parallelJoin (parallelJoin (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)) (parallelJoin (v ⟨2, by decide⟩) (v ⟨3, by decide⟩)))
    (parallelJoin (parallelJoin (v ⟨4, by decide⟩) (v ⟨5, by decide⟩)) (parallelJoin (v ⟨6, by decide⟩) (v ⟨7, by decide⟩)))

def topTree (t : Lanes) : Tree :=
  combine (combine (combine (t ⟨0, by decide⟩) (t ⟨1, by decide⟩)) (combine (t ⟨2, by decide⟩) (t ⟨3, by decide⟩)))
    (combine (combine (t ⟨4, by decide⟩) (t ⟨5, by decide⟩)) (combine (t ⟨6, by decide⟩) (t ⟨7, by decide⟩)))

theorem upper_builds (a : Log) (t : Lanes) (valid : ∀ i, Covered a (t i)) :
    Builds a (upper t) (topTree t) 7 := by
  have lane (i : Fin 8) : Builds a (.done (t i)) (t i) 0 :=
    ⟨rfl, rfl, by simpa only [run, eval, List.append_nil] using valid i⟩
  exact builds_join (builds_join (builds_join (lane ⟨0, by decide⟩) (lane ⟨1, by decide⟩)) (builds_join (lane ⟨2, by decide⟩) (lane ⟨3, by decide⟩)))
    (builds_join (builds_join (lane ⟨4, by decide⟩) (lane ⟨5, by decide⟩)) (builds_join (lane ⟨6, by decide⟩) (lane ⟨7, by decide⟩)))

def inputsWith (c : DigestM31 → DigestM31 → DigestM31) (r : Fin 8 → DigestM31) : List Pair :=
  let l0 := c (r ⟨0, by decide⟩) (r ⟨1, by decide⟩)
  let l1 := c (r ⟨2, by decide⟩) (r ⟨3, by decide⟩)
  let l2 := c (r ⟨4, by decide⟩) (r ⟨5, by decide⟩)
  let l3 := c (r ⟨6, by decide⟩) (r ⟨7, by decide⟩)
  let m0 := c l0 l1
  let m1 := c l2 l3
  let superPairs :=
    [(zeroDigest, zeroDigest),
     (m0, m1), (l0, l1), (l2, l3),
     (r 0, r 1),
     (r 2, r 3),
     (r 4, r 5),
     (r 6, r 7)]
  superPairs

abbrev upperInputs := inputsWith nodeCompress

attribute [local irreducible] nodeCompress
theorem expand_join (a : Log) (l r : Tree) :
    Covered a (combine l r) ↔ Seen a (root l, root r) ∧ Covered a l ∧ Covered a r :=
  by rw [combine, Covered]

theorem expand_root (l r : Tree) : root (combine l r) = nodeCompress (root l) (root r) := rfl

theorem seen8 {X : Type} (P : X → Prop) (a b c d e f g h : X)
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e)
    (hf : P f) (hg : P g) (hh : P h) :
    ∀ x ∈ [a,b,c,d,e,f,g,h], P x := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,fun _ => True.intro⟩

theorem symbolic_top (C : Tree → Prop) (P : Pair → Prop)
    (c : DigestM31 → DigestM31 → DigestM31)
    (observe : ∀ l r, C (combine l r) ↔ P (root l,root r) ∧ C l ∧ C r)
    (hash : ∀ l r, root (combine l r) = c (root l) (root r))
    (t : Lanes) (h : C (topTree t)) (z : P (zeroDigest,zeroDigest)) :
    ∀ p ∈ inputsWith c (fun i => root (t i)), P p := by
  unfold topTree at h
  have ha := (observe _ _).mp h
  have hb := (observe _ _).mp ha.2.1
  have hc := (observe _ _).mp ha.2.2
  have hd := (observe _ _).mp hb.2.1
  have he := (observe _ _).mp hb.2.2
  have hf := (observe _ _).mp hc.2.1
  have hg := (observe _ _).mp hc.2.2
  have p := ha.1
  have q := hb.1
  have r := hc.1
  simp only [hash] at p q r
  have list := seen8 P _ _ _ _ _ _ _ _ z p q r hd.1 he.1 hf.1 hg.1
  exact list

theorem upper_seen (a : Log) (t : Lanes) (h : Covered a (topTree t))
    (z : Seen a (zeroDigest, zeroDigest)) :
    ∀ p ∈ upperInputs (fun i => root (t i)), Seen a p :=
  symbolic_top (Covered a) (Seen a) nodeCompress (expand_join a) expand_root t h z

theorem symbolic_root (c : DigestM31 → DigestM31 → DigestM31)
    (hash : ∀ l r, root (combine l r) = c (root l) (root r)) (t : Lanes) :
    root (topTree t) = forestSuperRoot c (fun i => root (t i)) := by
  simp only [topTree, hash]
  rfl

abbrev History := Fin 8 → List DigestM31
def Valid (a : Log) (t : Lanes) (xs : History) : Prop :=
  Seen a (zeroDigest, zeroDigest) ∧
  (∀ i, t i = spec 20 0 (xs i)) ∧ (∀ i, Covered a (t i))

attribute [local irreducible] subtreeAt spec upper subtreeCompressPairs

theorem snapshot (a : Log) (t : Lanes) (xs : History) (valid : Valid a t xs) :
    let v := run (upper t)
    v.1.length = 7 ∧ root v.2 = forestGlobalRoot nodeCompress emptyLeaf xs ∧
    ∀ p ∈ forestCompressPairs xs, Seen (a ++ v.1) p := by
  obtain ⟨z, same, covered⟩ := valid
  obtain ⟨count, result, full⟩ := upper_builds a t covered
  have roots : (fun i => root (t i)) =
      (fun i => subtreeAt nodeCompress emptyLeaf 20 0 (xs i)) := by
    funext i
    rw [same i, root_spec]
  dsimp only
  refine ⟨count, ?_, ?_⟩
  · rw [result, forestGlobalRoot, ← roots]
    exact symbolic_root _ expand_root t
  · intro p hp
    change p ∈ upperInputs (fun i => subtreeAt nodeCompress emptyLeaf 20 0 (xs i)) ++
      (List.finRange 8).flatMap (fun i => subtreeCompressPairs 20 0 (xs i)) at hp
    rcases List.mem_append.mp hp with top | lower
    · rw [← roots] at top
      exact upper_seen _ _ full (List.mem_append.mpr (Or.inl z)) p top
    · obtain ⟨i, _, hit⟩ := List.mem_flatMap.mp lower
      have lane := covered i
      rw [same i] at lane
      exact List.mem_append.mpr (Or.inl (covers_inputs _ _ _ _ lane p hit))

theorem initial :
    let v := run (start 20)
    v.1.length = 21 ∧ Valid v.1 (fun _ => v.2) (fun _ => []) :=
  ⟨start_cost _ _, (start_covered _).2, fun _ => start_spec _ _, fun _ => (start_covered _).1⟩

def advance (t : Lanes) (i : Fin 8) (n : Nat) (x : DigestM31) :=
  insert n x 20 0 (t i)

def replaceLane {X : Type} (t : Fin 8 → X) (i : Fin 8) (x : X) : Fin 8 → X :=
  fun j => if j = i then x else t j

theorem advance_valid (a : Log) (t : Lanes) (xs : History) (valid : Valid a t xs)
    (i : Fin 8) (x : DigestM31) (space : (xs i).length < 2^20) :
    let v := run (advance t i (xs i).length x)
    v.1.length ≤ 20 ∧ Valid (a ++ v.1) (replaceLane t i v.2)
      (replaceLane xs i (xs i ++ [x])) := by
  obtain ⟨z, same, covered⟩ := valid
  obtain ⟨cost, eq, cov, _⟩ := update_lane 20 a (t i) (xs i) x (same i) (covered i) space
  refine ⟨cost, List.mem_append.mpr (Or.inl z), ?_, ?_⟩
  · intro j
    unfold replaceLane
    split
    · exact eq
    · exact same j
  · intro j
    unfold replaceLane
    split
    · exact cov
    · exact extend (fun _ h => List.mem_append.mpr (Or.inl h)) _ (covered j)

#print axioms snapshot
#print axioms initial
#print axioms advance_valid
end AspisE2E.HarvestCache
