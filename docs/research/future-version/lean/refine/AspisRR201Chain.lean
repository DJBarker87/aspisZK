import AspisRR200Chain

/-! Round 201, item 1 (generic part): the chain of round 200 with the two views of a
stage visible to the state update, and the same chain without the freshness
indicator.

Round 200's `lazyF` lets the update `upd y z root` see only the result of the program
stage and the root of the tree. The real `N`-call run needs the whole log of the run so
far in its final score, so here the update receives the view of the program stage and
the view of the tree stage.

* `lazyH bad` (indicator kept, a non-fresh tree stage is given the value `bad`) and
  `sampH bad` (tree cells drawn independently): `chain_lawH` is round 200's `chain_law`
  with the richer update and the value `bad` (round 200 is `bad = 0`), same proof.
* `lazyG` is the chain with NO indicator: the tree stage keeps every branch. It is the
  form in which a real run is stated.
* `lazyG_le_split`: for a final score at most 1, the chain without indicator is at most
  the fresh chain (`bad = 0`) plus the chain whose final score is 0 and whose non-fresh
  stage has the value 1, which is the mass of 'some tree stage is not fresh'.
No program, address function, update or score is restricted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round201
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {Y Z : Type}

def lazyH (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → Table Bytes State → (Y → Table Bytes State → ℚ) → ℚ
  | 0, y, cur, fin => fin y cur
  | k + 1, y, cur, fin =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      lazyMean (program (addr y m.2) T) u (fun l =>
        if PartialFresh installed u l.1 then
          lazyH T installed bad mid addr upd k (upd y m l) (Round167.cacheWrites l.1 u) fin
        else bad))

def lazyG (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → Table Bytes State → (Y → Table Bytes State → ℚ) → ℚ
  | 0, y, cur, fin => fin y cur
  | k + 1, y, cur, fin =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      lazyMean (program (addr y m.2) T) u (fun l =>
        lazyG T mid addr upd k (upd y m l) (Round167.cacheWrites l.1 u) fin))

def sampH (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) :
    Nat → Y → Table Bytes State → (Y → Table Bytes State → ℚ) → ℚ
  | 0, y, cur, fin => fin y cur
  | k + 1, y, cur, fin =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      mean (fun s : PartialTree.Samples (addr y m.2) installed T =>
        let l := (PartialTree.log (addr y m.2) installed T s,
          PartialTree.root (addr y m.2) installed T s)
        if PartialFresh installed u l.1 then
          sampH T installed bad mid addr upd k (upd y m l) (Round167.cacheWrites l.1 u) fin
        else bad))

/-- Round 179's one-tree law with the value `bad` on the non-fresh branch. -/
theorem tree_at_cache_bad (a : Nat → Bytes) (tree : Round176.HashTree)
    (installed current : Table Bytes State) (bad : ℚ)
    (extension : Round178.Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (score : View Bytes State State → ℚ) :
    lazyMean (program a tree) current (fun v =>
      if PartialFresh installed current v.1 then score v else bad) =
    mean (fun s : PartialTree.Samples a installed tree =>
      let v := (PartialTree.log a installed tree s,PartialTree.root a installed tree s)
      if PartialFresh installed current v.1 then score v else bad) := by
  have e1 : (fun v : View Bytes State State =>
      if PartialFresh installed current v.1 then score v else bad) =
      fun v => (if PartialFresh installed current v.1 then score v - bad else 0) + bad := by
    funext v
    by_cases fr : PartialFresh installed current v.1
    · simp only [if_pos fr]; ring
    · simp only [if_neg fr]; ring
  rw [e1, FS.lazyMean_add, FS.lazyMean_const,
    tree_at_cache a tree installed current extension noParents (fun v => score v - bad)]
  have hc : (mean fun _ : PartialTree.Samples a installed tree => bad) = bad := mean_const bad
  have h2 : ∀ g : PartialTree.Samples a installed tree → ℚ,
      mean g + bad = mean (fun s => g s + bad) := by
    intro g
    have := mean_add g (fun _ => bad)
    simp only [hc] at this
    exact this.symm
  rw [h2]
  apply mean_congr
  intro s
  by_cases fr : PartialFresh installed current (PartialTree.log a installed tree s)
  · simp only [if_pos fr]; ring
  · simp only [if_neg fr]; ring

theorem chain_lawH (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State) (fin : Y → Table Bytes State → ℚ),
      Round178.Extends installed cur →
      lazyH T installed bad mid addr upd k y cur fin = sampH T installed bad mid addr upd k y cur fin := by
  induction k with
  | zero => intro y cur fin _; rfl
  | succ k ih =>
    intro y cur fin ext
    simp only [lazyH, sampH]
    apply Round102.lazyMean_eval_congr
    intro H
    have extu := extends_reads installed cur _ ext (Round172.eval_read_log (mid y) cur H)
    have pw : (fun l : View Bytes State State =>
        if PartialFresh installed (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1 then
          lazyH T installed bad mid addr upd k (upd y (eval (complete cur H) (mid y)) l)
            (Round167.cacheWrites l.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin
        else bad) =
      (fun l : View Bytes State State =>
        if PartialFresh installed (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1 then
          sampH T installed bad mid addr upd k (upd y (eval (complete cur H) (mid y)) l)
            (Round167.cacheWrites l.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin
        else bad) := by
      funext l
      by_cases fr : PartialFresh installed
          (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1
      · simp only [if_pos fr]
        exact ih _ _ fin (extends_partial installed _ _ extu fr)
      · simp only [if_neg fr]
    rw [pw]
    exact tree_at_cache_bad (addr y (eval (complete cur H) (mid y)).2) T installed _ bad extu noParents
      (fun v => sampH T installed bad mid addr upd k (upd y (eval (complete cur H) (mid y)) v)
        (Round167.cacheWrites v.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin)

theorem lazyG_le_one (T : Round176.HashTree)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State) (fin : Y → Table Bytes State → ℚ),
      (∀ y c, fin y c ≤ 1) → lazyG T mid addr upd k y cur fin ≤ 1 := by
  induction k with
  | zero => intro y cur fin h; exact h y cur
  | succ k ih =>
    intro y cur fin h
    simp only [lazyG]
    calc _ ≤ lazyMean (mid y) cur (fun _ => (1 : ℚ)) := by
          apply FS.lazyMean_mono
          intro m
          calc _ ≤ lazyMean (program (addr y m.2) T) (Round167.cacheWrites m.1 cur) (fun _ => (1 : ℚ)) := by
                apply FS.lazyMean_mono
                intro l
                exact ih _ _ fin h
            _ = 1 := FS.lazyMean_const _ _ _
      _ = 1 := FS.lazyMean_const _ _ _

/-- The chain without indicator is at most the fresh chain plus the mass of a non-fresh
tree stage. -/
theorem lazyG_le_split (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State) (fin : Y → Table Bytes State → ℚ),
      (∀ y c, fin y c ≤ 1) →
      lazyG T mid addr upd k y cur fin ≤
        lazyH T installed 0 mid addr upd k y cur fin +
        lazyH T installed 1 mid addr upd k y cur (fun _ _ => 0) := by
  induction k with
  | zero =>
    intro y cur fin h
    simp only [lazyG, lazyH]
    have := h y cur
    linarith
  | succ k ih =>
    intro y cur fin h
    simp only [lazyG, lazyH]
    rw [← FS.lazyMean_add]
    apply FS.lazyMean_mono
    intro m
    rw [← FS.lazyMean_add]
    apply FS.lazyMean_mono
    intro l
    by_cases fr : PartialFresh installed (Round167.cacheWrites m.1 cur) l.1
    · simp only [if_pos fr]
      exact ih _ _ fin h
    · simp only [if_neg fr]
      have := lazyG_le_one T mid addr upd k (upd y m l)
        (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur)) fin h
      linarith

#print axioms chain_lawH
#print axioms lazyG_le_one
#print axioms lazyG_le_split
end AspisRR.Round201
end
