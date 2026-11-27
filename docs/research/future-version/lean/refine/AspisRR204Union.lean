import AspisRR203Split

/-! Round 204, item 1 (generic part): the mass of "some tree stage is not fresh" is at most
the sum over stages of the mass that THIS stage is not fresh, given that every earlier stage
was fresh; and each such stage mass is the mass of a SAMPLED tree (independent cells) at the
cache before it.

For every tree `T`, installed table, program `mid`, address function, update, number of stages
`k`, state `y` and table `cur` with `Extends installed cur`:

* `nfL`: the lazy stage failure `E[ 1{tree log of the stage is not PartialFresh at the cache
  after the stage program} ]`; `nfS`: the same with the tree cells drawn independently.
* `chain_lawH2`: `chain_lawH` of round 201 with the final score allowed to differ between the
  two sides on tables that extend `installed` (the same induction).
* `union_stage`: `lazyH .. 1 .. k y cur (fun _ _ => 0)` is at most
  `sum_{j<k} lazyH .. 0 .. j y cur nfL`: first failure at stage `j+1` is a failure at stage
  `j+1` with all earlier stages fresh (value `0` on an earlier failure).
* `union_stage_samp`: the same with `sampH .. 0 .. j y cur nfS`.
No program, address function, update or table is restricted beyond `Extends`/`noParents`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round204
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {Y Z : Type}

theorem lazyMean_finsum {X : Type} {ι : Type} (p : Program Bytes State X) (t : Table Bytes State)
    (s : Finset ι) (f : ι → View Bytes State X → ℚ) :
    lazyMean p t (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, lazyMean p t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FS.lazyMean_const p t 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [FS.lazyMean_add, ih]

/-- The lazy stage failure: the tree of the stage is not fresh at the cache after the stage
program. -/
def nfL (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes) :
    Y → Table Bytes State → ℚ := fun y cur =>
  lazyMean (mid y) cur (fun m =>
    lazyMean (program (addr y m.2) T) (Round167.cacheWrites m.1 cur) (fun l =>
      if PartialFresh installed (Round167.cacheWrites m.1 cur) l.1 then 0 else 1))

/-- The same with the cells of the tree drawn independently. -/
def nfS (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes) :
    Y → Table Bytes State → ℚ := fun y cur =>
  lazyMean (mid y) cur (fun m =>
    mean (fun s : PartialTree.Samples (addr y m.2) installed T =>
      if PartialFresh installed (Round167.cacheWrites m.1 cur)
          (PartialTree.log (addr y m.2) installed T s) then 0 else 1))

theorem nfL_eq_nfS (T : Round176.HashTree) (installed : Table Bytes State)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (y : Y) (cur : Table Bytes State) (ext : Round178.Extends installed cur) :
    nfL T installed mid addr y cur = nfS T installed mid addr y cur := by
  unfold nfL nfS
  apply Round102.lazyMean_eval_congr
  intro H
  have extu := extends_reads installed cur _ ext (Round172.eval_read_log (mid y) cur H)
  have := tree_at_cache_bad (addr y (eval (complete cur H) (mid y)).2) T installed _ 1 extu
    noParents (fun _ => 0)
  simpa using this

theorem chain_lawH2 (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (fin fin' : Y → Table Bytes State → ℚ)
    (hf : ∀ y c, Round178.Extends installed c → fin y c = fin' y c)
    (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State),
      Round178.Extends installed cur →
      lazyH T installed bad mid addr upd k y cur fin = sampH T installed bad mid addr upd k y cur fin' := by
  induction k with
  | zero => intro y cur ext; exact hf y cur ext
  | succ k ih =>
    intro y cur ext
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
            (Round167.cacheWrites l.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin'
        else bad) := by
      funext l
      by_cases fr : PartialFresh installed
          (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur) l.1
      · simp only [if_pos fr]
        exact ih _ _ (extends_partial installed _ _ extu fr)
      · simp only [if_neg fr]
    rw [pw]
    exact tree_at_cache_bad (addr y (eval (complete cur H) (mid y)).2) T installed _ bad extu noParents
      (fun v => sampH T installed bad mid addr upd k (upd y (eval (complete cur H) (mid y)) v)
        (Round167.cacheWrites v.1 (Round167.cacheWrites (eval (complete cur H) (mid y)).1 cur)) fin')

theorem lazyH_nonneg (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (hb : 0 ≤ bad)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y)
    (fin : Y → Table Bytes State → ℚ) (hfin : ∀ y c, 0 ≤ fin y c) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State), 0 ≤ lazyH T installed bad mid addr upd k y cur fin := by
  induction k with
  | zero => intro y cur; exact hfin y cur
  | succ k ih =>
    intro y cur
    simp only [lazyH]
    calc (0 : ℚ) = lazyMean (mid y) cur (fun _ => (0 : ℚ)) := (FS.lazyMean_const _ _ _).symm
      _ ≤ _ := by
        apply FS.lazyMean_mono
        intro m
        calc (0 : ℚ) = lazyMean (program (addr y m.2) T) (Round167.cacheWrites m.1 cur)
              (fun _ => (0 : ℚ)) := (FS.lazyMean_const _ _ _).symm
          _ ≤ _ := by
            apply FS.lazyMean_mono
            intro l
            by_cases fr : PartialFresh installed (Round167.cacheWrites m.1 cur) l.1
            · simp only [if_pos fr]; exact ih _ _
            · simp only [if_neg fr]; exact hb

theorem nfL_nonneg (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes) :
    ∀ y c, 0 ≤ nfL T installed mid addr y c := by
  intro y c
  unfold nfL
  calc (0 : ℚ) = lazyMean (mid y) c (fun _ => (0 : ℚ)) := (FS.lazyMean_const _ _ _).symm
    _ ≤ _ := by
      apply FS.lazyMean_mono
      intro m
      calc (0 : ℚ) = lazyMean (program (addr y m.2) T) (Round167.cacheWrites m.1 c)
            (fun _ => (0 : ℚ)) := (FS.lazyMean_const _ _ _).symm
        _ ≤ _ := by
          apply FS.lazyMean_mono
          intro l
          split <;> norm_num

theorem lazyMean2_finsum {X W : Type} {ι : Type} (p : Program Bytes State X)
    (t : Table Bytes State) (q : View Bytes State X → Program Bytes State W)
    (u : View Bytes State X → Table Bytes State) (s : Finset ι)
    (g : ι → View Bytes State X → View Bytes State W → ℚ) :
    lazyMean p t (fun m => lazyMean (q m) (u m) (fun l => ∑ i ∈ s, g i m l)) =
      ∑ i ∈ s, lazyMean p t (fun m => lazyMean (q m) (u m) (g i m)) := by
  rw [← lazyMean_finsum p t s (fun i m => lazyMean (q m) (u m) (g i m))]
  apply congrArg
  funext m
  exact lazyMean_finsum (q m) (u m) s (fun i l => g i m l)

/-- The mass of "some tree stage is not fresh" is at most the sum over stages of the mass
of a failure at that stage with all earlier stages fresh. -/
theorem union_stage (T : Round176.HashTree) (installed : Table Bytes State)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat) :
    ∀ (y : Y) (cur : Table Bytes State),
      lazyH T installed 1 mid addr upd k y cur (fun _ _ => 0) ≤
        ∑ j ∈ Finset.range k, lazyH T installed 0 mid addr upd j y cur (nfL T installed mid addr) := by
  induction k with
  | zero => intro y cur; simp [lazyH]
  | succ k ih =>
    intro y cur
    rw [Finset.sum_range_succ']
    have hs : ∀ j, lazyH T installed 0 mid addr upd (j+1) y cur (nfL T installed mid addr) =
        lazyMean (mid y) cur (fun m =>
          lazyMean (program (addr y m.2) T) (Round167.cacheWrites m.1 cur) (fun l =>
            if PartialFresh installed (Round167.cacheWrites m.1 cur) l.1 then
              lazyH T installed 0 mid addr upd j (upd y m l)
                (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur)) (nfL T installed mid addr)
            else 0)) := fun j => rfl
    have h0 : lazyH T installed 0 mid addr upd 0 y cur (nfL T installed mid addr) =
        nfL T installed mid addr y cur := rfl
    have key : ∑ j ∈ Finset.range k, lazyH T installed 0 mid addr upd (j+1) y cur
          (nfL T installed mid addr) =
        lazyMean (mid y) cur (fun m =>
          lazyMean (program (addr y m.2) T) (Round167.cacheWrites m.1 cur) (fun l =>
            if PartialFresh installed (Round167.cacheWrites m.1 cur) l.1 then
              ∑ j ∈ Finset.range k, lazyH T installed 0 mid addr upd j (upd y m l)
                (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur)) (nfL T installed mid addr)
            else 0)) := by
      rw [Finset.sum_congr rfl (fun j _ => hs j)]
      rw [← lazyMean2_finsum (mid y) cur (fun m => program (addr y m.2) T)
        (fun m => Round167.cacheWrites m.1 cur) (Finset.range k)
        (fun j m l => if PartialFresh installed (Round167.cacheWrites m.1 cur) l.1 then
              lazyH T installed 0 mid addr upd j (upd y m l)
                (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur)) (nfL T installed mid addr)
            else 0)]
      apply congrArg
      funext m
      apply congrArg
      funext l
      by_cases fr : PartialFresh installed (Round167.cacheWrites m.1 cur) l.1
      · simp only [if_pos fr]
      · simp only [if_neg fr, Finset.sum_const_zero]
    have hn : nfL T installed mid addr y cur =
        lazyMean (mid y) cur (fun m =>
          lazyMean (program (addr y m.2) T) (Round167.cacheWrites m.1 cur) (fun l =>
            if PartialFresh installed (Round167.cacheWrites m.1 cur) l.1 then 0 else 1)) := rfl
    rw [key, h0, hn]
    simp only [lazyH]
    rw [add_comm, ← FS.lazyMean_add]
    apply FS.lazyMean_mono
    intro m
    rw [← FS.lazyMean_add]
    apply FS.lazyMean_mono
    intro l
    by_cases fr : PartialFresh installed (Round167.cacheWrites m.1 cur) l.1
    · simp only [if_pos fr]
      have := ih (upd y m l) (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur))
      linarith
    · simp only [if_neg fr]
      have : 0 ≤ ∑ j ∈ Finset.range k, lazyH T installed 0 mid addr upd j (upd y m l)
          (Round167.cacheWrites l.1 (Round167.cacheWrites m.1 cur)) (nfL T installed mid addr) :=
        Finset.sum_nonneg (fun j _ => lazyH_nonneg T installed 0 le_rfl mid addr upd _
          (nfL_nonneg T installed mid addr) j _ _)
      linarith

#print axioms union_stage
#print axioms chain_lawH2
#print axioms nfL_eq_nfS
#print axioms lazyMean_finsum

/-- The same with the tree cells of every stage drawn independently, at a table that extends
the installed one and an installed table with no entry at a node address. -/
theorem union_stage_samp (T : Round176.HashTree) (installed : Table Bytes State)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (k : Nat)
    (y : Y) (cur : Table Bytes State) (ext : Round178.Extends installed cur) :
    lazyH T installed 1 mid addr upd k y cur (fun _ _ => 0) ≤
      ∑ j ∈ Finset.range k, sampH T installed 0 mid addr upd j y cur (nfS T installed mid addr) := by
  refine (union_stage T installed mid addr upd k y cur).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro j _
  exact chain_lawH2 T installed 0 noParents mid addr upd _ _
    (fun y c e => nfL_eq_nfS T installed noParents mid addr y c e) j y cur ext

/-- The non-fresh chain of round 203's `staged_fb_le_split`, at the staged table: at most the
sum over the `n` stages of the sampled failure at that stage with every earlier stage fresh. -/
theorem nonfresh_chain_le {n : Nat} (C : CampN n) (τ : Fin n → Coord)
    (labels : Fin (Bc n) → State) :
    lazyH TT (stagedTau τ labels) 1 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels) (fun _ _ => 0) ≤
      ∑ j ∈ Finset.range n, sampH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ))
        updY j (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
        (nfS TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ))) :=
  union_stage_samp TT (stagedTau τ labels) (Round203.staged_noParents τ labels) _ _ _ n _ _
    (fun _ _ h => h)

#print axioms union_stage_samp
#print axioms nonfresh_chain_le

/-- Round 203's `staged_fb_le_split` with its non-fresh chain replaced by the sum of the
sampled stage failures. -/
theorem staged_fb_le_sum {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (labels : Fin (Bc n) → State) :
    lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (stagedTau τ labels)
      (fun r => if terminalFirstBadN labels D r.2 then (1 : ℚ) else 0) ≤
    sampH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
        (finY (tapeOf τ) D (Round203.fbV labels D)) +
    ∑ j ∈ Finset.range n, sampH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ))
        updY j (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
        (nfS TT (stagedTau τ labels) (midY (tapeOf τ)) (addrY (tapeOf τ))) :=
  (Round203.staged_fb_le_split C D τ labels).trans (add_le_add_right (nonfresh_chain_le C τ labels) _)

#print axioms staged_fb_le_sum

end AspisRR.Round204
end
