import AspisRR186Target

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round186
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean perfect

def scoreV {O : Type} (T : Round176.HashTree) (post : Reply → Reply → Program Bytes State O)
    (Q W : Nat) (v : V) (s0 : SamplesT v.1 v.2.1 v.2.2 0 T) (s1 : SamplesT v.1 v.2.1 v.2.2 1 T) :
    View Bytes State Unit → ℚ :=
  fun w =>
    if Function.Injective v.2.1 ∧
        PartialFresh (Round174.stagedTable v.1 v.2.1 v.2.2) (Round174.stagedTable v.1 v.2.1 v.2.2)
          (sampleViewT T v.1 v.2.1 v.2.2 (s0, s1)).1
    then refPartsT T v.1 v.2.1 v.2.2 post Q W (sampleViewT T v.1 v.2.1 v.2.2 (s0, s1)) w.1
    else 0

/-- The abstract integrand dominating `scoreV` at the full-carrier point. -/
def absScore {O : Type} (l r : Round176.HashTree) (post : Reply → Reply → Program Bytes State O)
    (Q W : Nat) (root0 root1 : State) (pv : View Bytes State Unit) (x : X (.node l r)) : ℚ :=
  lazyMean (Round182.budgetReference Q W []
      (Round182.publicSuffix post (Round182.rootsOf root0 root1)))
    (Round167.cacheWrites pv.1 emptyTable) (fun z =>
      if Function.Injective x.1.2.1 ∧ ∃ input answer, (input, answer) ∈ z.1 ∧
        dangerX (.node l r) x input then (1:ℚ) else 0)

/-- Children of the sample determined by a full-carrier point. -/
def childrenOf (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (y : FullTree (.node l r)) : Round182.Children a t l r :=
  ((projS a t (.node l r) y).1, (projS a t (.node l r) y).2.1)

theorem score_le_abs {O : Type} (l r : Round176.HashTree)
    (hleaves : ∀ p ∈ (Round176.HashTree.node l r).leaves, p < Round168.Fixed.L)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat) (root0 root1 : State)
    (pv : View Bytes State Unit) (x : X (.node l r)) :
    scoreV (.node l r) post Q W x.1
      (Round182.packRoot (fixedLeaf x.1.2.1 0) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) l r
        (childrenOf _ _ l r x.2.1) root0)
      (Round182.packRoot (fixedLeaf x.1.2.1 1) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) l r
        (childrenOf _ _ l r x.2.2) root1) pv ≤
    absScore l r post Q W root0 root1 pv x := by
  unfold scoreV absScore
  by_cases h : Function.Injective x.1.2.1 ∧
      PartialFresh (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2)
        (sampleViewT (.node l r) x.1.1 x.1.2.1 x.1.2.2
          (Round182.packRoot (fixedLeaf x.1.2.1 0) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) l r
            (childrenOf _ _ l r x.2.1) root0,
           Round182.packRoot (fixedLeaf x.1.2.1 1) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) l r
            (childrenOf _ _ l r x.2.2) root1)).1
  · rw [if_pos h]
    apply le_of_eq
    unfold refPartsT
    refine congrArg (lazyMean _ _) (funext fun z => ?_)
    have hd := danger_pack_iff l r hleaves x.1.1 x.1.2.1 x.1.2.2 h.1 x.2.1 x.2.2 root0 root1
    simp only [sampleViewT]
    simp only [h.1, true_and]
    exact if_congr (by
      simp only [Round182.packRoot, childrenOf]
      exact exists_congr fun input => exists_congr fun answer => and_congr Iff.rfl (hd input))
      rfl rfl
  · rw [if_neg h]
    apply lazy_nonneg
    intro v
    split_ifs <;> norm_num

#print axioms score_le_abs

theorem inner_bound {O : Type} (l r : Round176.HashTree)
    (hi : internal (.node l r) = 262143)
    (hleaves : ∀ p ∈ (Round176.HashTree.node l r).leaves, p < Round168.Fixed.L)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat) (root0 root1 : State)
    (pv : View Bytes State Unit) :
    mean (fun v : V =>
      mean (fun c0 : Round182.Children (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r =>
        mean (fun c1 : Round182.Children (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r =>
          scoreV (.node l r) post Q W v
            (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r c0 root0)
            (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r c1 root1)
            pv))) ≤ Round179.threeTerm W Q := by
  have toX : mean (fun v : V =>
      mean (fun c0 : Round182.Children (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r =>
        mean (fun c1 : Round182.Children (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r =>
          scoreV (.node l r) post Q W v
            (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r c0 root0)
            (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r c1 root1)
            pv))) =
      mean (fun x : X (.node l r) =>
        scoreV (.node l r) post Q W x.1
          (Round182.packRoot (fixedLeaf x.1.2.1 0) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) l r
            (childrenOf _ _ l r x.2.1) root0)
          (Round182.packRoot (fixedLeaf x.1.2.1 1) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) l r
            (childrenOf _ _ l r x.2.2) root1) pv) := by
    have step : ∀ v : V,
        mean (fun c0 : Round182.Children (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r =>
          mean (fun c1 : Round182.Children (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r =>
            scoreV (.node l r) post Q W v
              (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r c0 root0)
              (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r c1 root1)
              pv)) =
        mean (fun y0 : FullTree (.node l r) => mean (fun y1 : FullTree (.node l r) =>
          scoreV (.node l r) post Q W v
            (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
              (childrenOf _ _ l r y0) root0)
            (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
              (childrenOf _ _ l r y1) root1) pv)) := by
      intro v
      rw [mean_children (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r]
      apply mean_congr
      intro y0
      exact mean_children (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
        (fun c1 => scoreV (.node l r) post Q W v
          (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
            (childrenOf _ _ l r y0) root0)
          (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r c1 root1) pv)
    rw [mean_congr step]
    have e1 := mean_prod (fun (v : V) (yy : FullTree (.node l r) × FullTree (.node l r)) =>
      scoreV (.node l r) post Q W v
        (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
          (childrenOf _ _ l r yy.1) root0)
        (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
          (childrenOf _ _ l r yy.2) root1) pv)
    have e2 : ∀ v : V, mean (fun yy : FullTree (.node l r) × FullTree (.node l r) =>
        scoreV (.node l r) post Q W v
          (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
            (childrenOf _ _ l r yy.1) root0)
          (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
            (childrenOf _ _ l r yy.2) root1) pv) =
        mean (fun y0 : FullTree (.node l r) => mean (fun y1 : FullTree (.node l r) =>
          scoreV (.node l r) post Q W v
            (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
              (childrenOf _ _ l r y0) root0)
            (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
              (childrenOf _ _ l r y1) root1) pv)) := fun v =>
      mean_prod (fun (y0 y1 : FullTree (.node l r)) =>
        scoreV (.node l r) post Q W v
          (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
            (childrenOf _ _ l r y0) root0)
          (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
            (childrenOf _ _ l r y1) root1) pv)
    have e3 : mean (fun x : X (.node l r) =>
        scoreV (.node l r) post Q W x.1
          (Round182.packRoot (fixedLeaf x.1.2.1 0) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) l r
            (childrenOf _ _ l r x.2.1) root0)
          (Round182.packRoot (fixedLeaf x.1.2.1 1) (Round174.stagedTable x.1.1 x.1.2.1 x.1.2.2) l r
            (childrenOf _ _ l r x.2.2) root1) pv) =
        mean (fun v : V => mean (fun yy : FullTree (.node l r) × FullTree (.node l r) =>
          scoreV (.node l r) post Q W v
            (Round182.packRoot (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
              (childrenOf _ _ l r yy.1) root0)
            (Round182.packRoot (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) l r
              (childrenOf _ _ l r yy.2) root1) pv)) := e1
    rw [e3]
    exact (mean_congr fun v => (e2 v).symm)
  rw [toX]
  refine le_trans (mean_mono (g := fun x : X (.node l r) => absScore l r post Q W root0 root1 pv x)
    (fun x => score_le_abs l r hleaves post Q W root0 root1 pv x)) ?_
  exact kernel_X (O := O) (.node l r) hi W Q
    (Round182.publicSuffix post (Round182.rootsOf root0 root1))
    (Round167.cacheWrites pv.1 emptyTable)

#print axioms inner_bound

theorem assembly {O : Type} (T : Round176.HashTree) (hnode : ∃ l r, T = .node l r)
    (hi : internal T = 262143) (hleaves : ∀ p ∈ T.leaves, p < Round168.Fixed.L)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat) :
    MF T post Q W ≤ Round179.threeTerm W Q := by
  obtain ⟨l, r, rfl⟩ := hnode
  have fact := Round182.joint_tree_public_factorization (V := V) (fun v => v.1) (fun v => v.2.1)
    (fun v => v.2.2) l r l r (fun v s0 s1 => scoreV (.node l r) post Q W v s0 s1)
  have conv : ∀ v : V,
      (if Function.Injective v.2.1 then
        mean (fun s : SamplesT v.1 v.2.1 v.2.2 0 (.node l r) × SamplesT v.1 v.2.1 v.2.2 1 (.node l r) =>
          if PartialFresh (Round174.stagedTable v.1 v.2.1 v.2.2) (Round174.stagedTable v.1 v.2.1 v.2.2)
            (sampleViewT (.node l r) v.1 v.2.1 v.2.2 s).1
          then lazyMean (Round182.publicProgram (Round182.rootsOf
              (sampleViewT (.node l r) v.1 v.2.1 v.2.2 s).2.1 (sampleViewT (.node l r) v.1 v.2.1 v.2.2 s).2.2))
            (Round167.cacheWrites (sampleViewT (.node l r) v.1 v.2.1 v.2.2 s).1
              (Round174.stagedTable v.1 v.2.1 v.2.2))
            (fun w => refPartsT (.node l r) v.1 v.2.1 v.2.2 post Q W
              (sampleViewT (.node l r) v.1 v.2.1 v.2.2 s) w.1)
          else 0)
      else 0) =
      mean (fun s0 : SamplesT v.1 v.2.1 v.2.2 0 (.node l r) =>
        mean (fun s1 : SamplesT v.1 v.2.1 v.2.2 1 (.node l r) =>
          lazyMean (Round182.publicProgram (Round182.rootsOf
              (PartialTree.root (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s0)
              (PartialTree.root (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s1)))
            (Round167.cacheWrites
              (PartialTree.log (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s0 ++
                PartialTree.log (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s1)
              (Round174.stagedTable v.1 v.2.1 v.2.2))
            (scoreV (.node l r) post Q W v s0 s1))) := by
    intro v
    by_cases hinj : Function.Injective v.2.1
    · rw [if_pos hinj]
      refine Eq.trans ?_ (mean_prod (fun (s0 : SamplesT v.1 v.2.1 v.2.2 0 (.node l r))
        (s1 : SamplesT v.1 v.2.1 v.2.2 1 (.node l r)) =>
          lazyMean (Round182.publicProgram (Round182.rootsOf
              (PartialTree.root (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s0)
              (PartialTree.root (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s1)))
            (Round167.cacheWrites
              (PartialTree.log (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s0 ++
                PartialTree.log (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s1)
              (Round174.stagedTable v.1 v.2.1 v.2.2))
            (scoreV (.node l r) post Q W v s0 s1)))
      apply mean_congr
      rintro ⟨s0, s1⟩
      by_cases hPF : PartialFresh (Round174.stagedTable v.1 v.2.1 v.2.2) (Round174.stagedTable v.1 v.2.1 v.2.2)
          (sampleViewT (.node l r) v.1 v.2.1 v.2.2 (s0, s1)).1
      · simp only [if_pos hPF]
        refine congrArg (lazyMean _ _) (funext fun w => ?_)
        simp only [scoreV, hinj, hPF, true_and, if_true]
      · simp only [if_neg hPF]
        have z : scoreV (.node l r) post Q W v s0 s1 = fun _ => (0:ℚ) := by
          funext w
          simp only [scoreV, hPF, and_false, if_false]
        have := FS.lazyMean_const (Round182.publicProgram (Round182.rootsOf
              (PartialTree.root (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s0)
              (PartialTree.root (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s1)))
            (Round167.cacheWrites
              (PartialTree.log (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s0 ++
                PartialTree.log (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s1)
              (Round174.stagedTable v.1 v.2.1 v.2.2)) (0:ℚ)
        rw [z]
        exact this.symm
    · rw [if_neg hinj]
      symm
      have z : ∀ (s0 : SamplesT v.1 v.2.1 v.2.2 0 (.node l r)) (s1 : SamplesT v.1 v.2.1 v.2.2 1 (.node l r)),
          scoreV (.node l r) post Q W v s0 s1 = fun _ => (0:ℚ) := by
        intro s0 s1
        funext w
        simp only [scoreV, hinj, false_and, if_false]
      have h0 : ∀ (s0 : SamplesT v.1 v.2.1 v.2.2 0 (.node l r))
          (s1 : SamplesT v.1 v.2.1 v.2.2 1 (.node l r)),
          lazyMean (Round182.publicProgram (Round182.rootsOf
              (PartialTree.root (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s0)
              (PartialTree.root (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s1)))
            (Round167.cacheWrites
              (PartialTree.log (fixedLeaf v.2.1 0) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s0 ++
                PartialTree.log (fixedLeaf v.2.1 1) (Round174.stagedTable v.1 v.2.1 v.2.2) (.node l r) s1)
              (Round174.stagedTable v.1 v.2.1 v.2.2))
            (scoreV (.node l r) post Q W v s0 s1) = 0 := by
        intro s0 s1
        rw [z s0 s1]
        exact FS.lazyMean_const _ _ _
      calc _ = mean (fun (_ : SamplesT v.1 v.2.1 v.2.2 0 (.node l r)) =>
            mean (fun (_ : SamplesT v.1 v.2.1 v.2.2 1 (.node l r)) => (0:ℚ))) :=
            mean_congr fun s0 => mean_congr fun s1 => h0 s0 s1
        _ = 0 := by rw [mean_const, mean_const]
  have e1 : MF (.node l r) post Q W = mean (fun v : V =>
      let t := Round174.stagedTable ((fun v : V => v.1) v) ((fun v : V => v.2.1) v) ((fun v : V => v.2.2) v)
      mean (fun s0 : PartialTree.Samples (fixedLeaf ((fun v : V => v.2.1) v) 0) t (.node l r) =>
        mean (fun s1 : PartialTree.Samples (fixedLeaf ((fun v : V => v.2.1) v) 1) t (.node l r) =>
          lazyMean (Round182.publicProgram (Round182.rootsOf
            (PartialTree.root (fixedLeaf ((fun v : V => v.2.1) v) 0) t (.node l r) s0)
            (PartialTree.root (fixedLeaf ((fun v : V => v.2.1) v) 1) t (.node l r) s1)))
            (Round167.cacheWrites
              (PartialTree.log (fixedLeaf ((fun v : V => v.2.1) v) 0) t (.node l r) s0 ++
                PartialTree.log (fixedLeaf ((fun v : V => v.2.1) v) 1) t (.node l r) s1) t)
            (scoreV (.node l r) post Q W v s0 s1)))) := mean_congr conv
  rw [e1, fact]
  refine le_trans (mean_mono (g := fun _ => Round179.threeTerm W Q) fun root0 => ?_)
    (le_of_eq (mean_const _))
  refine le_trans (mean_mono (g := fun _ => Round179.threeTerm W Q) fun root1 => ?_)
    (le_of_eq (mean_const _))
  exact Round102.lazyMean_bound _ _ _ _ (fun H => inner_bound l r hi hleaves post Q W root0 root1 _)

theorem perfect18_node : ∃ l r, perfect 18 0 = Round176.HashTree.node l r :=
  ⟨perfect 17 (2*0), perfect 17 (2*0+1), by rw [perfect]⟩

theorem perfect18_internal : internal (perfect 18 0) = 262143 := by
  have := internal_perfect 18 0
  norm_num at this
  omega

theorem perfect18_leaves : ∀ p ∈ (perfect 18 0).leaves, p < Round168.Fixed.L := by
  intro p hp
  have bound := (perfect_leaf_bounds 18 0 p hp).2
  simpa only [Nat.zero_add, Nat.one_mul, show (2:Nat)^18 = Round168.Fixed.L from rfl] using bound

/-- `ViewReferenceFreshTarget` (round 185) as a theorem, for every suffix and
every pair of budgets. -/
theorem view_reference_fresh_target {O : Type} (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat) : Round185.ViewReferenceFreshTarget post W Q := by
  unfold Round185.ViewReferenceFreshTarget
  rw [target_eq_MF post Q W]
  exact assembly (perfect 18 0) perfect18_node perfect18_internal perfect18_leaves post Q W

theorem interleaved_kernel (O : Type) (iv : State) (W Q : Nat) :
    InterleavedKernelTarget O iv W Q :=
  Round185.interleaved_kernel_of_fresh_view_target O iv W Q
    (fun post => view_reference_fresh_target post W Q)

#print axioms assembly
#print axioms view_reference_fresh_target
#print axioms interleaved_kernel
end AspisRR.Round186
end
