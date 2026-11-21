import AspisRR186Kernel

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

theorem lazy_nonneg {O : Type} (p : Program Bytes State O) (t : Table Bytes State)
    (f : View Bytes State O → ℚ) (hf : ∀ v, 0 ≤ f v) : 0 ≤ lazyMean p t f := by
  have := Round164.table_score_mono p t (fun _ => 0) f (fun H => hf _)
  rw [FS.lazyMean_const] at this
  exact this

theorem mean_children (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (g : Round182.Children a t l r → ℚ) :
    mean g = mean (fun y : FullTree (.node l r) =>
      g ((projS a t (.node l r) y).1, (projS a t (.node l r) y).2.1)) := by
  have h1 := mean_proj a t (.node l r) (fun s => g (s.1, s.2.1))
  have h2 : MP (Prod.map id Prod.fst : PartialTree.Samples a t l × (PartialTree.Samples a t r × State) →
      PartialTree.Samples a t l × PartialTree.Samples a t r) := mp_map mp_id mp_fst
  exact (h2 g).symm.trans h1.symm

/-! ## The target grammar for a general tree shape -/

def treeLogOfT (T : Round176.HashTree) (a : Fin 2) (tlog : List (Bytes × State)) :
    List (Bytes × State) :=
  if a = 0 then tlog.take (treeSize T) else tlog.drop (treeSize T)

def dangerT (T : Round176.HashTree) (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (tlog : List (Bytes × State)) (input : Bytes) : Prop :=
  (∃ j, Round56.SuppliedLabel input (labels j)) ∨
    Round167.secretInput (Round168.decodeCoins coins) Round168.seedCandidate input ∨
    ∃ a : Fin 2, ∃ value, (value ∈ saltList salt a ∨
        value ∈ childValsT T (treeLogOfT T a tlog)) ∧
      bytes value = Round123.seedSuffix (Round176.touchCandidate input)

theorem danger_L_eq_T (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (tlog : List (Bytes × State)) (input : Bytes) :
    dangerL coins salt labels tlog input ↔ dangerT (perfect 18 0) coins salt labels tlog input := by
  have size : treeSize (perfect 18 0) = Round89.cellCount 18 := treeSize_perfect 18 0
  unfold dangerL dangerT treeLogOf treeLogOfT
  rw [size]

abbrev SamplesT (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (c : Fin 2) (T : Round176.HashTree) : Type :=
  PartialTree.Samples (fixedLeaf salt c) (Round174.stagedTable coins salt labels) T

def sampleViewT (T : Round176.HashTree) (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (s : SamplesT coins salt labels 0 T × SamplesT coins salt labels 1 T) :
    View Bytes State (State × State) :=
  (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) T s.1 ++
    PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) T s.2,
   (PartialTree.root (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) T s.1,
    PartialTree.root (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) T s.2))

def refPartsT {O : Type} (T : Round176.HashTree) (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (r : View Bytes State (State × State)) (pub : List (Bytes × State)) : ℚ :=
  lazyMean (Round182.budgetReference Q W []
      (Round182.publicSuffix post (Round182.rootsOf r.2.1 r.2.2)))
    (Round167.cacheWrites pub emptyTable) (fun z =>
      if ∃ input answer, (input, answer) ∈ z.1 ∧ dangerT T coins salt labels r.1 input
      then (1:ℚ) else 0)

/-- The sample-level form of the target integrand, for a general tree shape. -/
def MF {O : Type} (T : Round176.HashTree) (post : Reply → Reply → Program Bytes State O)
    (Q W : Nat) : ℚ :=
  mean (fun v : V =>
    if Function.Injective v.2.1 then
      mean (fun s : SamplesT v.1 v.2.1 v.2.2 0 T × SamplesT v.1 v.2.1 v.2.2 1 T =>
        if PartialFresh (Round174.stagedTable v.1 v.2.1 v.2.2) (Round174.stagedTable v.1 v.2.1 v.2.2)
          (sampleViewT T v.1 v.2.1 v.2.2 s).1
        then lazyMean (Round182.publicProgram (Round182.rootsOf
            (sampleViewT T v.1 v.2.1 v.2.2 s).2.1 (sampleViewT T v.1 v.2.1 v.2.2 s).2.2))
          (Round167.cacheWrites (sampleViewT T v.1 v.2.1 v.2.2 s).1
            (Round174.stagedTable v.1 v.2.1 v.2.2))
          (fun w => refPartsT T v.1 v.2.1 v.2.2 post Q W (sampleViewT T v.1 v.2.1 v.2.2 s) w.1)
        else 0)
    else 0)

#print axioms danger_L_eq_T

theorem refParts_eq_T {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (r : View Bytes State (State × State)) (pub : List (Bytes × State)) :
    refParts coins salt labels post Q W r pub =
      refPartsT (perfect 18 0) coins salt labels post Q W r pub := by
  unfold refParts refPartsT
  simp only [danger_L_eq_T]

theorem trees_first_cached {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O) (Q W : Nat) :
    lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
      (Round174.stagedTable coins salt labels)
      (Round185.markedViewReference coins salt labels post Q W) =
    mean (fun s : SamplesT coins salt labels 0 (perfect 18 0) × SamplesT coins salt labels 1 (perfect 18 0) =>
      if PartialFresh (Round174.stagedTable coins salt labels) (Round174.stagedTable coins salt labels)
        (sampleViewT (perfect 18 0) coins salt labels s).1
      then lazyMean (Round182.publicProgram (Round182.rootsOf
          (sampleViewT (perfect 18 0) coins salt labels s).2.1
          (sampleViewT (perfect 18 0) coins salt labels s).2.2))
        (Round167.cacheWrites (sampleViewT (perfect 18 0) coins salt labels s).1
          (Round174.stagedTable coins salt labels))
        (fun w => refPartsT (perfect 18 0) coins salt labels post Q W
          (sampleViewT (perfect 18 0) coins salt labels s) w.1)
      else 0) := by
  rw [trees_first coins salt labels good post Q W]
  unfold treeProg
  refine (Round178.fixed_pair_product coins salt labels (fun r =>
    lazyMean (Round182.publicProgram (Round182.rootsOf r.2.1 r.2.2))
      (Round167.cacheWrites r.1 (Round174.stagedTable coins salt labels))
      (fun w => refParts coins salt labels post Q W r w.1))).trans (mean_congr fun s => ?_)
  simp only [sampleViewT, refParts_eq_T]
  rfl

theorem target_eq_MF {O : Type} (post : Reply → Reply → Program Bytes State O) (Q W : Nat) :
    mean (fun coins : Fin Round168.coinCount =>
      mean (fun salt : Fin Round168.Fixed.N → State =>
        if Function.Injective salt then
          mean (fun labels : Fin Round174.B → State =>
            lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
              (Round174.stagedTable coins salt labels)
              (Round185.markedViewReference coins salt labels post Q W))
        else 0)) = MF (perfect 18 0) post Q W := by
  unfold MF
  have e1 := mean_prod (fun (coins : Fin Round168.coinCount)
    (rest : (Fin Round168.Fixed.N → State) × Lab) =>
      if Function.Injective rest.1 then
        mean (fun s : SamplesT coins rest.1 rest.2 0 (perfect 18 0) × SamplesT coins rest.1 rest.2 1 (perfect 18 0) =>
          if PartialFresh (Round174.stagedTable coins rest.1 rest.2) (Round174.stagedTable coins rest.1 rest.2)
            (sampleViewT (perfect 18 0) coins rest.1 rest.2 s).1
          then lazyMean (Round182.publicProgram (Round182.rootsOf
              (sampleViewT (perfect 18 0) coins rest.1 rest.2 s).2.1
              (sampleViewT (perfect 18 0) coins rest.1 rest.2 s).2.2))
            (Round167.cacheWrites (sampleViewT (perfect 18 0) coins rest.1 rest.2 s).1
              (Round174.stagedTable coins rest.1 rest.2))
            (fun w => refPartsT (perfect 18 0) coins rest.1 rest.2 post Q W
              (sampleViewT (perfect 18 0) coins rest.1 rest.2 s) w.1)
          else 0)
      else 0)
  refine Eq.trans ?_ e1.symm
  apply mean_congr
  intro coins
  have e2 := mean_prod (fun (salt : Fin Round168.Fixed.N → State) (labels : Lab) =>
      if Function.Injective salt then
        mean (fun s : SamplesT coins salt labels 0 (perfect 18 0) × SamplesT coins salt labels 1 (perfect 18 0) =>
          if PartialFresh (Round174.stagedTable coins salt labels) (Round174.stagedTable coins salt labels)
            (sampleViewT (perfect 18 0) coins salt labels s).1
          then lazyMean (Round182.publicProgram (Round182.rootsOf
              (sampleViewT (perfect 18 0) coins salt labels s).2.1
              (sampleViewT (perfect 18 0) coins salt labels s).2.2))
            (Round167.cacheWrites (sampleViewT (perfect 18 0) coins salt labels s).1
              (Round174.stagedTable coins salt labels))
            (fun w => refPartsT (perfect 18 0) coins salt labels post Q W
              (sampleViewT (perfect 18 0) coins salt labels s) w.1)
          else 0)
      else 0)
  refine Eq.trans ?_ e2.symm
  apply mean_congr
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    apply mean_congr
    intro labels
    exact trees_first_cached coins salt labels good post Q W
  · simp only [if_neg good, mean_const]

#print axioms trees_first_cached
#print axioms target_eq_MF

/-! ## The sample-level bound for a node-shaped tree -/

theorem staged_leaf_hyp (T : Round176.HashTree) (hleaves : ∀ p ∈ T.leaves, p < Round168.Fixed.L)
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Lab) (good : Function.Injective salt) (c : Fin 2) :
    ∀ p ∈ T.leaves, ∀ x : State,
      ((Round174.stagedTable coins salt labels) (fixedLeaf salt c p)).getD x = leafVal c labels p x :=
  fun p hp x => staged_leaf_get coins salt labels good c p (hleaves p hp) x

def packS (a : Nat → Bytes) (t : Table Bytes State) (l r : Round176.HashTree)
    (y : FullTree (.node l r)) (root : State) : PartialTree.Samples a t (.node l r) :=
  ((projS a t (.node l r) y).1, (projS a t (.node l r) y).2.1, root)

theorem pack_child_list (l r : Round176.HashTree)
    (hleaves : ∀ p ∈ (Round176.HashTree.node l r).leaves, p < Round168.Fixed.L)
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Lab) (good : Function.Injective salt) (c : Fin 2) (y : FullTree (.node l r))
    (root : State) :
    childValsT (.node l r) (PartialTree.log (fixedLeaf salt c) (Round174.stagedTable coins salt labels)
      (.node l r) (packS (fixedLeaf salt c) (Round174.stagedTable coins salt labels) l r y root)) =
    childListG (leafVal c labels) (.node l r) y := by
  rw [child_vals_log]
  exact child_proj (fixedLeaf salt c) (Round174.stagedTable coins salt labels) (leafVal c labels)
    (.node l r) (staged_leaf_hyp _ hleaves coins salt labels good c) y

theorem danger_pack_iff (l r : Round176.HashTree)
    (hleaves : ∀ p ∈ (Round176.HashTree.node l r).leaves, p < Round168.Fixed.L)
    (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Lab) (good : Function.Injective salt) (y0 y1 : FullTree (.node l r))
    (root0 root1 : State) (input : Bytes) :
    dangerT (.node l r) coins salt labels
      (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (.node l r)
        (packS (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) l r y0 root0) ++
       PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (.node l r)
        (packS (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) l r y1 root1)) input ↔
    dangerX (.node l r) ((coins, (salt, labels)), (y0, y1)) input := by
  unfold dangerT dangerX
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  have len0 := log_length (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (.node l r)
    (packS (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) l r y0 root0)
  have tl0 : treeLogOfT (.node l r) 0
      (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (.node l r)
        (packS (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) l r y0 root0) ++
       PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (.node l r)
        (packS (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) l r y1 root1)) =
      PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (.node l r)
        (packS (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) l r y0 root0) := by
    unfold treeLogOfT
    simp only [ite_true]
    exact List.take_left' len0
  have tl1 : treeLogOfT (.node l r) 1
      (PartialTree.log (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) (.node l r)
        (packS (fixedLeaf salt 0) (Round174.stagedTable coins salt labels) l r y0 root0) ++
       PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (.node l r)
        (packS (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) l r y1 root1)) =
      PartialTree.log (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) (.node l r)
        (packS (fixedLeaf salt 1) (Round174.stagedTable coins salt labels) l r y1 root1) := by
    unfold treeLogOfT
    simp only [show ((1 : Fin 2) = 0) = False from by decide, ite_false]
    exact List.drop_left' len0
  rw [Fin.exists_fin_two, tl0, tl1, pack_child_list l r hleaves coins salt labels good 0 y0 root0,
    pack_child_list l r hleaves coins salt labels good 1 y1 root1]
  simp only [guardsX, List.mem_append]
  constructor
  · rintro (⟨v, (h | h), hb⟩ | ⟨v, (h | h), hb⟩)
    · exact ⟨v, Or.inl (Or.inl (Or.inl h)), hb⟩
    · exact ⟨v, Or.inl (Or.inl (Or.inr h)), hb⟩
    · exact ⟨v, Or.inl (Or.inr h), hb⟩
    · exact ⟨v, Or.inr h, hb⟩
  · rintro ⟨v, (((h | h) | h) | h), hb⟩
    · exact Or.inl ⟨v, Or.inl h, hb⟩
    · exact Or.inl ⟨v, Or.inr h, hb⟩
    · exact Or.inr ⟨v, Or.inl h, hb⟩
    · exact Or.inr ⟨v, Or.inr h, hb⟩

#print axioms pack_child_list
#print axioms danger_pack_iff
end AspisRR.Round186
end
