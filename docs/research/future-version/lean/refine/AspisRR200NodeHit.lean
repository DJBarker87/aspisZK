import AspisRR197Kernel

/-! Round 200, item 1 (charge of the new event): `NodeHit`, a read of the view before
call `m` is the address of an internal node of call `m`'s honest tree.

On the fresh branch of `chain_law` (AspisRR200Chain) the node answers of call `m` are
independent uniform cells. The branch fails when an address of the tree is already in
the cache of the view. For the leaf addresses `LA (salt)` of the opened positions this
is the event charged by round 196's `average_outside`; for a hidden leaf address it is
`TouchLab` (round 199). For an internal node, the address is `nodeAddress left right`,
whose last 32 bytes are the right child's value. This module bounds that event on
round 197's carrier of one tree (labels `L`, the non-dependent sample `FullTree tree`):

* `nodeInputsG lv tree x`: the internal node addresses of the tree under the sample.
* `nodeHit_one`: for ONE fixed address, the mass of "it is an internal node address" is
  at most `internal tree / 2^256`.
* `nodeHit_view`: for a fixed list `vw` of addresses (the view before call `m`), mass at
  most `vw.length * internal tree / 2^256`.
The view is a fixed list: independence of the view from the labels of call `m` and the
tree samples is `fresh_coord_labels` (round 199) and `chain_law` (this round). The
statement is on the `FullTree` carrier; transport to `PartialTree.Samples` with
installed leaves is not proved here. No restriction on the program or the queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round200
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round176.HashTree Round178 Round179 Round180
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The addresses of the internal nodes of the tree under the sample. -/
def nodeInputsG (lv : Nat → State → State) :
    (tree : Round176.HashTree) → FullTree tree → List Bytes
  | .leaf _, _ => []
  | .node l r, x => nodeInputsG lv l x.1 ++ nodeInputsG lv r x.2.1 ++
      [Fixed.nodeAddress (rootG lv l x.1) (rootG lv r x.2.1)]

theorem suffix_node (l r : State) : Round123.seedSuffix (Fixed.nodeAddress l r) = bytes r := by
  have hl : (bytes l).length = 32 := by simp [bytes]
  have hr : (bytes r).length = 32 := by simp [bytes]
  unfold Round123.seedSuffix Fixed.nodeAddress
  have e : ([0x12] ++ bytes l ++ [0xFF] ++ bytes r).length - 32 = ([0x12] ++ bytes l ++ [0xFF]).length := by
    simp [hl, hr]
  rw [e, List.drop_left' rfl]

theorem nodeHit_one {L : Type} [Fintype L] [Nonempty L] (lv : L → Nat → State → State)
    (hl : ∀ p, Uni (fun q : L × State => lv q.1 p q.2)) (x : Bytes) :
    ∀ tree : Round176.HashTree,
    mean (fun q : L × FullTree tree =>
      if x ∈ nodeInputsG (lv q.1) tree q.2 then (1:ℚ) else 0) ≤ (internal tree : ℚ) / (2:ℚ)^256
  | .leaf _ => by
    simp only [nodeInputsG, List.not_mem_nil, if_false, mean_const, internal, Nat.cast_zero,
      zero_div, le_refl]
  | .node l r => by
    have ihl := nodeHit_one lv hl x l
    have ihr := nodeHit_one lv hl x r
    let A0 : L × FullTree l → ℚ := fun q => if x ∈ nodeInputsG (lv q.1) l q.2 then 1 else 0
    let B0 : L × FullTree r → ℚ := fun q => if x ∈ nodeInputsG (lv q.1) r q.2 then 1 else 0
    let ρ : L × FullTree (.node l r) → State := fun q => rootG (lv q.1) r q.2.2.1
    let C : L × FullTree (.node l r) → ℚ := fun q =>
      if ∃ y ∈ [x], bytes (ρ q) = Round123.seedSuffix y then 1 else 0
    have mA : mean (fun q : L × FullTree (.node l r) => A0 (Prod.map id Prod.fst q)) = mean A0 :=
      (mp_map mp_id mp_fst) A0
    have mB : mean (fun q : L × FullTree (.node l r) =>
        B0 (Prod.map id (Prod.fst ∘ Prod.snd) q)) = mean B0 :=
      (mp_map mp_id (mp_comp mp_snd mp_fst)) B0
    have uρ : Uni ρ := uni_comp (π := Prod.map id (Prod.fst ∘ Prod.snd))
      (mp_map mp_id (mp_comp mp_snd mp_fst)) (uni_rootG_gen lv hl r)
    have mC : mean C ≤ ((([x] : List Bytes).length : ℚ)) / (2:ℚ)^256 :=
      by
      have h := Round183.sub_uniform_guess (fun _ => True) ρ (sub_uniform_of_uni _ uρ) [x]
      simpa only [true_and] using h
    have point : ∀ q : L × FullTree (.node l r),
        (if x ∈ nodeInputsG (lv q.1) (.node l r) q.2 then (1:ℚ) else 0) ≤
          (A0 (Prod.map id Prod.fst q) + B0 (Prod.map id (Prod.fst ∘ Prod.snd) q)) + C q := by
      intro q
      have a0 : 0 ≤ A0 (Prod.map id Prod.fst q) := by simp only [A0]; split <;> norm_num
      have b0 : 0 ≤ B0 (Prod.map id (Prod.fst ∘ Prod.snd) q) := by simp only [B0]; split <;> norm_num
      have c0 : 0 ≤ C q := by simp only [C]; split <;> norm_num
      by_cases h : x ∈ nodeInputsG (lv q.1) (.node l r) q.2
      · rw [if_pos h]
        simp only [nodeInputsG, List.mem_append, List.mem_singleton] at h
        rcases h with (h | h) | h
        · have : A0 (Prod.map id Prod.fst q) = 1 := by simp only [A0, Prod.map, id]; rw [if_pos h]
          linarith
        · have : B0 (Prod.map id (Prod.fst ∘ Prod.snd) q) = 1 := by
            simp only [B0, Prod.map, id, Function.comp]; rw [if_pos h]
          linarith
        · have : C q = 1 := by
            simp only [C, ρ]
            rw [if_pos]
            refine ⟨x, List.mem_singleton_self x, ?_⟩
            rw [h, suffix_node]
          linarith
      · rw [if_neg h]; linarith
    have step := mean_mono point
    have e : mean (fun q : L × FullTree (.node l r) =>
        (A0 (Prod.map id Prod.fst q) + B0 (Prod.map id (Prod.fst ∘ Prod.snd) q)) + C q) =
        mean A0 + mean B0 + mean C := by
      rw [AspisRR.HonestIdeal.mean_add, AspisRR.HonestIdeal.mean_add, mA, mB]
    rw [e] at step
    refine step.trans ?_
    simp only [List.length_singleton, Nat.cast_one] at mC
    have : ((internal (.node l r) : Nat) : ℚ) = (internal l : ℚ) + (internal r : ℚ) + 1 := by
      simp only [internal]; push_cast; ring
    rw [this, add_div, add_div]
    exact add_le_add (add_le_add ihl ihr) mC

theorem nodeHit_view {L : Type} [Fintype L] [Nonempty L] (lv : L → Nat → State → State)
    (hl : ∀ p, Uni (fun q : L × State => lv q.1 p q.2)) (tree : Round176.HashTree)
    (vw : List Bytes) :
    mean (fun q : L × FullTree tree =>
      if ∃ x ∈ vw, x ∈ nodeInputsG (lv q.1) tree q.2 then (1:ℚ) else 0) ≤
      (vw.length : ℚ) * (internal tree : ℚ) / (2:ℚ)^256 := by
  induction vw with
  | nil => simp only [List.not_mem_nil, false_and, exists_false, if_false, mean_const,
      List.length_nil, Nat.cast_zero, zero_mul, zero_div, le_refl]
  | cons x vw ih =>
    have point : ∀ q : L × FullTree tree,
        (if ∃ y ∈ x :: vw, y ∈ nodeInputsG (lv q.1) tree q.2 then (1:ℚ) else 0) ≤
          (if x ∈ nodeInputsG (lv q.1) tree q.2 then (1:ℚ) else 0) +
          (if ∃ y ∈ vw, y ∈ nodeInputsG (lv q.1) tree q.2 then (1:ℚ) else 0) := by
      intro q
      by_cases h1 : x ∈ nodeInputsG (lv q.1) tree q.2
      · have : (0:ℚ) ≤ (if ∃ y ∈ vw, y ∈ nodeInputsG (lv q.1) tree q.2 then (1:ℚ) else 0) := by
          split <;> norm_num
        simp only [if_pos h1]
        split <;> linarith
      · by_cases h2 : ∃ y ∈ vw, y ∈ nodeInputsG (lv q.1) tree q.2
        · have : ∃ y ∈ x :: vw, y ∈ nodeInputsG (lv q.1) tree q.2 := by
            obtain ⟨y, hy, hm⟩ := h2
            exact ⟨y, List.mem_cons_of_mem _ hy, hm⟩
          simp only [if_pos this, if_pos h2, if_neg h1]; norm_num
        · have : ¬ ∃ y ∈ x :: vw, y ∈ nodeInputsG (lv q.1) tree q.2 := by
            rintro ⟨y, hy, hm⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · exact h1 hm
            · exact h2 ⟨y, hy, hm⟩
          simp only [if_neg this, if_neg h1, if_neg h2]; norm_num
    have step := mean_mono point
    rw [AspisRR.HonestIdeal.mean_add] at step
    refine step.trans ?_
    have one := nodeHit_one lv hl x tree
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have : ((vw.length : ℚ) + 1) * (internal tree : ℚ) / (2:ℚ)^256 =
        (internal tree : ℚ) / (2:ℚ)^256 + (vw.length : ℚ) * (internal tree : ℚ) / (2:ℚ)^256 := by
      ring
    rw [this]
    exact add_le_add one ih

/-- The charge of `NodeHit` for one call: a view of at most `Q` entries, a tree with
`262143` internal nodes. -/
theorem nodeHit_call {L : Type} [Fintype L] [Nonempty L] (lv : L → Nat → State → State)
    (hl : ∀ p, Uni (fun q : L × State => lv q.1 p q.2)) (tree : Round176.HashTree)
    (hi : internal tree = 262143) (vw : List Bytes) (Q : Nat) (cap : vw.length ≤ Q) :
    mean (fun q : L × FullTree tree =>
      if ∃ x ∈ vw, x ∈ nodeInputsG (lv q.1) tree q.2 then (1:ℚ) else 0) ≤
      (Q : ℚ) * 262143 / (2:ℚ)^256 := by
  refine (nodeHit_view lv hl tree vw).trans ?_
  rw [hi]
  have : (vw.length : ℚ) ≤ (Q : ℚ) := by exact_mod_cast cap
  have p : (0:ℚ) < (2:ℚ)^256 := by positivity
  push_cast
  apply div_le_div_of_nonneg_right _ p.le
  exact mul_le_mul_of_nonneg_right this (by norm_num)

#print axioms nodeHit_view
#print axioms nodeHit_call
#print axioms nodeHit_one
end AspisRR.Round200
end
