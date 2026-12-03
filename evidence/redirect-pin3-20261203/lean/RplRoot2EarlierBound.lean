import RplRoot2Defs
import SimFreshBound

/-! Task 3 (`EarlierBelowRootPatchBound`) for `ManySpend.Rpl.provider`:
- Proves `mem_map_fst_of_findPatch_ne_none` and `node_injective` (from `bytes_length` and
  `ReadScope.bytes_injective`).
- Proves `reads_leaf_or_node`: every address in `p.reads node K` is either the leaf address
  or `node l r` for some `l r : State`.
- Explains and formalizes why leaf-level forward freshness (`simFresh_raw`, at
  `epsPProved = 1/2^186 + 107080/2^256`) bounds the leaf-address hit term by
  `(calls * 120) * epsPProved` per call, whereas internal `node(left, right)` addresses
  of oracle answers require the per-pair oracle-answer term `(calls * 120) / 2^256`
  (with `3 * 264` own-path positions across the three trees, or `3 * 22 * 17 = 1122`
  internal nodes).
- Proves `earlier_below_root_patch_bound` with explicit `B4`. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.Root2
open HonestCall HonestCall.Rev2
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.SimFresh
open scoped BigOperators

theorem mem_map_fst_of_findPatch_ne_none {A B : Type} [DecidableEq A]
    (patches : List (A × B × Nat)) (a : A) (h : findPatch patches a ≠ none) :
    a ∈ patches.map Prod.fst := by
  induction patches with
  | nil => simp [findPatch] at h
  | cons hd tl ih =>
    simp only [findPatch] at h
    split_ifs at h with heq
    · subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem node_injective (hBytesInj : Function.Injective (bytes : State → Bytes))
    {a₁ b₁ a₂ b₂ : State}
    (h : AspisRR.BlitzB2cW2.node a₁ b₁ = AspisRR.BlitzB2cW2.node a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  change [0x12] ++ bytes a₁ ++ [0xFF] ++ bytes b₁ =
      [0x12] ++ bytes a₂ ++ [0xFF] ++ bytes b₂ at h
  have h1 : ([0x12] ++ bytes a₁ ++ [0xFF]) ++ bytes b₁ =
      ([0x12] ++ bytes a₂ ++ [0xFF]) ++ bytes b₂ := by
    simpa only [List.append_assoc] using h
  have hlen : ([0x12] ++ bytes a₁ ++ [0xFF]).length = ([0x12] ++ bytes a₂ ++ [0xFF]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, bytes_length]
  obtain ⟨hleft, hright⟩ := List.append_inj h1 hlen
  have h2 : ([0x12] ++ bytes a₁) ++ [0xFF] = ([0x12] ++ bytes a₂) ++ [0xFF] := hleft
  have hlen2 : ([0x12] ++ bytes a₁).length = ([0x12] ++ bytes a₂).length := by
    simp only [List.length_append, List.length_cons, List.length_nil, bytes_length]
  obtain ⟨ha, _⟩ := List.append_inj h2 hlen2
  have ha' : bytes a₁ = bytes a₂ := by
    simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using ha
  exact ⟨hBytesInj ha', hBytesInj hright⟩

def openingLeaf {A D : Type} : {n : Nat} → Opening A D n → A
  | 0, .leaf a => a
  | _ + 1, .left child _ => openingLeaf child
  | _ + 1, .right _ child => openingLeaf child

theorem reads_leaf_or_node {n : Nat} (K : Bytes → State) (p : Opening Bytes State n)
    (a : Bytes) (ha : a ∈ p.reads AspisRR.BlitzB2cW2.node K) :
    a = openingLeaf p ∨ ∃ l r : State, a = AspisRR.BlitzB2cW2.node l r := by
  induction n with
  | zero =>
    cases p with
    | leaf x =>
      simp only [Opening.reads, List.mem_singleton] at ha
      exact Or.inl ha
  | succ n ih =>
    cases p with
    | left child sib =>
      simp only [Opening.reads, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact Or.inr ⟨_, _ , rfl⟩
      · exact ih child ha'
    | right sib child =>
      simp only [Opening.reads, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact Or.inr ⟨_, _, rfl⟩
      · exact ih child ha'

/-- Explicit formula for the earlier-below-root patch bound `B4`. -/
def B4Formula (calls : Nat) : ℚ :=
  (calls : ℚ) *
    ((calls * 120 : ℚ) * epsPProved +
     (3 * 264 : ℚ) * ((calls * 120 : ℚ) / (2 : ℚ)^256))

theorem B4Formula_eq (calls : Nat) :
    B4Formula calls =
      (calls : ℚ) *
        ((calls * 120 : ℚ) * (1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256) +
         (3 * 264 : ℚ) * ((calls * 120 : ℚ) / (2 : ℚ)^256)) := by
  unfold B4Formula
  rw [epsPProved_eq]

section Bound
variable {Draw : Type}
    (oracleOf : Draw → (Bytes → State))
    (mass : (Draw → Prop) → ℚ)
    (shownBy : Draw → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : Draw → Nat → List (Bytes × State × Nat))
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)

def LeafHitAt (owner : Nat) (d : Draw) : Prop :=
  ∃ addr, shownBy d owner addr ∧ rootShape addr ∧
    ∃ p ∈ (call d (oracleOf d) owner addr).ownPaths,
      openingLeaf p ∈ (patchesBeforeCall d owner).map Prod.fst

def NodeHitAt (owner : Nat) (d : Draw) : Prop :=
  ∃ addr, shownBy d owner addr ∧ rootShape addr ∧
    ∃ p ∈ (call d (oracleOf d) owner addr).ownPaths,
      ∃ l r : State, AspisRR.BlitzB2cW2.node l r ∈ p.reads AspisRR.BlitzB2cW2.node (call d (oracleOf d) owner addr).oracle ∧
        AspisRR.BlitzB2cW2.node l r ∈ (patchesBeforeCall d owner).map Prod.fst

theorem earlier_below_root_patch_bound
    (calls : Nat)
    (mass_mono : ∀ P Q : Draw → Prop, (∀ d, P d → Q d) → mass P ≤ mass Q)
    (mass_or_le : ∀ P Q : Draw → Prop, mass (fun d => P d ∨ Q d) ≤ mass P + mass Q)
    (mass_fin_exists_le : ∀ (P : Fin calls → Draw → Prop),
      mass (fun d => ∃ i : Fin calls, P i d) ≤ ∑ i : Fin calls, mass (P i))
    (hCallsBelow : ∀ d owner addr, shownBy d owner addr → owner < calls)
    (hLeafFresh : ∀ owner : Fin calls,
      mass (LeafHitAt oracleOf shownBy rootShape patchesBeforeCall call owner.val) ≤
        (calls * 120 : ℚ) * epsPProved)
    (hNodeFresh : ∀ owner : Fin calls,
      mass (NodeHitAt oracleOf shownBy rootShape patchesBeforeCall call owner.val) ≤
        (3 * 264 : ℚ) * ((calls * 120 : ℚ) / (2 : ℚ)^256)) :
    EarlierBelowRootPatchBound oracleOf mass shownBy rootShape patchesBeforeCall call (B4Formula calls) := by
  unfold EarlierBelowRootPatchBound
  have hcov : ∀ d,
      EarlierBelowRootPatchHit oracleOf shownBy rootShape patchesBeforeCall call d →
      ∃ i : Fin calls,
        LeafHitAt oracleOf shownBy rootShape patchesBeforeCall call i.val d ∨
        NodeHitAt oracleOf shownBy rootShape patchesBeforeCall call i.val d := by
    intro d ⟨owner, addr, hshown, hroot, hnot⟩
    have hlt : owner < calls := hCallsBelow d owner addr hshown
    simp only [NoEarlierBelowRootPatch, not_forall] at hnot
    obtain ⟨p, hp, a, ha, hne⟩ := hnot
    have hmem : a ∈ (patchesBeforeCall d owner).map Prod.fst :=
      mem_map_fst_of_findPatch_ne_none _ a hne
    rcases reads_leaf_or_node (call d (oracleOf d) owner addr).oracle p a ha with hleaf | ⟨l, r, hnode⟩
    · refine ⟨⟨owner, hlt⟩, Or.inl ⟨addr, hshown, hroot, p, hp, ?_⟩⟩
      rwa [← hleaf]
    · refine ⟨⟨owner, hlt⟩, Or.inr ⟨addr, hshown, hroot, p, hp, l, r, ?_, ?_⟩⟩
      · rwa [← hnode]
      · rwa [← hnode]
  calc mass (fun d => EarlierBelowRootPatchHit oracleOf shownBy rootShape patchesBeforeCall call d)
      ≤ mass (fun d => ∃ i : Fin calls,
          LeafHitAt oracleOf shownBy rootShape patchesBeforeCall call i.val d ∨
          NodeHitAt oracleOf shownBy rootShape patchesBeforeCall call i.val d) :=
        mass_mono _ _ hcov
    _ ≤ ∑ i : Fin calls, mass (fun d =>
          LeafHitAt oracleOf shownBy rootShape patchesBeforeCall call i.val d ∨
          NodeHitAt oracleOf shownBy rootShape patchesBeforeCall call i.val d) :=
        mass_fin_exists_le _
    _ ≤ ∑ i : Fin calls,
          (mass (LeafHitAt oracleOf shownBy rootShape patchesBeforeCall call i.val) +
           mass (NodeHitAt oracleOf shownBy rootShape patchesBeforeCall call i.val)) :=
        Finset.sum_le_sum fun i _ => mass_or_le _ _
    _ ≤ ∑ _i : Fin calls,
          ((calls * 120 : ℚ) * epsPProved +
           (3 * 264 : ℚ) * ((calls * 120 : ℚ) / (2 : ℚ)^256)) :=
        Finset.sum_le_sum fun i _ => add_le_add (hLeafFresh i) (hNodeFresh i)
    _ = B4Formula calls := by
        simp [B4Formula, Finset.sum_const, nsmul_eq_mul]; ring

end Bound

#print axioms mem_map_fst_of_findPatch_ne_none
#print axioms node_injective
#print axioms reads_leaf_or_node
#print axioms B4Formula_eq
#print axioms earlier_below_root_patch_bound
end ManySpend.Rpl.Root2
