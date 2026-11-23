import AspisRR206Stage

/-! Round 206, item 3 (probability part): the birthday term of one sampled tree.

For an installed table `st`, leaf addresses `a` and a tree, the vertices of the sampled tree
(`PartialTree.Samples a st tree`) carry values: an installed leaf carries its installed value
(fixed), a non-installed leaf and every internal node carries its own independent uniform cell.

* `vn a st tree s`: the values of the non-installed vertices (post-order); `vi a st tree`: the
  installed leaf values; `fc`, `ic`: their numbers.
* `A_F`: for a fixed list `W`, the mass that some non-installed vertex value lies in `W` is at most
  `fc * |W| / 2^256`.
* `bad_mass`: the mass of `Bad` ("two non-installed vertex values coincide, or one equals an
  installed leaf value") is at most `(fc (fc - 1) / 2 + fc * ic) / 2^256`: the pairs of vertices at
  least one of which carries a fresh cell. Coincidences among installed leaf values are not in
  `Bad`; they are a property of the table.
No program, table or tree is restricted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round206
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204 AspisRR.Round205
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem mean_comp_fst {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → ℚ) : mean (fun s : α × β => f s.1) = mean f := by
  rw [mean_prod (fun (x : α) (_ : β) => f x)]
  apply mean_congr
  intro x
  exact mean_const _

theorem mean_comp_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : β → ℚ) : mean (fun s : α × β => g s.2) = mean g := by
  rw [mean_prod (fun (_ : α) (y : β) => g y)]
  exact mean_const _

theorem mean_mem_le (L : List State) :
    mean (fun x : State => if x ∈ L then (1 : ℚ) else 0) ≤ (L.length : ℚ) / (2 : ℚ)^256 := by
  have sub : ∀ x : State, (if x ∈ L then (1 : ℚ) else 0) ≤
      (if ∃ q ∈ L.map bytes, bytes x = AspisRR.Round123.seedSuffix q then (1 : ℚ) else 0) := by
    intro x
    by_cases h : x ∈ L
    · have : ∃ q ∈ L.map bytes, bytes x = AspisRR.Round123.seedSuffix q := by
        refine ⟨bytes x, List.mem_map_of_mem h, ?_⟩
        simp [AspisRR.Round123.seedSuffix, bytes_length]
      rw [if_pos h, if_pos this]
    · rw [if_neg h]; split <;> norm_num
  refine le_trans (FS.mean_mono sub) ?_
  refine le_trans (AspisRR.Round123.list_seed_guess (L.map bytes)) ?_
  rw [List.length_map]

section Tree
variable (a : Nat → Bytes) (st : Table Bytes State)

def leafN : (v : Option State) → PartialTree.Cell v → List State
  | some _, _ => []
  | none, x => [x]

def leafI : Option State → List State
  | some w => [w]
  | none => []

def vn : (tree : Round176.HashTree) → PartialTree.Samples a st tree → List State
  | .leaf i, s => leafN (st (a i)) s
  | .node l r, s => vn l s.1 ++ vn r s.2.1 ++ [s.2.2]

def vi : Round176.HashTree → List State
  | .leaf i => leafI (st (a i))
  | .node l r => vi l ++ vi r

def fc : Round176.HashTree → Nat
  | .leaf i => if (st (a i)).isNone then 1 else 0
  | .node l r => fc l + fc r + 1

def ic : Round176.HashTree → Nat
  | .leaf i => if (st (a i)).isSome then 1 else 0
  | .node l r => ic l + ic r

theorem leafN_length (v : Option State) (x : PartialTree.Cell v) :
    (leafN v x).length = if v.isNone then 1 else 0 := by
  cases v with
  | some w => simp [leafN]
  | none =>
    simp only [Option.isNone_none, if_true]
    rfl

theorem vn_length : ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a st tree),
    (vn a st tree s).length = fc a st tree
  | .leaf i, s => by
    simp only [vn, fc]
    exact leafN_length _ s
  | .node l r, s => by
    simp only [vn, fc, List.length_append, List.length_singleton]
    rw [vn_length l s.1, vn_length r s.2.1]

theorem vi_length : ∀ tree : Round176.HashTree, (vi a st tree).length = ic a st tree
  | .leaf i => by
    simp only [vi, ic]
    cases h : st (a i) <;> simp [leafI]
  | .node l r => by
    simp only [vi, ic, List.length_append]
    rw [vi_length l, vi_length r]

theorem leaf_A (v : Option State) (W : List State) :
    mean (fun x : PartialTree.Cell v => if ∃ y ∈ leafN v x, y ∈ W then (1 : ℚ) else 0) ≤
      (if v.isNone then (W.length : ℚ) else 0) / (2 : ℚ)^256 := by
  cases v with
  | some w =>
    have e : (fun x : PartialTree.Cell (some w) =>
        if ∃ y ∈ leafN (some w) x, y ∈ W then (1 : ℚ) else 0) = fun _ => 0 := by
      funext x
      simp [leafN]
    rw [e, mean_const]
    simp
  | none =>
    have key : ∀ x : State, (if ∃ y ∈ leafN none x, y ∈ W then (1 : ℚ) else 0) ≤
        (if x ∈ W then (1 : ℚ) else 0) := by
      intro x
      by_cases hx : x ∈ W
      · rw [if_pos hx]; split <;> norm_num
      · have h1 : ¬ ∃ y ∈ leafN none x, y ∈ W := fun ⟨y, hy, hw⟩ =>
          hx (by rw [List.mem_singleton.mp hy] at hw; exact hw)
        rw [if_neg h1]; split <;> norm_num
    have h : mean (fun x : PartialTree.Cell none =>
        if ∃ y ∈ leafN none x, y ∈ W then (1 : ℚ) else 0) ≤
        mean (fun x : State => if x ∈ W then (1 : ℚ) else 0) :=
      FS.mean_mono (fun x => key x)
    refine le_trans h ?_
    simp only [Option.isNone_none, if_true]
    exact mean_mem_le W


theorem bad_split (vl vr il ir : List State) (x : State) :
    (¬ (vl ++ vr ++ [x]).Nodup ∨ ∃ y ∈ vl ++ vr ++ [x], y ∈ il ++ ir) →
    (¬ vl.Nodup ∨ ∃ y ∈ vl, y ∈ il) ∨ (¬ vr.Nodup ∨ ∃ y ∈ vr, y ∈ ir) ∨ (∃ y ∈ vl, y ∈ vr) ∨
      x ∈ vl ++ vr ∨ (∃ y ∈ vl, y ∈ ir) ∨ (∃ y ∈ vr, y ∈ il) ∨ x ∈ il ++ ir := by
  rintro (h | ⟨y, hy, hyi⟩)
  · by_contra hc
    apply h
    simp only [not_or, not_not, not_exists, not_and] at hc
    obtain ⟨⟨hl, -⟩, ⟨hr, -⟩, hlr, hx, -⟩ := hc
    simp only [List.nodup_append, List.nodup_cons, List.nodup_nil, List.mem_append,
      List.mem_singleton, List.not_mem_nil, not_false_eq_true, and_true, ne_eq]
    refine ⟨⟨hl, hr, fun a ha b hb hab => hlr a ha (hab ▸ hb)⟩, trivial, ?_⟩
    intro a ha b hb hab
    subst hb
    exact hx (hab ▸ List.mem_append.mpr ha)
  · simp only [List.mem_append, List.mem_singleton] at hy hyi
    rcases hy with (hy | hy) | hy
    · rcases hyi with hyi | hyi
      · exact Or.inl (Or.inr ⟨y, hy, hyi⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, hyi⟩))))
    · rcases hyi with hyi | hyi
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hy, hyi⟩)))))
      · exact Or.inr (Or.inl (Or.inr ⟨y, hy, hyi⟩))
    · subst hy
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa using hyi))))))


theorem ind_nonneg (P : Prop) [Decidable P] : (0 : ℚ) ≤ if P then 1 else 0 := by split <;> norm_num

theorem ind_le3 (P A B C : Prop) [Decidable P] [Decidable A] [Decidable B] [Decidable C] (h : P → A ∨ B ∨ C) :
    (if P then (1 : ℚ) else 0) ≤ (if A then (1 : ℚ) else 0) + (if B then (1 : ℚ) else 0) +
      (if C then (1 : ℚ) else 0) := by
  have nA := ind_nonneg A
  have nB := ind_nonneg B
  have nC := ind_nonneg C
  by_cases hp : P
  · rw [if_pos hp]
    rcases h hp with h | h | h
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
  · rw [if_neg hp]; linarith

theorem ind_le7 (P A B C D E F G : Prop) [Decidable P] [Decidable A] [Decidable B]
    [Decidable C] [Decidable D] [Decidable E] [Decidable F] [Decidable G] (h : P → A ∨ B ∨ C ∨ D ∨ E ∨ F ∨ G) :
    (if P then (1 : ℚ) else 0) ≤ (if A then (1 : ℚ) else 0) + (if B then (1 : ℚ) else 0) +
      (if C then (1 : ℚ) else 0) + (if D then (1 : ℚ) else 0) + (if E then (1 : ℚ) else 0) +
      (if F then (1 : ℚ) else 0) + (if G then (1 : ℚ) else 0) := by
  have nA := ind_nonneg A
  have nB := ind_nonneg B
  have nC := ind_nonneg C
  have nD := ind_nonneg D
  have nE := ind_nonneg E
  have nF := ind_nonneg F
  have nG := ind_nonneg G
  by_cases hp : P
  · rw [if_pos hp]
    rcases h hp with h | h | h | h | h | h | h
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
  · rw [if_neg hp]; linarith

theorem mean3 {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → ℚ) (g : β → ℚ) (h : State → ℚ) :
    mean (fun s : α × (β × State) => f s.1 + g s.2.1 + h s.2.2) = mean f + mean g + mean h := by
  have e1 : mean (fun s : α × (β × State) => f s.1) = mean f := mean_comp_fst f
  have e2 : mean (fun s : α × (β × State) => g s.2.1) = mean g := by
    have := mean_comp_snd (α := α) (fun t : β × State => g t.1)
    rw [this]
    exact mean_comp_fst g
  have e3 : mean (fun s : α × (β × State) => h s.2.2) = mean h := by
    have := mean_comp_snd (α := α) (fun t : β × State => h t.2)
    rw [this]
    exact mean_comp_snd h
  rw [mean_add', mean_add', e1, e2, e3]

theorem mean_assoc3 {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (F : α → β → State → ℚ) :
    mean (fun s : α × (β × State) => F s.1 s.2.1 s.2.2) =
      mean (fun x => mean (fun y => mean (fun z => F x y z))) := by
  rw [mean_prod (fun (x : α) (rest : β × State) => F x rest.1 rest.2)]
  apply mean_congr
  intro x
  exact mean_prod (fun (y : β) (z : State) => F x y z)

theorem mean_pair_le {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (G : α → β → ℚ) (c : ℚ) (h : ∀ x, mean (fun y => G x y) ≤ c) :
    mean (fun s : α × (β × State) => G s.1 s.2.1) ≤ c := by
  have e : mean (fun s : α × (β × State) => G s.1 s.2.1) =
      mean (fun x => mean (fun y => G x y)) := by
    rw [mean_prod (fun (x : α) (rest : β × State) => G x rest.1)]
    apply mean_congr
    intro x
    exact mean_comp_fst (fun y => G x y)
  rw [e]
  calc _ ≤ mean (fun _ : α => c) := FS.mean_mono h
    _ = c := mean_const _

theorem mean_own_le {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (G : α → β → State → ℚ) (c : ℚ) (h : ∀ x y, mean (fun z => G x y z) ≤ c) :
    mean (fun s : α × (β × State) => G s.1 s.2.1 s.2.2) ≤ c := by
  rw [mean_assoc3]
  calc _ ≤ mean (fun _ : α => c) := FS.mean_mono (fun x => by
        calc _ ≤ mean (fun _ : β => c) := FS.mean_mono (fun y => h x y)
          _ = c := mean_const _)
    _ = c := mean_const _

theorem A_F : ∀ (tree : Round176.HashTree) (W : List State),
    mean (fun s : PartialTree.Samples a st tree =>
      if ∃ y ∈ vn a st tree s, y ∈ W then (1 : ℚ) else 0) ≤
      ((fc a st tree : ℚ) * (W.length : ℚ)) / (2 : ℚ)^256
  | .leaf i, W => by
    have h := leaf_A (st (a i)) W
    simp only [vn, fc]
    refine le_trans h (le_of_eq ?_)
    by_cases hn : (st (a i)).isNone = true
    · simp [hn]
    · simp [hn]
  | .node l r, W => by
    have ihl := A_F l W
    have ihr := A_F r W
    have hz := mean_mem_le W
    show mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if ∃ y ∈ vn a st l s.1 ++ vn a st r s.2.1 ++ [s.2.2], y ∈ W then (1 : ℚ) else 0) ≤ _
    have pt : ∀ s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State),
        (if ∃ y ∈ vn a st l s.1 ++ vn a st r s.2.1 ++ [s.2.2], y ∈ W then (1 : ℚ) else 0) ≤
        (if ∃ y ∈ vn a st l s.1, y ∈ W then (1 : ℚ) else 0) +
        (if ∃ y ∈ vn a st r s.2.1, y ∈ W then (1 : ℚ) else 0) +
        (if s.2.2 ∈ W then (1 : ℚ) else 0) := by
      intro s
      refine ind_le3 _ _ _ _ ?_
      rintro ⟨y, hy, hw⟩
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with (hy | hy) | hy
      · exact Or.inl ⟨y, hy, hw⟩
      · exact Or.inr (Or.inl ⟨y, hy, hw⟩)
      · subst hy; exact Or.inr (Or.inr hw)
    refine le_trans (FS.mean_mono pt) ?_
    rw [mean3 (fun x : PartialTree.Samples a st l => if ∃ y ∈ vn a st l x, y ∈ W then (1 : ℚ) else 0)
      (fun x : PartialTree.Samples a st r => if ∃ y ∈ vn a st r x, y ∈ W then (1 : ℚ) else 0)
      (fun z : State => if z ∈ W then (1 : ℚ) else 0)]
    simp only [fc]
    push_cast
    have e : ((fc a st l : ℚ) + (fc a st r : ℚ) + 1) * (W.length : ℚ) / (2 : ℚ)^256 =
        (fc a st l : ℚ) * (W.length : ℚ) / (2 : ℚ)^256 +
        (fc a st r : ℚ) * (W.length : ℚ) / (2 : ℚ)^256 + (W.length : ℚ) / (2 : ℚ)^256 := by ring
    rw [e]
    exact add_le_add (add_le_add ihl ihr) hz


/-- Two non-installed vertex values coincide, or one equals an installed leaf value. -/
def Bad (tree : Round176.HashTree) (s : PartialTree.Samples a st tree) : Prop :=
  ¬ (vn a st tree s).Nodup ∨ ∃ y ∈ vn a st tree s, y ∈ vi a st tree

theorem leaf_not_bad (v : Option State) (x : PartialTree.Cell v) :
    ¬ (¬ (leafN v x).Nodup ∨ ∃ y ∈ leafN v x, y ∈ leafI v) := by
  cases v with
  | some w => simp [leafN, leafI]
  | none =>
    rintro (h | ⟨y, hy, hw⟩)
    · exact h (List.nodup_singleton _)
    · exact List.not_mem_nil hw

theorem bad_mass : ∀ tree : Round176.HashTree,
    mean (fun s : PartialTree.Samples a st tree => if Bad a st tree s then (1 : ℚ) else 0) ≤
      (((fc a st tree : ℚ) * ((fc a st tree : ℚ) - 1) / 2 + (fc a st tree : ℚ) * (ic a st tree : ℚ))) /
        (2 : ℚ)^256
  | .leaf i => by
    have z : (fun s : PartialTree.Samples a st (.leaf i) => if Bad a st (.leaf i) s then (1 : ℚ) else 0)
        = fun _ => 0 := by
      funext s
      exact if_neg (leaf_not_bad (st (a i)) s)
    rw [z, mean_const]
    simp only [fc, ic]
    by_cases hn : (st (a i)).isNone = true
    · have hs : (st (a i)).isSome = false := by
        cases h : st (a i) <;> simp_all
      simp [hn, hs]
    · have hs : (st (a i)).isSome = true := by
        cases h : st (a i) <;> simp_all
      simp [hn, hs]
  | .node l r => by
    have ihl := bad_mass l
    have ihr := bad_mass r
    show mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if Bad a st (.node l r) s then (1 : ℚ) else 0) ≤ _
    have pt : ∀ s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State),
        (if Bad a st (.node l r) s then (1 : ℚ) else 0) ≤
        (if Bad a st l s.1 then (1 : ℚ) else 0) + (if Bad a st r s.2.1 then (1 : ℚ) else 0) +
        (if ∃ y ∈ vn a st r s.2.1, y ∈ vn a st l s.1 then (1 : ℚ) else 0) +
        (if s.2.2 ∈ vn a st l s.1 ++ vn a st r s.2.1 then (1 : ℚ) else 0) +
        (if ∃ y ∈ vn a st l s.1, y ∈ vi a st r then (1 : ℚ) else 0) +
        (if ∃ y ∈ vn a st r s.2.1, y ∈ vi a st l then (1 : ℚ) else 0) +
        (if s.2.2 ∈ vi a st l ++ vi a st r then (1 : ℚ) else 0) := by
      intro s
      refine ind_le7 _ _ _ _ _ _ _ _ ?_
      intro hb
      have hs := bad_split (vn a st l s.1) (vn a st r s.2.1) (vi a st l) (vi a st r) s.2.2 hb
      rcases hs with h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · obtain ⟨y, hy, hw⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨y, hw, hy⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    refine le_trans (FS.mean_mono pt) ?_
    rw [mean_add', mean_add', mean_add', mean_add', mean_add', mean_add']
    have b1 : mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if Bad a st l s.1 then (1 : ℚ) else 0) ≤
        (((fc a st l : ℚ) * ((fc a st l : ℚ) - 1) / 2 + (fc a st l : ℚ) * (ic a st l : ℚ))) /
          (2 : ℚ)^256 := by
      rw [mean_comp_fst (fun x : PartialTree.Samples a st l => if Bad a st l x then (1 : ℚ) else 0)]
      exact ihl
    have b2 : mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if Bad a st r s.2.1 then (1 : ℚ) else 0) ≤
        (((fc a st r : ℚ) * ((fc a st r : ℚ) - 1) / 2 + (fc a st r : ℚ) * (ic a st r : ℚ))) /
          (2 : ℚ)^256 := by
      rw [mean_comp_snd (α := PartialTree.Samples a st l)
        (fun t : PartialTree.Samples a st r × State => if Bad a st r t.1 then (1 : ℚ) else 0),
        mean_comp_fst (fun x : PartialTree.Samples a st r => if Bad a st r x then (1 : ℚ) else 0)]
      exact ihr
    have b3 : mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if ∃ y ∈ vn a st r s.2.1, y ∈ vn a st l s.1 then (1 : ℚ) else 0) ≤
        (fc a st r : ℚ) * (fc a st l : ℚ) / (2 : ℚ)^256 := by
      refine mean_pair_le (fun (x : PartialTree.Samples a st l) (y : PartialTree.Samples a st r) =>
        if ∃ y1 ∈ vn a st r y, y1 ∈ vn a st l x then (1 : ℚ) else 0) _ (fun x => ?_)
      have := A_F a st r (vn a st l x)
      rw [vn_length] at this
      exact this
    have b4 : mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if s.2.2 ∈ vn a st l s.1 ++ vn a st r s.2.1 then (1 : ℚ) else 0) ≤
        ((fc a st l : ℚ) + (fc a st r : ℚ)) / (2 : ℚ)^256 := by
      refine mean_own_le (fun (x : PartialTree.Samples a st l) (y : PartialTree.Samples a st r)
        (z : State) => if z ∈ vn a st l x ++ vn a st r y then (1 : ℚ) else 0) _ (fun x y => ?_)
      have := mean_mem_le (vn a st l x ++ vn a st r y)
      rw [List.length_append, vn_length, vn_length] at this
      push_cast at this
      exact this
    have b5 : mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if ∃ y ∈ vn a st l s.1, y ∈ vi a st r then (1 : ℚ) else 0) ≤
        (fc a st l : ℚ) * (ic a st r : ℚ) / (2 : ℚ)^256 := by
      rw [mean_comp_fst (fun x : PartialTree.Samples a st l =>
        if ∃ y ∈ vn a st l x, y ∈ vi a st r then (1 : ℚ) else 0)]
      have := A_F a st l (vi a st r)
      rw [vi_length] at this
      exact this
    have b6 : mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if ∃ y ∈ vn a st r s.2.1, y ∈ vi a st l then (1 : ℚ) else 0) ≤
        (fc a st r : ℚ) * (ic a st l : ℚ) / (2 : ℚ)^256 := by
      rw [mean_comp_snd (α := PartialTree.Samples a st l)
        (fun t : PartialTree.Samples a st r × State =>
          if ∃ y ∈ vn a st r t.1, y ∈ vi a st l then (1 : ℚ) else 0),
        mean_comp_fst (fun x : PartialTree.Samples a st r =>
          if ∃ y ∈ vn a st r x, y ∈ vi a st l then (1 : ℚ) else 0)]
      have := A_F a st r (vi a st l)
      rw [vi_length] at this
      exact this
    have b7 : mean (fun s : PartialTree.Samples a st l × (PartialTree.Samples a st r × State) =>
        if s.2.2 ∈ vi a st l ++ vi a st r then (1 : ℚ) else 0) ≤
        ((ic a st l : ℚ) + (ic a st r : ℚ)) / (2 : ℚ)^256 := by
      rw [mean_comp_snd (α := PartialTree.Samples a st l)
        (fun t : PartialTree.Samples a st r × State =>
          if t.2 ∈ vi a st l ++ vi a st r then (1 : ℚ) else 0),
        mean_comp_snd (α := PartialTree.Samples a st r)
          (fun z : State => if z ∈ vi a st l ++ vi a st r then (1 : ℚ) else 0)]
      have := mean_mem_le (vi a st l ++ vi a st r)
      rw [List.length_append, vi_length, vi_length] at this
      push_cast at this
      exact this
    simp only [fc, ic]
    push_cast
    have e : ((fc a st l : ℚ) + (fc a st r : ℚ) + 1) * ((fc a st l : ℚ) + (fc a st r : ℚ) + 1 - 1) / 2 +
        ((fc a st l : ℚ) + (fc a st r : ℚ) + 1) * ((ic a st l : ℚ) + (ic a st r : ℚ)) =
        ((fc a st l : ℚ) * ((fc a st l : ℚ) - 1) / 2 + (fc a st l : ℚ) * (ic a st l : ℚ)) +
        ((fc a st r : ℚ) * ((fc a st r : ℚ) - 1) / 2 + (fc a st r : ℚ) * (ic a st r : ℚ)) +
        ((fc a st r : ℚ) * (fc a st l : ℚ) + ((fc a st l : ℚ) + (fc a st r : ℚ)) +
          (fc a st l : ℚ) * (ic a st r : ℚ) + (fc a st r : ℚ) * (ic a st l : ℚ) +
          ((ic a st l : ℚ) + (ic a st r : ℚ))) := by ring
    rw [e, add_div, add_div, add_div, add_div, add_div, add_div]
    linarith

end Tree
#print axioms leaf_A
#print axioms bad_split
#print axioms A_F
#print axioms bad_mass
end AspisRR.Round206
end
