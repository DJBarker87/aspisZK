import AspisRR206AliasL

/-! Round 206, item 3: the alias term on the complete staged oracle.

`ALterm C tau H m labels` (round 206 `Stage`) is the mass over the independent tree cells of "an
address occurs twice in the tree log". For good tape and injective salts:

* `alias_pointwise`: at the labels of `lb`, it is at most the indicator that the block `lb m` of
  hidden labels of call `m` is not injective, plus `Pal / 2^256`, where `Pal` counts the pairs of
  vertices of the tree of call `m` at least one of which carries a fresh cell
  (`fc (fc - 1) / 2 + fc * ic` at `fc = 262145` non-installed vertices, `ic = 262142` installed
  leaves; `bad_mass`).
* `alias_mass`: the average over the tape-and-salt coordinates and the labels is at most
  `C(262142, 2) / 2^256 + Pal / 2^256`, for every background oracle `H`.
The alias is a coincidence of two vertex values of the sampled tree; it is not an event of
`Round170.Collision` of the run on a complete oracle. No restriction on what the adversary
submits or queries. -/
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

section Counts
variable (a : Nat → Bytes) (st : Table Bytes State)

theorem vi_eq : ∀ tree : Round176.HashTree,
    vi a st tree = tree.leaves.filterMap (fun p => st (a p))
  | .leaf i => by
    simp only [vi, Round176.HashTree.leaves]
    cases h : st (a i) <;> simp [leafI, h]
  | .node l r => by
    simp only [vi, Round176.HashTree.leaves, List.filterMap_append]
    rw [vi_eq l, vi_eq r]

theorem fc_eq : ∀ tree : Round176.HashTree,
    fc a st tree = (tree.leaves.filter (fun p => (st (a p)).isNone)).length + internal tree
  | .leaf i => by
    simp only [fc, Round176.HashTree.leaves, internal]
    by_cases h : (st (a i)).isNone = true <;> simp [h]
  | .node l r => by
    simp only [fc, Round176.HashTree.leaves, internal, List.filter_append, List.length_append]
    rw [fc_eq l, fc_eq r]
    omega

theorem ic_eq : ∀ tree : Round176.HashTree,
    ic a st tree = (tree.leaves.filter (fun p => (st (a p)).isSome)).length
  | .leaf i => by
    simp only [ic, Round176.HashTree.leaves]
    by_cases h : (st (a i)).isSome = true <;> simp [h]
  | .node l r => by
    simp only [ic, Round176.HashTree.leaves, List.filter_append, List.length_append]
    rw [ic_eq l, ic_eq r]

end Counts

/-- The number of pairs counted by `bad_mass` at `fc = 262145`, `ic = 262142`. -/
def Pal : ℚ := (262145 : ℚ) * ((262145 : ℚ) - 1) / 2 + (262145 : ℚ) * (262142 : ℚ)

section Alias
variable {n : Nat} (C : CampN n) (τ : Fin n → Coord) (H : Bytes → State) (m : Fin n)

theorem alias_facts (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) :
    TT.leaves.Nodup ∧
    (∀ p ∈ TT.leaves, ∀ q ∈ TT.leaves, aOf C τ H m lb p = aOf C τ H m lb q → p = q) ∧
    (∀ p ∈ TT.leaves, (aOf C τ H m lb p).length ≠ 65) ∧
    (TT.leaves.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isNone)).length ≤ 2 ∧
    (TT.leaves.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isSome)).length ≤
      262142 := by
  have hlt : ∀ p ∈ TT.leaves, p < 262144 := fun p hp => AspisRR.Round186.perfect18_leaves p hp
  have ha : ∀ (p : Nat) (hp : p < 262144), aOf C τ H m lb p = LA ((τ m).2 ⟨p, hp⟩) :=
    fun p hp => aOf_leaf C τ H m hg inj lb ⟨p, hp⟩
  have hnd : TT.leaves.Nodup := AspisRR.Round176.HashTree.perfect_leaves_nodup 18 0
  refine ⟨hnd, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq e
    rw [ha p (hlt p hp), ha q (hlt q hq)] at e
    have e2 := LA_injective e
    rw [← vals_eq τ m ⟨p, hlt p hp⟩, ← vals_eq τ m ⟨q, hlt q hq⟩] at e2
    have e3 := inj e2
    have := congrArg Prod.snd (finProdFinEquiv.injective e3)
    exact congrArg Fin.val this
  · intro p hp
    rw [ha p (hlt p hp), LA_length]
    omega
  · have hsub : (TT.leaves.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isNone)) ⊆
        [0, 1] := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      have hx3 : x < 2 := by
        by_contra h2
        have := lookup_hidden τ inj (labsOf lb) m ⟨x, hlt x hx1⟩ (by show 2 ≤ x; omega)
        rw [ha x (hlt x hx1)] at hx2
        simp [this] at hx2
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      omega
    have hnd' := hnd.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isNone)
    exact (List.subperm_of_subset hnd' hsub).length_le
  · have hsub : (TT.leaves.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isSome)) ⊆
        List.range' 2 262142 := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      have hx3 : 2 ≤ x := by
        by_contra h2
        have := lookup_none τ inj (labsOf lb) m ⟨x, hlt x hx1⟩ (by show x < 2; omega)
        rw [ha x (hlt x hx1)] at hx2
        simp [this] at hx2
      have := hlt x hx1
      rw [List.mem_range'_1]
      omega
    have hnd' := hnd.filter (fun p => (stagedTau τ (labsOf lb) (aOf C τ H m lb p)).isSome)
    have := (List.subperm_of_subset hnd' hsub).length_le
    simpa using this

theorem vi_nodup (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) (hlb : Function.Injective (lb m)) :
    (vi (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT).Nodup := by
  have hlt : ∀ p ∈ TT.leaves, p < 262144 := fun p hp => AspisRR.Round186.perfect18_leaves p hp
  have ha : ∀ (p : Nat) (hp : p < 262144), aOf C τ H m lb p = LA ((τ m).2 ⟨p, hp⟩) :=
    fun p hp => aOf_leaf C τ H m hg inj lb ⟨p, hp⟩
  have hnd : TT.leaves.Nodup := AspisRR.Round176.HashTree.perfect_leaves_nodup 18 0
  rw [vi_eq, List.Nodup, List.pairwise_filterMap]
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro p q hp hq hpq b hb b' hb' hbb
  have hp' := hlt p hp
  have hq' := hlt q hq
  rw [ha p hp'] at hb
  rw [ha q hq'] at hb'
  by_cases h2 : 2 ≤ p
  · by_cases h3 : 2 ≤ q
    · rw [lookup_hidden τ inj (labsOf lb) m ⟨p, hp'⟩ h2, Option.some.injEq] at hb
      rw [lookup_hidden τ inj (labsOf lb) m ⟨q, hq'⟩ h3, Option.some.injEq] at hb'
      subst hb
      subst hb'
      rw [labsOf_hidden, labsOf_hidden] at hbb
      have := hlb hbb
      apply hpq
      have := congrArg Fin.val this
      simp only at this
      omega
    · rw [lookup_none τ inj (labsOf lb) m ⟨q, hq'⟩ (by show q < 2; omega)] at hb'
      simp at hb'
  · rw [lookup_none τ inj (labsOf lb) m ⟨p, hp'⟩ (by show p < 2; omega)] at hb
    simp at hb


theorem Pal_nonneg : 0 ≤ Pal := by unfold Pal; norm_num

theorem P_mono (f i : ℚ) (hf0 : 0 ≤ f) (hf : f ≤ 262145) (hi0 : 0 ≤ i) (hi : i ≤ 262142) :
    f * (f - 1) / 2 + f * i ≤ Pal := by
  unfold Pal
  nlinarith [mul_nonneg (sub_nonneg.2 hf) (by linarith : (0 : ℚ) ≤ 262145 + f - 1),
    mul_nonneg hf0 (sub_nonneg.2 hi), mul_nonneg (sub_nonneg.2 hf) hi0]

theorem alias_pointwise (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) :
    ALterm C τ H m (labsOf lb) ≤
      (if ¬ Function.Injective (lb m) then (1 : ℚ) else 0) + Pal / (2 : ℚ)^256 := by
  obtain ⟨hnd, hinj, hlen, hfc, hic⟩ := alias_facts C τ H m hg inj lb
  show mean (fun s : PartialTree.Samples (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT =>
      if ALe (aOf C τ H m lb) (stagedTau τ (labsOf lb)) s then (1 : ℚ) else 0) ≤ _
  have pt : ∀ s : PartialTree.Samples (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT,
      (if ALe (aOf C τ H m lb) (stagedTau τ (labsOf lb)) s then (1 : ℚ) else 0) ≤
      (if ¬ (vi (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT).Nodup then (1 : ℚ) else 0) +
      (if Bad (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT s then (1 : ℚ) else 0) := by
    intro s
    have h3 := ind_le3 (ALe (aOf C τ H m lb) (stagedTau τ (labsOf lb)) s)
      (¬ (vi (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT).Nodup)
      (Bad (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT s) False (fun h => by
        rcases alias_bad (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT hnd hinj hlen s h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h))
    simpa using h3
  refine le_trans (FS.mean_mono pt) ?_
  rw [mean_add', mean_const]
  refine add_le_add ?_ ?_
  · by_cases hlb : Function.Injective (lb m)
    · have := vi_nodup C τ H m hg inj lb hlb
      rw [if_neg (fun h => h this), if_neg (fun h => h hlb)]
    · rw [if_pos hlb]
      split <;> norm_num
  · refine le_trans (bad_mass (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT) ?_
    have e1 : fc (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT ≤ 262145 := by
      rw [fc_eq]
      have : internal TT = 262143 := AspisRR.Round186.perfect18_internal
      omega
    have e2 : ic (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT ≤ 262142 := by
      rw [ic_eq]; exact hic
    have f1 : ((fc (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT : Nat) : ℚ) ≤ 262145 := by
      exact_mod_cast e1
    have i1 : ((ic (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT : Nat) : ℚ) ≤ 262142 := by
      exact_mod_cast e2
    have f0 : (0 : ℚ) ≤ ((fc (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT : Nat) : ℚ) :=
      Nat.cast_nonneg _
    have i0 : (0 : ℚ) ≤ ((ic (aOf C τ H m lb) (stagedTau τ (labsOf lb)) TT : Nat) : ℚ) :=
      Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (P_mono _ _ f0 f1 i0 i1) (by positivity)

theorem alias_mass :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => ALterm C τ H m labels) else 0) ≤
      Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256 := by
  have hnz : (0 : ℚ) ≤ Round160.duplicateEps 262142 := by
    unfold Round160.duplicateEps; positivity
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => ALterm C τ H m labels) else 0) ≤
      Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256 := by
    intro τ
    have hP : (0 : ℚ) ≤ Pal / (2 : ℚ)^256 := by
      have := Pal_nonneg; positivity
    by_cases gi : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
    · rw [if_pos gi]
      rw [← mean_equiv (labEquiv n) (fun labels : Fin (Bc n) → State => ALterm C τ H m labels)]
      have s1 : mean (fun lb : Fin n → Fin 262142 → State => ALterm C τ H m (labEquiv n lb)) ≤
          mean (fun lb : Fin n → Fin 262142 → State =>
            (if ¬ Function.Injective (lb m) then (1 : ℚ) else 0) + Pal / (2 : ℚ)^256) :=
        FS.mean_mono (fun lb => alias_pointwise C τ H m gi.1 gi.2 lb)
      refine le_trans s1 ?_
      rw [mean_add', mean_const]
      refine add_le_add ?_ le_rfl
      have e := mp_coord (I := Fin n) (A := Fin 262142 → State) m
        (fun c : Fin 262142 → State => if ¬ Function.Injective c then (1 : ℚ) else 0)
      refine le_trans (le_of_eq e) ?_
      exact AspisRR.Round166.noninjective_salt_bound 262142
    · rw [if_neg gi]
      linarith
  calc _ ≤ mean (fun _ : Fin n → Coord => Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256) :=
        FS.mean_mono pt
    _ = _ := mean_const _

#print axioms vi_eq
#print axioms fc_eq
#print axioms ic_eq
#print axioms alias_facts
#print axioms vi_nodup
#print axioms alias_pointwise
#print axioms alias_mass
end Alias
end AspisRR.Round206
end
