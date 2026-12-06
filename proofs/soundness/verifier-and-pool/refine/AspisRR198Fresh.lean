import AspisRR198Phase

/-! Round 198, item 2: freshness of the hidden labels of call `m` against the view before
call `m`. On the staged oracle (round 198 `Kst`: derivation answers and hidden labels
pre-sampled), the hidden labels of call `m` are the `262142` coordinates of its label
block. For every campaign, tape with distinct seeds, injective salts and background
oracle:

* `Kst_block_agree`: two label vectors that differ only in the block of call `m` give the
  same staged answer at every address that is not a hidden leaf address `LA ((tau m).2 p)`,
  `2 <= p`, of call `m`.
* `view_ref`: if no entry of the view before call `m` has such an address as its input
  (`TouchLab`), the view equals the view under the label vector whose call-`m` block is
  zero (`viewRef`), which does not depend on the block.
* `fresh_labels`: for every nonnegative `G` of the view and the label block, the mean of
  `G (view) (block m)` over the uniform labels, restricted to the labels with no touch, is
  at most the mean of the mean over a fresh uniform block of `G (viewRef) block`. So given
  the view, on the event that the view has not read the block, the block is uniform and
  independent of it. `fresh_labels_flat` is the same over `Fin (Bc n) -> State`, the
  carrier of round 197.
The event `TouchLab` is stated over every entry of the view (every origin); charging it
(adversary origin: round 195 arm B; sampler origin: widths; honest simulator origin of earlier
calls) is not done here. No restriction on the adversary's queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round198
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-! ### Label blocks -/

/-- The flat hidden labels of a vector of per-call blocks. -/
def labsOf {n : Nat} (lb : Fin n → Fin 262142 → State) : Fin (Bc n) → State :=
  fun j => lb ⟨j.val / 262142, by have : j.val < n * 262142 := j.isLt; omega⟩
    ⟨j.val % 262142, Nat.mod_lt _ (by norm_num)⟩

theorem labsOf_hidden {n : Nat} (lb : Fin n → Fin 262142 → State) (a : Fin n) (p : Fin KK)
    (h : 2 ≤ p.val) :
    labsOf lb (AspisRR.Round197.hiddenN n a p h) = lb a ⟨p.val - 2, by
      have : p.val < 262144 := p.isLt
      omega⟩ := by
  have key : ∀ (x : Fin n) (y : Fin 262142), x = a →
      y = (⟨p.val - 2, by have : p.val < 262144 := p.isLt; omega⟩ : Fin 262142) →
      lb x y = lb a ⟨p.val - 2, by have : p.val < 262144 := p.isLt; omega⟩ := by
    rintro x y rfl rfl; rfl
  apply key
  · apply Fin.ext
    show (a.val * 262142 + (p.val - 2)) / 262142 = a.val
    have : p.val < 262144 := p.isLt
    omega
  · apply Fin.ext
    show (a.val * 262142 + (p.val - 2)) % 262142 = p.val - 2
    have : p.val < 262144 := p.isLt
    omega

/-- Per-call blocks of labels are the flat labels. -/
def labEquiv (n : Nat) : (Fin n → Fin 262142 → State) ≃ (Fin (Bc n) → State) where
  toFun := labsOf
  invFun labels := fun a q => labels ⟨a.val * 262142 + q.val, by
    have := a.isLt
    have := q.isLt
    show a.val * 262142 + q.val < n * 262142
    omega⟩
  left_inv lb := by
    funext a q
    have key : ∀ (x : Fin n) (y : Fin 262142), x = a → y = q → lb x y = lb a q := by
      rintro x y rfl rfl; rfl
    apply key
    · apply Fin.ext
      show (a.val * 262142 + q.val) / 262142 = a.val
      have := q.isLt
      omega
    · apply Fin.ext
      show (a.val * 262142 + q.val) % 262142 = q.val
      have := q.isLt
      omega
  right_inv labels := by
    funext j
    show labels _ = labels j
    congr 1
    apply Fin.ext
    show j.val / 262142 * 262142 + j.val % 262142 = j.val
    omega

theorem labEquiv_apply {n : Nat} (lb : Fin n → Fin 262142 → State) :
    labEquiv n lb = labsOf lb := rfl

/-! ### The staged oracle on label blocks -/

section Fixed
variable {n : Nat} (C : CampN n) (τ : Fin n → Coord)
  (H : Bytes → State) (m : Fin n)

/-- The staged oracle of a vector of label blocks. -/
def Kl (lb : Fin n → Fin 262142 → State) : Bytes → State :=
  Kst τ (labsOf lb) H

/-- The event that the view before call `m` has read a hidden leaf address of call `m`. -/
def TouchLab (lb : Fin n → Fin 262142 → State) : Prop :=
  ∃ e ∈ (viewN (tapeOf τ) (Kl τ H lb) C m.val).1, ∃ p : Fin KK, 2 ≤ p.val ∧
    e.1 = LA ((τ m).2 p)

/-- The view before call `m` under the labels with block `m` zeroed. -/
def viewRef (lb : Fin n → Fin 262142 → State) :
    List (Bytes × State) × List VisitTrace.Origin :=
  viewN (tapeOf τ) (Kl τ H (Function.update lb m (fun _ => 0))) C m.val

theorem viewRef_update (lb : Fin n → Fin 262142 → State) (c : Fin 262142 → State) :
    viewRef C τ H m (Function.update lb m c) = viewRef C τ H m lb := by
  unfold viewRef
  rw [Function.update_idem]

theorem Kst_block_agree (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (lb : Fin n → Fin 262142 → State)
    (c : Fin 262142 → State) (x : Bytes)
    (off : ∀ p : Fin KK, 2 ≤ p.val → x ≠ LA ((τ m).2 p)) :
    Kl τ H (Function.update lb m c) x = Kl τ H lb x := by
  unfold Kl Kst stagedTau
  by_cases hx : ∃ j : Fin (Bc n), hidAddr n (tauEquiv n τ).2 j = x
  · obtain ⟨j, rfl⟩ := hx
    have a1 := (staged_answers (tapeOf τ) hg (tauEquiv n τ).2 inj
      (labsOf (Function.update lb m c)) H).2 j
    have a2 := (staged_answers (tapeOf τ) hg (tauEquiv n τ).2 inj (labsOf lb) H).2 j
    rw [a1, a2]
    have jm : (⟨j.val / 262142, by have : j.val < n * 262142 := j.isLt; omega⟩ : Fin n) ≠ m := by
      intro e
      apply off ⟨j.val % 262142 + 2, by show _ < 262144; omega⟩ (by simp)
      have hc : hcN n j = finProdFinEquiv (m, ⟨j.val % 262142 + 2, by show _ < 262144; omega⟩) := by
        unfold hcN
        rw [e]
      have : (tauEquiv n τ).2 (hcN n j) = (τ m).2 ⟨j.val % 262142 + 2, by show _ < 262144; omega⟩ := by
        rw [hc, vals_eq]
      unfold hidAddr
      rw [this]
    simp only [labsOf]
    rw [Function.update_of_ne jm]
  · push_neg at hx
    have t1 : stagedT n (tapeOf τ) (tauEquiv n τ).2 (labsOf (Function.update lb m c)) x =
        stagedT n (tapeOf τ) (tauEquiv n τ).2 (labsOf lb) x := by
      unfold stagedT
      rw [Round102.install_outside _ _ _ x (fun j => hx j),
        Round102.install_outside _ _ _ x (fun j => hx j)]
    unfold stagedT at t1
    cases h : (Round102.install (hidAddr n (tauEquiv n τ).2) (labsOf lb)
        (Round102.install (addrFin (tapeOf τ)) (tauEquiv n τ).2 emptyTable)) x with
    | none =>
      rw [h] at t1
      unfold stagedT
      rw [complete_missing _ H x h, complete_missing _ H x t1]
    | some a =>
      rw [h] at t1
      unfold stagedT
      rw [complete_cached _ H x a h, complete_cached _ H x a t1]

theorem view_ref (D : LiteralByteProtocol.Decoder) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (lb : Fin n → Fin 262142 → State)
    (nt : ¬ TouchLab C τ H m lb) :
    viewN (tapeOf τ) (Kl τ H lb) C m.val = viewRef C τ H m lb := by
  unfold viewRef
  apply viewN_oracle (tapeOf τ) (tapeOf τ) _ _ C m.val (fun _ _ => rfl)
  intro e he
  have cons := view_consistent (tapeOf τ) C D (Kl τ H lb) m.val e he
  have off : ∀ p : Fin KK, 2 ≤ p.val → e.1 ≠ LA ((τ m).2 p) :=
    fun p hp eq => nt ⟨e, he, p, hp, eq⟩
  rw [Kst_block_agree τ H m hg inj lb _ e.1 off, cons]

theorem fresh_labels (D : LiteralByteProtocol.Decoder) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2)
    (G : (List (Bytes × State) × List VisitTrace.Origin) → (Fin 262142 → State) → ℚ)
    (G0 : ∀ v b, 0 ≤ G v b) :
    mean (fun lb : Fin n → Fin 262142 → State =>
      if ¬ TouchLab C τ H m lb then
        G (viewN (tapeOf τ) (Kl τ H lb) C m.val) (lb m) else 0) ≤
    mean (fun lb : Fin n → Fin 262142 → State =>
      mean (fun c : Fin 262142 → State => G (viewRef C τ H m lb) c)) := by
  have pt : ∀ lb : Fin n → Fin 262142 → State,
      (if ¬ TouchLab C τ H m lb then
        G (viewN (tapeOf τ) (Kl τ H lb) C m.val) (lb m) else 0) ≤
      G (viewRef C τ H m lb) (lb m) := by
    intro lb
    by_cases h : TouchLab C τ H m lb
    · rw [if_neg (not_not.mpr h)]
      exact G0 _ _
    · rw [if_pos h, view_ref C τ H m D hg inj lb h]
  refine le_trans (FS.mean_mono pt) (le_of_eq ?_)
  exact mean_split_coord m (fun lb => viewRef C τ H m lb)
    (fun lb c => viewRef_update C τ H m lb c) G

end Fixed

/-- The same on the flat label carrier of round 197. -/
theorem fresh_labels_flat {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (H : Bytes → State) (m : Fin n) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2)
    (F : (List (Bytes × State) × List VisitTrace.Origin) → (Fin 262142 → State) → ℚ)
    (F0 : ∀ v b, 0 ≤ F v b) :
    mean (fun labels : Fin (Bc n) → State =>
      if ¬ (∃ e ∈ (viewN (tapeOf τ) (Kst τ labels H) C m.val).1, ∃ p : Fin KK, 2 ≤ p.val ∧
          e.1 = LA ((τ m).2 p)) then
        F (viewN (tapeOf τ) (Kst τ labels H) C m.val)
          ((labEquiv n).symm labels m) else 0) ≤
    mean (fun lb : Fin n → Fin 262142 → State =>
      mean (fun c : Fin 262142 → State => F (viewRef C τ H m lb) c)) := by
  have e := mean_equiv (labEquiv n)
    (fun labels : Fin (Bc n) → State =>
      if ¬ (∃ e ∈ (viewN (tapeOf τ) (Kst τ labels H) C m.val).1, ∃ p : Fin KK, 2 ≤ p.val ∧
          e.1 = LA ((τ m).2 p)) then
        F (viewN (tapeOf τ) (Kst τ labels H) C m.val)
          ((labEquiv n).symm labels m) else 0)
  rw [← e]
  have := fresh_labels C τ H m D hg inj F F0
  refine le_trans (le_of_eq ?_) this
  apply mean_congr
  intro lb
  rw [Equiv.symm_apply_apply]
  exact if_congr Iff.rfl rfl rfl

#print axioms labsOf_hidden
#print axioms labEquiv
#print axioms viewRef_update
#print axioms Kst_block_agree
#print axioms view_ref
#print axioms fresh_labels
#print axioms fresh_labels_flat
end AspisRR.Round198
end
