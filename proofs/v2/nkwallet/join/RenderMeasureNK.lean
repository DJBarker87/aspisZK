import nkwallet.join.RenderHybridNK
import B12P14Measure

/-!
# NK Bad-Event Measure Bounds (`B1NK..B4eNK`), `TrialsFourNK`, and `goodIdealNK_compl_bound` (`B12P14MeasureNK`)

Ports `B12Adaptivity.lean` (NK-specific parts) and `B12P14Measure.lean` to the `V2-PIN-8` /
`NKSPLIT` layout driven purely by the certified NK rank guard `check12NK` (`fourNK`,
`ColumnsNK.passes`, `GuardSZ.failure12NK`).

Provides:
1. `report8NK_congr_disclosed`, `report8NK_indep_undisclosed_child`, `report8NK_indep_nonwin_root`,
   `report8NK_deepAgreeNK`, `report8SkipNK`, `report8SkipNK_indep_hashAt`, and
   `report8NK_two_outcomes`.
2. `traceIdealOverrideNK` and its prefix-agreement / independence / equality lemmas.
3. `reachNK`, `reachNK_fresh`, `reachNK_next`, `attemptLiveNK_prob_allWords`, and
   `attemptLiveNK_prob` proved directly from `GuardSZ.failure12NK` (`≤ (Trial.Four.cost)^i`).
4. Explicit adaptive measure bounds `prob_B1NK`, `prob_B2NK`, `prob_B3AtNK`, `prob_B3NK`,
   `prob_B4aNK`, `prob_B4bNK`, `prob_B4cNK`, `prob_B4dNK`, and `prob_B4eNK`.
5. Concrete `trialsFourNK : TrialsFourNK (CoinsForNK n r) n r e (publishHitNK ...)` discharging
   `prob_publishHitNK : chance μ (publishHitNK ...) ≤ publicationNK n r` via `publishFourNK`,
   `prob_pathHitNK : chance μ (pathHitNK ...) ≤ treeCostNK n r`, and
   `goodIdealNK_compl_bound : chance μ (¬ GoodIdealNK ...) ≤ publicationNK n r + treeCostNK n r`.
-/

noncomputable section
namespace V2.NKWallet.Join.RenderMeasureNK

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Mask.MatchNK V2.NKWallet.Join.RenderInjectNK V2.NKWallet.Join.RealArithInstanceNK
open V2.NKWallet.Join.RenderFrontierNK V2.NKWallet.Join.RenderHybridNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩
local notation "node5" => V2.ZK5.Honest.Trial.Domain.node

attribute [local irreducible] coeffRelationNK baseNK check12NK check12NK3
  freeMapNK V2.ZK5.Concrete.full blocksNK correctedNK displacementNK messageNK openingsNK
  V2.ZK3.Hybrid.Lazy.Forest.tapes PrivateDraws.baseWord PrivateDraws.pairRead
  V2.ZK5.Honest.Trial.pointsOf renderPaymentNK

/-! ## 1. Deep-leaf symmetry, `report8NK` congruence, `report8SkipNK`, and two-outcome lemma -/

theorem left_right_deep_iff_nk (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8)
    (t : Fin 3) (qp : Parent) :
    isDeepLeafNK e x (treeAt i t (Forest.left qp)) ↔
      isDeepLeafNK e x (treeAt i t (Forest.right qp)) := by
  constructor
  · rintro ⟨i', t', uL, heq, hnf⟩
    have h1 := Prod.mk.inj (Sum.inl.inj heq)
    rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
    have hLv : (Forest.left qp).val = (vertex (.inl uL)).val := congrArg Fin.val h1.2
    rw [vertex_inl_val] at hLv
    simp only [Forest.left] at hLv
    have hq : N / 2 - 1 ≤ qp.val := by unfold N at *; omega
    obtain ⟨uR, hR⟩ := (right_is_leaf_iff qp).mpr hq
    have hRv : (Forest.right qp).val = (vertex (.inl uR)).val := congrArg Fin.val hR
    rw [vertex_inl_val] at hRv
    simp only [Forest.right] at hRv
    refine ⟨i, t, uR, by rw [hR], fun ⟨hw, q, hq', l, hl, hdiv⟩ => ?_⟩
    have hsame : uL.val / 2 = uR.val / 2 := by unfold N at *; omega
    exact hnf ⟨hw, q, hq', l, hl, hdiv.trans hsame.symm⟩
  · rintro ⟨i', t', uR, heq, hnf⟩
    have h1 := Prod.mk.inj (Sum.inl.inj heq)
    rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
    have hRv : (Forest.right qp).val = (vertex (.inl uR)).val := congrArg Fin.val h1.2
    rw [vertex_inl_val] at hRv
    simp only [Forest.right] at hRv
    have hq : N / 2 - 1 ≤ qp.val := by unfold N at *; omega
    obtain ⟨uL, hL⟩ := (left_is_leaf_iff qp).mpr hq
    have hLv : (Forest.left qp).val = (vertex (.inl uL)).val := congrArg Fin.val hL
    rw [vertex_inl_val] at hLv
    simp only [Forest.left] at hLv
    refine ⟨i, t, uL, by rw [hL], fun ⟨hw, q, hq', l, hl, hdiv⟩ => ?_⟩
    have hsame : uL.val / 2 = uR.val / 2 := by unfold N at *; omega
    exact hnf ⟨hw, q, hq', l, hl, hdiv.trans hsame⟩

theorem disclose_not_deepLeaf_nk (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8)
    (hwon : wonAttemptNK e x i) (q : V2.Sound.Sample)
    (hq : chooseSet ((byQuery x).1 i).2.2.1.2 = some q) (j : Event)
    (hd : disclose i q j) : ¬ isDeepLeafNK e x j := by
  rintro ⟨i', t, u, rfl, hnf⟩
  have h1 : i' = i := hd.1
  subst i'
  obtain ⟨l, hl, hloc⟩ := disclose_leaf_eq i q t u hd
  exact hnf ⟨hwon, q, hq, l, hl, by rw [hloc]⟩

theorem disclose_parent_children_not_deep_nk (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8)
    (hwon : wonAttemptNK e x i) (q : V2.Sound.Sample)
    (hq : chooseSet ((byQuery x).1 i).2.2.1.2 = some q) (t : Fin 3) (qp : Parent)
    (hd : disclose i q (.inl ((i, t), vertex (.inr qp)))) :
    ¬ isDeepLeafNK e x (treeAt i t (Forest.left qp)) ∧
    ¬ isDeepLeafNK e x (treeAt i t (Forest.right qp)) := by
  suffices hL : ¬ isDeepLeafNK e x (treeAt i t (Forest.left qp)) by
    exact ⟨hL, fun hR => hL ((left_right_deep_iff_nk e x i t qp).mpr hR)⟩
  rintro ⟨i', t', uL, heq, hnf⟩
  have h1 := Sum.inl.inj heq
  rcases Prod.mk.inj (Prod.mk.inj h1).1 with ⟨rfl, rfl⟩
  have hLv : (Forest.left qp).val = (vertex (.inl uL)).val := congrArg Fin.val (Prod.mk.inj h1).2
  rw [vertex_inl_val] at hLv
  simp only [Forest.left] at hLv
  obtain ⟨_, l, hl, d, heq'⟩ := hd
  have hqv : (vertex (.inr qp)).val = qp.val := rfl
  rw [hqv] at heq'
  have hloc : location t l < N := location_lt t l
  have hqp_lt : qp.val < N - 1 := qp.isLt
  have hqp_ge : N / 2 - 1 ≤ qp.val := by unfold N at *; omega
  have hd1 : d.val = 1 := by
    by_cases hd0 : d.val = 0
    · rw [hd0, pow_zero, Nat.div_one] at heq'; omega
    · by_contra hne1
      have h4 : 4 ≤ 2 ^ d.val := by
        have : 2 ≤ d.val := by omega
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ d.val := Nat.pow_le_pow_right (by decide) this
      have hlt : (N + location t l) / 2 ^ d.val < N / 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have : N + location t l < 2 * N := by omega
        have : 2 * N ≤ N / 2 * 4 := by unfold N; decide
        nlinarith
      omega
  rw [hd1, pow_one] at heq'
  have hdiv : location t l / 2 = uL.val / 2 := by unfold N at *; omega
  exact hnf ⟨hwon, q, hq, l, hl, hdiv⟩

theorem update_hashAt_attemptLiveNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8)
    (k : Fin 245) (d : V2.Sound.RO.Digest) :
    attemptLiveNK e (Function.update x (hashAt (i, k)) d) i ↔ attemptLiveNK e x i := by
  have hok := update_hashAt_coinsAt_ok e x i k d
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨by rw [← hok]; exact h1, fun j hj => ?_⟩
    have hne : j ≠ i := Fin.ne_of_lt hj
    have hq := update_hashAt_byQuery_ne x i k d hne
    have hprev := h2 j hj
    rw [hok, hq] at hprev
    exact hprev
  · intro ⟨h1, h2⟩
    refine ⟨by rw [hok]; exact h1, fun j hj => ?_⟩
    have hne : j ≠ i := Fin.ne_of_lt hj
    have hq := update_hashAt_byQuery_ne x i k d hne
    have hprev := h2 j hj
    rw [hok, hq]
    exact hprev

private theorem observe8NK_step_congr2 (e : Fin orderF ≃ F) (s : Statement) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK s D))
    (f1 f2 : Fin 8 → CoeffFamilyNK s D)
    (r1 r2 : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → Outcome)
    (x₁ x₂ : AllWords) (hq : (byQuery x₁).1 = (byQuery x₂).1)
    (hf12 : ∀ k, f1 k = f2 k)
    (hrend : ∀ (rs : List V2.ZK3.Honest.Reason) (idx : Fin 8)
      (_ : rs.length = idx.val) (_ : wonAttemptNK e x₁ idx)
      (b : V2.ZK5.Base M) (o : JointSpace × V F 270),
      r1 rs ((byQuery x₁).1 idx).2.2 b o = r2 rs ((byQuery x₁).1 idx).2.2 b o)
    (n : ℕ) (rs : List V2.ZK3.Honest.Reason) (hlen : rs.length + n = 8)
    (hprev : ∀ j : Fin 8, j.val < rs.length →
      (coinsAt e x₁).ok j = true ∧ (check12NK e node5 ((byQuery x₁).1 j).2.2).isLeft = true) :
    observe8NK e s D f1 vt r1 Online.failed (fun _ => .failedSeed) n
      (fun k => (byQuery x₁).1 ⟨rs.length + k.val, by have := k.isLt; omega⟩) rs =
    observe8NK e s D f2 vt r2 Online.failed (fun _ => .failedSeed) n
      (fun k => (byQuery x₂).1 ⟨rs.length + k.val, by have := k.isLt; omega⟩) rs := by
  rw [← hq]
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    let idx : Fin 8 := ⟨rs.length, by omega⟩
    have hidx0 : (⟨rs.length + (0 : Fin (n + 1)).val, by omega⟩ : Fin 8) = idx :=
      Fin.ext (by simp [idx])
    unfold observe8NK
    dsimp only
    rw [hidx0]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · rfl
    · simp only [Observer.readVec]
      split_ifs with h4 h5 h6
      · cases hg : check12NK3 e node5 ((byQuery x₁).1 idx).2.2 with
        | inl r =>
          have hleft : (check12NK e node5 ((byQuery x₁).1 idx).2.2).isLeft = true := by
            unfold check12NK3 at hg
            cases hc : check12NK e node5 ((byQuery x₁).1 idx).2.2 with
            | inl _ => rfl
            | inr opt => rw [hc] at hg; cases hg
          have hok : (coinsAt e x₁).ok idx = true :=
            (supply_ok_iff e (byQuery x₁).1 idx).mpr ⟨h1, h2, h3, (usable_iff_readVec e _).mpr ⟨h4, h5, h6⟩⟩
          have htail : Fin.tail (fun k : Fin (n + 1) => (byQuery x₁).1 ⟨rs.length + k.val, by have := k.isLt; omega⟩) =
              (fun k : Fin n => (byQuery x₁).1 ⟨(rs ++ [r]).length + k.val, by have := k.isLt; simp; omega⟩) := by
            funext k; exact congrArg (byQuery x₁).1 (Fin.ext (by simp; omega))
          rw [htail]
          apply ih (rs ++ [r]) (by simp; omega)
          intro j hj
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j.val < rs.length
          · exact hprev j hlt
          · have heq : j = idx := Fin.ext (by dsimp [idx]; omega)
            subst heq
            exact ⟨hok, hleft⟩
        | inr opt =>
          cases opt with
          | none => rfl
          | some z =>
            have h12 : check12NK e node5 ((byQuery x₁).1 idx).2.2 = .inr (some z) :=
              (check12NK3_some_iff e node5 _ z).mp hg
            obtain ⟨_, _, _, hzeq⟩ := (publishes12NK e node5 _ z).mp h12
            subst hzeq
            have hok : (coinsAt e x₁).ok idx = true :=
              (supply_ok_iff e (byQuery x₁).1 idx).mpr ⟨h1, h2, h3, (usable_iff_readVec e _).mpr ⟨h4, h5, h6⟩⟩
            have hwon : wonAttemptNK e x₁ idx := ⟨⟨hok, fun j hj => hprev j hj⟩, h12⟩
            rw [hf12 (Fin.ofNat 8 rs.length)]
            exact hrend rs idx rfl hwon _ _
      · rfl
      · rfl
      · rfl

/-- General disclosed-slot congruence for `report8NK` with `realFamilyNK`. -/
theorem report8NK_congr_disclosed (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (x₁ x₂ : AllWords)
    (hq : (byQuery x₁).1 = (byQuery x₂).1)
    (hhash : ∀ (i : Fin 8) (m : Fin 245), x₁ (hashAt (i, m)) = x₂ (hashAt (i, m)))
    (hroot : ∀ (i : Fin 8), wonAttemptNK e x₁ i → ∀ t : Fin 3,
      x₁ (Online.slot (treeAt i t 0)) = x₂ (Online.slot (treeAt i t 0)))
    (hsalt : ∀ (i : Fin 8) (q : V2.Sound.Sample), wonAttemptNK e x₁ i →
      chooseSet ((byQuery x₁).1 i).2.2.1.2 = some q →
      ∀ (t : Fin 3) (u : Leaf), disclose i q (treeAt i t (vertex (.inl u))) →
      x₁ (treeSlot ((i, t), .inl u)) = x₂ (treeSlot ((i, t), .inl u)))
    (hvert : ∀ (i : Fin 8) (q : V2.Sound.Sample), wonAttemptNK e x₁ i →
      chooseSet ((byQuery x₁).1 i).2.2.1.2 = some q →
      ∀ (t : Fin 3) (v : Vertex), disclose i q (treeAt i t v) →
      x₁ (Online.slot (treeAt i t v)) = x₂ (Online.slot (treeAt i t v)))
    (hpar : ∀ (i : Fin 8) (q : V2.Sound.Sample), wonAttemptNK e x₁ i →
      chooseSet ((byQuery x₁).1 i).2.2.1.2 = some q →
      ∀ (t : Fin 3) (qp : Parent), disclose i q (treeAt i t (vertex (.inr qp))) →
      x₁ (Online.slot (treeAt i t (Forest.left qp))) = x₂ (Online.slot (treeAt i t (Forest.left qp))) ∧
      x₁ (Online.slot (treeAt i t (Forest.right qp))) = x₂ (Online.slot (treeAt i t (Forest.right qp)))) :
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x₁ =
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x₂ := by
  have hfam : ∀ (k : Fin 8),
      realFamilyNK e a D actOf (byQuery x₁).2 k = realFamilyNK e a D actOf (byQuery x₂).2 k := by
    intro k
    funext vt' x1 rest
    have h1 := realFamilyNK_eq e a D actOf (byQuery x₁).2 k vt' x1 ((byQuery x₁).1 k).2.2
    have h2 := realFamilyNK_eq e a D actOf (byQuery x₂).2 k vt' x1 ((byQuery x₂).1 k).2.2
    have hraw : replies (nodes (tape (byQuery x₁).2 ((byQuery x₁).1 k).2.2)) k =
        replies (nodes (tape (byQuery x₂).2 ((byQuery x₂).1 k).2.2)) k := by
      funext m
      change tape (byQuery x₁).2 ((byQuery x₁).1 k).2.2 (hashAt (k, m)) =
        tape (byQuery x₂).2 ((byQuery x₂).1 k).2.2 (hashAt (k, m))
      rw [tape_hashAt_same x₁ k m, tape_hashAt_same x₂ k m, hhash k m]
    change realFamilyNK e a D actOf (byQuery x₁).2 k vt' x1 (V2.ZK5.Honest.Trial.remaining ((byQuery x₁).1 k).2.2) =
      realFamilyNK e a D actOf (byQuery x₂).2 k vt' x1 (V2.ZK5.Honest.Trial.remaining ((byQuery x₁).1 k).2.2)
    conv_rhs => rw [hq]
    rw [h1, h2, hraw]
  have hrend : ∀ (rs : List V2.ZK3.Honest.Reason) (idx : Fin 8)
      (hrslen : rs.length = idx.val) (hwon : wonAttemptNK e x₁ idx)
      (b : V2.ZK5.Base M) (o : JointSpace × V F 270),
      renderPaymentNK e a (byQuery x₁).2 rs ((byQuery x₁).1 idx).2.2 b o =
        renderPaymentNK e a (byQuery x₂).2 rs ((byQuery x₁).1 idx).2.2 b o := by
    intro rs idx hrslen hwon b o
    have hidx_eq : Fin.ofNat 8 rs.length = idx := Fin.ext (by rw [hrslen]; exact Nat.mod_eq_of_lt idx.isLt)
    have hraw_eq : replies (nodes (tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2)) idx =
        replies (nodes (tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2)) idx := by
      funext m0
      change tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2 (hashAt (idx, m0)) =
        tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2 (hashAt (idx, m0))
      have hR : tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2 (hashAt (idx, m0)) = x₂ (hashAt (idx, m0)) := by
        rw [hq]; exact tape_hashAt_same x₂ idx m0
      rw [tape_hashAt_same x₁ idx m0, hR, hhash idx m0]
    simp only [renderPaymentNK, Wire.assemble, hidx_eq]
    unfold conclude
    rw [assembledScan, assembledScan, hraw_eq]
    have hch : challenges (replies (nodes (tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2)) idx) =
        ((byQuery x₁).1 idx).2.2 := challenged _ _ idx
    rw [hch]
    cases hqset : chooseSet ((byQuery x₁).1 idx).2.2.1.2 with
    | none => rfl
    | some q =>
      apply congrArg (Outcome.published idx q)
      funext ev
      unfold release
      by_cases hdisc : disclose idx q ev
      · rw [if_pos hdisc, if_pos hdisc]
        rcases ev with ⟨⟨j', t'⟩, v⟩ | ⟨j', m'⟩
        · have hj' : j' = idx := hdisc.1
          subst j'
          change some (tree (tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2) _ (idx, t') v,
              tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2 (treeSlot ((idx, t'), .inr v))) =
            some (tree (tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2) _ (idx, t') v,
              tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2 (treeSlot ((idx, t'), .inr v)))
          rw [tape_treeSlot x₁, tape_treeSlot x₂]
          have hv_eq : x₁ (treeSlot ((idx, t'), .inr v)) = x₂ (treeSlot ((idx, t'), .inr v)) :=
            hvert idx q hwon hqset t' v hdisc
          rw [hv_eq, Option.some.injEq, Prod.mk.injEq]
          refine ⟨?_, rfl⟩
          obtain ⟨av, rfl⟩ := vertex.surjective v
          rcases av with ul | qp
          · simp only [tree, Equiv.symm_apply_apply]
            rw [tape_treeSlot x₁, tape_treeSlot x₂, hsalt idx q hwon hqset t' ul hdisc]
          · simp only [tree, Equiv.symm_apply_apply]
            change branch (tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2 (treeSlot ((idx, t'), .inr (Forest.left qp))))
                (tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2 (treeSlot ((idx, t'), .inr (Forest.right qp)))) =
              branch (tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2 (treeSlot ((idx, t'), .inr (Forest.left qp))))
                (tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2 (treeSlot ((idx, t'), .inr (Forest.right qp))))
            rw [tape_treeSlot x₁, tape_treeSlot x₂, tape_treeSlot x₁, tape_treeSlot x₂]
            have hlr := hpar idx q hwon hqset t' qp hdisc
            exact congrArg₂ branch hlr.1 hlr.2
        · have hj' : j' = idx := hdisc
          subst j'
          have hm1 : tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2 (hashAt (idx, m')) =
              tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2 (hashAt (idx, m')) :=
            congrFun hraw_eq m'
          have hrt : ∀ t0 : Fin 3, root (nodes (tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2)) idx t0 =
              root (nodes (tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2)) idx t0 := fun t0 => by
            change tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2 (treeSlot ((idx, t0), .inr 0)) =
              tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2 (treeSlot ((idx, t0), .inr 0))
            rw [tape_treeSlot x₁, tape_treeSlot x₂]
            exact hroot idx hwon t0
          change (absorb (tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2) _ e a idx m').map
              (fun k => (k, tape (byQuery x₁).2 ((byQuery x₁).1 idx).2.2 (hashAt (idx, m')))) =
            (absorb (tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2) _ e a idx m').map
              (fun k => (k, tape (byQuery x₂).2 ((byQuery x₁).1 idx).2.2 (hashAt (idx, m'))))
          rw [hm1]
          unfold Wire.absorb contents
          simp only [hraw_eq, hrt]
      · rw [if_neg hdisc, if_neg hdisc]
  unfold report8NK projected8NK
  exact observe8NK_step_congr2 e a.statement D vt _ _ _ _ x₁ x₂ hq
    (fun k => by simp only [hfam k]) hrend 8 [] rfl (fun _ hj => by simp at hj)

theorem report8NK_indep_unopened_salt_render (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (x : AllWords) (i : Fin 8) (t : Fin 3) (u : Leaf) (d : V2.Sound.RO.Digest)
    (hnop : ¬ isOpenedLeafNK e x i t u) :
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf)
      (Function.update x (treeSlot ((i, t), .inl u)) d) =
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x := by
  symm
  apply report8NK_congr_disclosed e a D vt actOf x (Function.update x (treeSlot ((i, t), .inl u)) d)
  · exact (update_treeSlot_byQuery_fst x (i, t) (.inl u) d).symm
  · intro i' m'
    have hne : hashAt (i', m') ≠ treeSlot ((i, t), .inl u) := by
      intro h; simp only [hashAt, treeSlot, Schedule.prior, Equiv.apply_eq_iff_eq, reduceCtorEq] at h
    exact (Function.update_of_ne hne d x).symm
  · intro i' _ t'
    exact (Function.update_of_ne (slot_ne_salt (i', t') (i, t) 0 u) d x).symm
  · intro i' q hw hq t' u' hdisc
    have hne : treeSlot ((i', t'), .inl u') ≠ treeSlot ((i, t), .inl u) := fun h => by
      have heq := treeSlot_injective h
      rcases Prod.mk.inj heq with ⟨ht, hu⟩
      rcases Prod.mk.inj ht with ⟨rfl, rfl⟩
      obtain rfl := Sum.inl.inj hu
      exact hnop ⟨hw, q, hq, disclose_leaf_eq i' q t' u' hdisc⟩
    exact (Function.update_of_ne hne d x).symm
  · intro i' _ _ _ t' v _
    exact (Function.update_of_ne (slot_ne_salt (i', t') (i, t) v u) d x).symm
  · intro i' _ _ _ t' qp _
    have hL : Online.slot (treeAt i' t' (Forest.left qp)) ≠ treeSlot ((i, t), .inl u) :=
      slot_ne_salt (i', t') (i, t) (Forest.left qp) u
    have hR : Online.slot (treeAt i' t' (Forest.right qp)) ≠ treeSlot ((i, t), .inl u) :=
      slot_ne_salt (i', t') (i, t) (Forest.right qp) u
    exact ⟨(Function.update_of_ne hL d x).symm, (Function.update_of_ne hR d x).symm⟩

theorem report8NK_indep_undisclosed_child (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (x : AllWords) (i : Fin 8) (t : Fin 3) (qp : Parent) (isRight : Bool) (d : V2.Sound.RO.Digest)
    (hndp : ¬ isDisclosedParentNK e x i t qp) :
    let vCh := if isRight then Forest.right qp else Forest.left qp
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf)
      (Function.update x (Online.slot (treeAt i t vCh)) d) =
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x := by
  intro vCh
  symm
  have hv_pos : 0 < vCh.val := by
    cases isRight <;> simp only [vCh, Bool.false_eq_true, if_false, if_true]
    · show 0 < 2 * qp.val + 1; omega
    · show 0 < 2 * qp.val + 2; omega
  have hslot_eq : Online.slot (treeAt i t vCh) = treeSlot ((i, t), .inr vCh) := rfl
  apply report8NK_congr_disclosed e a D vt actOf
  · rw [hslot_eq]; exact (update_treeSlot_byQuery_fst x (i, t) (.inr vCh) d).symm
  · intro i' m'
    dsimp only [treeAt]
    rw [Function.update_of_ne (Ne.symm (slot_ne_hashAt (i, t) vCh i' m'))]
  · intro i' _ t'
    have hne : Online.slot (treeAt i' t' 0) ≠ Online.slot (treeAt i t vCh) := by
      intro h
      have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct h))
      have hv0 : (0 : Vertex).val = vCh.val := congrArg Fin.val heq.2
      simp only [Fin.val_zero] at hv0; omega
    rw [Function.update_of_ne hne]
  · intro i' _ _ _ t' u' _
    dsimp only [treeAt]
    rw [Function.update_of_ne (Ne.symm (slot_ne_salt (i, t) (i', t') vCh u'))]
  · intro i' q' hwon' hq' t' v' hdisc'
    have hne : Online.slot (treeAt i' t' v') ≠ Online.slot (treeAt i t vCh) := by
      intro h
      have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct h))
      rcases Prod.mk.inj heq.1 with ⟨rfl, rfl⟩
      rw [heq.2] at hdisc'
      cases isRight <;> simp only [vCh, Bool.false_eq_true, if_false, if_true] at hdisc'
      · exact hndp ⟨hwon', q', hq', (disclose_child_imp_parent i' q' t' qp).1 hdisc'⟩
      · exact hndp ⟨hwon', q', hq', (disclose_child_imp_parent i' q' t' qp).2 hdisc'⟩
    rw [Function.update_of_ne hne]
  · intro i' q' hwon' hq' t' qp' hdisc'
    constructor
    · have hne : Online.slot (treeAt i' t' (Forest.left qp')) ≠ Online.slot (treeAt i t vCh) := by
        intro h
        have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct h))
        rcases Prod.mk.inj heq.1 with ⟨rfl, rfl⟩
        have hval := congrArg Fin.val heq.2
        cases isRight <;> simp only [vCh, Bool.false_eq_true, if_false, if_true] at hval
        · have hqp : qp' = qp := Fin.ext (by change 2 * qp'.val + 1 = 2 * qp.val + 1 at hval; omega)
          subst hqp; exact hndp ⟨hwon', q', hq', hdisc'⟩
        · change 2 * qp'.val + 1 = 2 * qp.val + 2 at hval; omega
      rw [Function.update_of_ne hne]
    · have hne : Online.slot (treeAt i' t' (Forest.right qp')) ≠ Online.slot (treeAt i t vCh) := by
        intro h
        have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct h))
        rcases Prod.mk.inj heq.1 with ⟨rfl, rfl⟩
        have hval := congrArg Fin.val heq.2
        cases isRight <;> simp only [vCh, Bool.false_eq_true, if_false, if_true] at hval
        · change 2 * qp'.val + 2 = 2 * qp.val + 1 at hval; omega
        · have hqp : qp' = qp := Fin.ext (by change 2 * qp'.val + 2 = 2 * qp.val + 2 at hval; omega)
          subst hqp; exact hndp ⟨hwon', q', hq', hdisc'⟩
      rw [Function.update_of_ne hne]

theorem report8NK_indep_nonwin_root (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (x : AllWords) (i : Fin 8) (d : V2.Sound.RO.Digest) (hnw : ¬ wonAttemptNK e x i) :
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf)
      (Function.update x (Online.slot (treeAt i 0 0)) d) =
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x := by
  symm
  have hslot_eq : Online.slot (treeAt i 0 0) = treeSlot ((i, 0), .inr 0) := rfl
  apply report8NK_congr_disclosed e a D vt actOf
  · rw [hslot_eq]; exact (update_treeSlot_byQuery_fst x (i, 0) (.inr 0) d).symm
  · intro i' m'
    dsimp only [treeAt]
    rw [Function.update_of_ne (Ne.symm (slot_ne_hashAt (i, 0) 0 i' m'))]
  · intro i' hwon' t'
    have hne : Online.slot (treeAt i' t' 0) ≠ Online.slot (treeAt i 0 0) := by
      intro h
      have heq := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Online.distinct h))).1
      rw [heq.1] at hwon'; exact hnw hwon'
    rw [Function.update_of_ne hne]
  · intro i' _ _ _ t' u' _
    dsimp only [treeAt]
    rw [Function.update_of_ne (Ne.symm (slot_ne_salt (i, 0) (i', t') 0 u'))]
  · intro i' _ hwon' _ t' v' _
    have hne : Online.slot (treeAt i' t' v') ≠ Online.slot (treeAt i 0 0) := by
      intro h
      have heq := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Online.distinct h))).1
      rw [heq.1] at hwon'; exact hnw hwon'
    rw [Function.update_of_ne hne]
  · intro i' _ hwon' _ t' qp' _
    constructor
    · have hne : Online.slot (treeAt i' t' (Forest.left qp')) ≠ Online.slot (treeAt i 0 0) := by
        intro h
        have heq := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Online.distinct h))).1
        rw [heq.1] at hwon'; exact hnw hwon'
      rw [Function.update_of_ne hne]
    · have hne : Online.slot (treeAt i' t' (Forest.right qp')) ≠ Online.slot (treeAt i 0 0) := by
        intro h
        have heq := Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Online.distinct h))).1
        rw [heq.1] at hwon'; exact hnw hwon'
      rw [Function.update_of_ne hne]

/-- If two tapes satisfy `deepAgreeNK e x₁ x₂`, then `report8NK` produces identical outcomes. -/
theorem report8NK_deepAgreeNK (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    {x₁ x₂ : AllWords} (hagr : deepAgreeNK e x₁ x₂) :
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x₁ =
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x₂ := by
  apply report8NK_congr_disclosed e a D vt actOf
  · exact deepAgreeNK_byQuery_fst hagr
  · intro i' m'
    exact hagr (hashAt (i', m')) (fun ev ⟨i, t, u, heq, _⟩ hs => by
      subst heq; exact slot_ne_hashAt (i, t) (vertex (.inl u)) i' m' hs)
  · intro i' _ t'
    exact hagr (Online.slot (treeAt i' t' 0)) (fun ev ⟨i, t, u, heq, _⟩ hs => by
      subst heq
      have h1 := Prod.mk.inj (Sum.inl.inj (Online.distinct hs))
      have hv := congrArg Fin.val h1.2
      rw [vertex_inl_val] at hv
      simp only [Fin.val_zero] at hv
      have hN : 2 ≤ N := by decide
      omega)
  · intro i' _ _ _ t' u' _
    exact hagr (treeSlot ((i', t'), .inl u')) (fun ev ⟨i, t, u, heq, _⟩ hs => by
      subst heq; exact slot_ne_salt (i, t) (i', t') (vertex (.inl u)) u' hs)
  · intro i' q' hwon' hq' t' v' hdisc'
    exact hagr (Online.slot (treeAt i' t' v')) (fun ev hdl hs =>
      disclose_not_deepLeaf_nk e x₁ i' hwon' q' hq' (treeAt i' t' v') hdisc'
        (by rw [← Online.distinct hs]; exact hdl))
  · intro i' q' hwon' hq' t' qp' hdisc'
    have hnd := disclose_parent_children_not_deep_nk e x₁ i' hwon' q' hq' t' qp' hdisc'
    exact ⟨hagr _ (fun ev hdl hs => hnd.1 (by rw [← Online.distinct hs]; exact hdl)),
           hagr _ (fun ev hdl hs => hnd.2 (by rw [← Online.distinct hs]; exact hdl))⟩

theorem observe8NK_rs_length {Z : Type} (e : Fin orderF ≃ F) (s : Statement) (D : Geometry M F G)
    (f : Fin 8 → CoeffFamilyNK s D)
    (v : V2.ZK5.Honest.ValidTrace (coeffRelationNK s D))
    (enc : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → Z)
    (henc : ∀ rs₁ rs₂ i b o, rs₁.length = rs₂.length → enc rs₁ i b o = enc rs₂ i b o)
    (err : List V2.ZK3.Honest.Reason → Bool → Z)
    (herr : ∀ rs₁ rs₂ b, rs₁.length = rs₂.length → err rs₁ b = err rs₂ b)
    (fail : List V2.ZK3.Honest.Reason → Z)
    (hfail : ∀ rs₁ rs₂, rs₁.length = rs₂.length → fail rs₁ = fail rs₂) :
    ∀ (n : ℕ) (t : Fin n → Observer.Sample) (rs₁ rs₂ : List V2.ZK3.Honest.Reason),
      rs₁.length = rs₂.length →
      observe8NK e s D f v enc err fail n t rs₁ = observe8NK e s D f v enc err fail n t rs₂ := by
  intro n
  induction n with
  | zero => intro _ rs₁ rs₂ hl; exact herr rs₁ rs₂ false hl
  | succ n ih =>
    intro t rs₁ rs₂ hl
    unfold observe8NK
    dsimp only
    split_ifs
    · exact hfail rs₁ rs₂ hl
    · exact hfail rs₁ rs₂ hl
    · exact hfail rs₁ rs₂ hl
    · simp only [Observer.readVec]
      split_ifs
      · cases check12NK3 e node5 (t 0).2.2 with
        | inl r =>
          exact ih (Fin.tail t) (rs₁ ++ [r]) (rs₂ ++ [r]) (by simp [hl])
        | inr opt =>
          cases opt with
          | none => exact herr rs₁ rs₂ true hl
          | some i => rw [hl]; exact henc rs₁ rs₂ i _ _ hl
      · exact hfail rs₁ rs₂ hl
      · exact hfail rs₁ rs₂ hl
      · exact hfail rs₁ rs₂ hl

/-- Continuation of `report8NK` after skipping attempt `i` (completely independent of
`x (hashAt (i, k))` for all `k : Fin 245`). -/
def report8SkipNK (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (i : Fin 8) (x : AllWords) : Outcome :=
  let b := (byQuery x).1
  let u := (byQuery x).2
  let rem := 7 - i.val
  observe8NK e a.statement D
    (realFamilyNK e a D actOf u)
    vt (renderPaymentNK e a u) Online.failed (fun _ => .failedSeed)
    rem (fun k => b ⟨i.val + 1 + k.val, by omega⟩) (List.replicate (i.val + 1) V2.ZK3.Honest.Reason.circle)

theorem report8SkipNK_indep_hashAt (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (i : Fin 8) (k : Fin 245) (x : AllWords) (d : V2.Sound.RO.Digest) :
    report8SkipNK e a D vt actOf i (Function.update x (hashAt (i, k)) d) =
    report8SkipNK e a D vt actOf i x := by
  let x' := Function.update x (hashAt (i, k)) d
  have hrec : ∀ (m : ℕ) (hm : m ≤ 7 - i.val) (rs : List V2.ZK3.Honest.Reason),
      rs.length = 8 - m →
      observe8NK e a.statement D
        (realFamilyNK e a D actOf (byQuery x').2)
        vt (renderPaymentNK e a (byQuery x').2) Online.failed (fun _ => .failedSeed)
        m (fun j => (byQuery x').1 ⟨8 - m + j.val, by omega⟩) rs =
      observe8NK e a.statement D
        (realFamilyNK e a D actOf (byQuery x).2)
        vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        m (fun j => (byQuery x).1 ⟨8 - m + j.val, by omega⟩) rs := by
    intro m
    induction m with
    | zero => intro _ _ _; rw [observe8NK, observe8NK]
    | succ m ih =>
      intro hm rs hlen
      let j0 : Fin 8 := ⟨8 - (m + 1), by omega⟩
      have hj0_ne : j0 ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp only [j0] at this; omega
      have hb0 : (byQuery x').1 j0 = (byQuery x).1 j0 := update_hashAt_byQuery_ne x i k d hj0_ne
      have h0_eq : (⟨8 - (m + 1) + (0 : Fin (m + 1)).val, by omega⟩ : Fin 8) = j0 := Fin.ext (by simp [j0])
      rw [observe8NK, observe8NK]
      dsimp only
      rw [h0_eq, hb0]
      split_ifs
      · rfl
      · rfl
      · rfl
      · simp only [Observer.readVec]
        split_ifs
        · cases hg : check12NK3 e node5 ((byQuery x).1 j0).2.2 with
          | inl r =>
            have htail1 : (Fin.tail fun j : Fin (m + 1) => (byQuery x').1 ⟨8 - (m + 1) + j.val, by omega⟩) =
                (fun j : Fin m => (byQuery x').1 ⟨8 - m + j.val, by omega⟩) := by
              funext j; apply congrArg (byQuery x').1; apply Fin.ext; simp only [Fin.val_succ]; omega
            have htail2 : (Fin.tail fun j : Fin (m + 1) => (byQuery x).1 ⟨8 - (m + 1) + j.val, by omega⟩) =
                (fun j : Fin m => (byQuery x).1 ⟨8 - m + j.val, by omega⟩) := by
              funext j; apply congrArg (byQuery x).1; apply Fin.ext; simp only [Fin.val_succ]; omega
            rw [htail1, htail2]
            exact ih (by omega) (rs ++ [r]) (by simp [hlen]; omega)
          | inr opt =>
            cases opt with
            | none => rfl
            | some z =>
              have hfin : Fin.ofNat 8 rs.length = j0 := Fin.ext (by
                rw [hlen]; dsimp only [j0]; exact Nat.mod_eq_of_lt (by omega))
              have hraw0 : replies (nodes (tape (byQuery x').2 zeroPool)) j0 =
                  replies (nodes (tape (byQuery x).2 zeroPool)) j0 :=
                funext fun k' => (tape_update_hashAt_ne x i k d zeroPool hj0_ne).1 k'
              have hfam : realFamilyNK e a D actOf (byQuery x').2 j0 =
                  realFamilyNK e a D actOf (byQuery x).2 j0 := by
                funext vt' xv' rv'
                unfold realFamilyNK; dsimp only; rw [hraw0]
              rw [hfin, hfam]
              have htape := tape_update_hashAt_ne x i k d z hj0_ne
              have hraw : replies (nodes (tape (byQuery x').2 z)) j0 =
                  replies (nodes (tape (byQuery x).2 z)) j0 := funext fun k' => htape.1 k'
              simp only [renderPaymentNK, Wire.assemble, hfin]
              unfold conclude
              rw [assembledScan, assembledScan, hraw]
              cases chooseSet (challenges (replies (nodes (tape (byQuery x).2 z)) j0)).1.2 with
              | none => rfl
              | some q =>
                apply congrArg (Outcome.published j0 q)
                funext ev
                unfold release
                by_cases hdisc : disclose j0 q ev
                · rw [if_pos hdisc, if_pos hdisc]
                  rcases ev with ⟨⟨j', t⟩, v⟩ | ⟨j', m'⟩
                  · have hj' : j' = j0 := hdisc.1; subst j'
                    change some (tree (tape (byQuery x').2 z) _ (j0, t) v,
                        tape (byQuery x').2 z (treeSlot ((j0, t), .inr v))) =
                      some (tree (tape (byQuery x).2 z) _ (j0, t) v,
                        tape (byQuery x).2 z (treeSlot ((j0, t), .inr v)))
                    rw [htape.2 t (.inr v), Option.some.injEq, Prod.mk.injEq]
                    refine ⟨?_, rfl⟩
                    obtain ⟨av, rfl⟩ := vertex.surjective v
                    rcases av with ul | qp
                    · simp only [tree, Equiv.symm_apply_apply]
                      rw [htape.2 t (.inl ul)]
                    · simp only [tree, Equiv.symm_apply_apply]
                      change branch (tape (byQuery x').2 z (treeSlot ((j0, t), .inr (Forest.left qp))))
                          (tape (byQuery x').2 z (treeSlot ((j0, t), .inr (Forest.right qp)))) =
                        branch (tape (byQuery x).2 z (treeSlot ((j0, t), .inr (Forest.left qp))))
                          (tape (byQuery x).2 z (treeSlot ((j0, t), .inr (Forest.right qp))))
                      rw [htape.2 t (.inr (Forest.left qp)), htape.2 t (.inr (Forest.right qp))]
                  · have hj' : j' = j0 := hdisc; subst j'
                    change (absorb (tape (byQuery x').2 z) _ e a j0 m').map
                        (fun k => (k, tape (byQuery x').2 z (hashAt (j0, m')))) =
                      (absorb (tape (byQuery x).2 z) _ e a j0 m').map
                        (fun k => (k, tape (byQuery x).2 z (hashAt (j0, m'))))
                    rw [htape.1 m']
                    have hrt : ∀ t : Fin 3, root (nodes (tape (byQuery x').2 z)) j0 t =
                        root (nodes (tape (byQuery x).2 z)) j0 t := fun t => htape.2 t (.inr 0)
                    unfold Wire.absorb contents
                    simp only [hraw, hrt]
                · rw [if_neg hdisc, if_neg hdisc]
        · rfl
        · rfl
        · rfl
  unfold report8SkipNK
  dsimp only
  have h1 : (fun j : Fin (7 - i.val) => (byQuery x').1 ⟨i.val + 1 + j.val, by omega⟩) =
      (fun j : Fin (7 - i.val) => (byQuery x').1 ⟨8 - (7 - i.val) + j.val, by omega⟩) := by
    funext j; apply congrArg (byQuery x').1; apply Fin.ext; dsimp only; omega
  have h2 : (fun j : Fin (7 - i.val) => (byQuery x).1 ⟨i.val + 1 + j.val, by omega⟩) =
      (fun j : Fin (7 - i.val) => (byQuery x).1 ⟨8 - (7 - i.val) + j.val, by omega⟩) := by
    funext j; apply congrArg (byQuery x).1; apply Fin.ext; dsimp only; omega
  rw [h1, h2]
  exact hrec (7 - i.val) le_rfl (List.replicate (i.val + 1) V2.ZK3.Honest.Reason.circle) (by simp; omega)

/-- On any live, non-winning attempt `i`, `report8NK` takes at most two values: `.failedScan` or
`report8SkipNK e a D vt actOf i x`. -/
theorem report8NK_two_outcomes (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (x : AllWords) (i : Fin 8) (hal : attemptLiveNK e x i) (hnw : ¬ wonAttemptNK e x i) :
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x = .failedScan ∨
    report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x =
      report8SkipNK e a D vt actOf i x := by
  have hstep : ∀ (rem : ℕ) (hrem : rem ≤ i.val) (rs : List V2.ZK3.Honest.Reason),
      rs.length = i.val - rem →
      observe8NK e a.statement D
        (realFamilyNK e a D actOf (byQuery x).2)
        vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - (i.val - rem)) (fun k => (byQuery x).1 ⟨(i.val - rem) + k.val, by omega⟩) rs =
      observe8NK e a.statement D
        (realFamilyNK e a D actOf (byQuery x).2)
        vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - i.val) (fun k => (byQuery x).1 ⟨i.val + k.val, by omega⟩)
        (List.replicate i.val V2.ZK3.Honest.Reason.circle) := by
    intro rem
    induction rem with
    | zero =>
      intro _ rs hlen
      simp only [Nat.sub_zero] at hlen ⊢
      exact observe8NK_rs_length e _ _ _ vt _
        (fun rs₁ rs₂ z b v hl => by simp only [renderPaymentNK, Wire.assemble, hl])
        _ (fun _ _ _ _ => rfl) _ (fun _ _ _ => rfl)
        (8 - i.val) _ rs _ (by simp [hlen])
    | succ rem ih =>
      intro hrem rs hlen
      let st : ℕ := i.val - (rem + 1)
      have hst_lt : st < i.val := by dsimp only [st]; omega
      let j : Fin 8 := ⟨st, by omega⟩
      have hprev := hal.2 j hst_lt
      obtain ⟨h1, h2, h3, hus⟩ := (supply_ok_iff e (byQuery x).1 j).mp hprev.1
      obtain ⟨hx0, hx1, hy⟩ := (usable_iff_readVec e ((byQuery x).1 j).2.1).mp hus
      have h8 : 8 - st = (8 - (i.val - rem)) + 1 := by omega
      have hcast : ∀ (m : ℕ) (hm : m = 8 - st) (t : Fin m → Observer.Sample),
          (∀ k : Fin m, t k = (byQuery x).1 ⟨st + k.val, by omega⟩) →
          observe8NK e a.statement D
            (realFamilyNK e a D actOf (byQuery x).2)
            vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed) m t rs =
          observe8NK e a.statement D
            (realFamilyNK e a D actOf (byQuery x).2)
            vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
            (8 - st) (fun k => (byQuery x).1 ⟨st + k.val, by omega⟩) rs := by
        intro m hm t ht; subst hm; congr 1; funext k; exact ht k
      change observe8NK e a.statement D
        (realFamilyNK e a D actOf (byQuery x).2)
        vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - st) (fun k => (byQuery x).1 ⟨st + k.val, by omega⟩) rs = _
      rw [← hcast ((8 - (i.val - rem)) + 1) h8.symm (fun k => (byQuery x).1 ⟨st + k.val, by omega⟩) (fun _ => rfl)]
      rw [observe8NK]
      have h0j : (⟨st + (0 : Fin ((8 - (i.val - rem)) + 1)).val, by omega⟩ : Fin 8) = j := Fin.ext (by simp [j])
      simp only [h0j, if_neg h1, if_neg h2, if_neg h3, Observer.readVec, dif_pos hx0, dif_pos hx1, dif_pos hy]
      cases hchk : check12NK3 e node5 ((byQuery x).1 j).2.2 with
      | inl r =>
        have htail : (Fin.tail fun k : Fin ((8 - (i.val - rem)) + 1) => (byQuery x).1 ⟨st + k.val, by omega⟩) =
            (fun k : Fin (8 - (i.val - rem)) => (byQuery x).1 ⟨(i.val - rem) + k.val, by omega⟩) := by
          funext k; apply congrArg (byQuery x).1; apply Fin.ext; simp only [Fin.val_succ]; omega
        rw [htail]
        exact ih (by omega) (rs ++ [r]) (by simp [hlen]; omega)
      | inr opt =>
        have hbad := hprev.2
        unfold check12NK3 at hchk
        cases hc : check12NK e node5 ((byQuery x).1 j).2.2 with
        | inl _ => rw [hc] at hchk; cases hchk
        | inr _ => rw [hc] at hbad; simp at hbad
  have hrep_at_i : report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x =
      observe8NK e a.statement D
        (realFamilyNK e a D actOf (byQuery x).2)
        vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - i.val) (fun k => (byQuery x).1 ⟨i.val + k.val, by omega⟩)
        (List.replicate i.val V2.ZK3.Honest.Reason.circle) := by
    have h0 := hstep i.val le_rfl [] (by simp)
    have hcast0 : ∀ (z : ℕ) (hz : z = 0),
        observe8NK e a.statement D
          (realFamilyNK e a D actOf (byQuery x).2)
          vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
          (8 - z) (fun k => (byQuery x).1 ⟨z + k.val, by omega⟩) [] =
        report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x := by
      intro z hz; subst hz; unfold report8NK projected8NK; rfl
    exact (hcast0 (i.val - i.val) (Nat.sub_self i.val)).symm.trans h0
  rw [hrep_at_i]
  have h8i : 8 - i.val = (7 - i.val) + 1 := by omega
  have hcast : ∀ (m : ℕ) (hm : m = 8 - i.val) (t : Fin m → Observer.Sample),
      (∀ k : Fin m, t k = (byQuery x).1 ⟨i.val + k.val, by omega⟩) →
      observe8NK e a.statement D
        (realFamilyNK e a D actOf (byQuery x).2)
        vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        m t (List.replicate i.val V2.ZK3.Honest.Reason.circle) =
      observe8NK e a.statement D
        (realFamilyNK e a D actOf (byQuery x).2)
        vt (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed)
        (8 - i.val) (fun k => (byQuery x).1 ⟨i.val + k.val, by omega⟩)
        (List.replicate i.val V2.ZK3.Honest.Reason.circle) := by
    intro m hm t ht; subst hm; congr 1; funext k; exact ht k
  rw [← hcast ((7 - i.val) + 1) h8i.symm (fun k => (byQuery x).1 ⟨i.val + k.val, by omega⟩) (fun _ => rfl)]
  obtain ⟨h1, h2, h3, hus⟩ := (supply_ok_iff e (byQuery x).1 i).mp hal.1
  obtain ⟨hx0, hx1, hy⟩ := (usable_iff_readVec e ((byQuery x).1 i).2.1).mp hus
  rw [observe8NK]
  have h0i : (⟨i.val + (0 : Fin ((7 - i.val) + 1)).val, by omega⟩ : Fin 8) = i := Fin.ext (by simp)
  simp only [h0i, if_neg h1, if_neg h2, if_neg h3, Observer.readVec, dif_pos hx0, dif_pos hx1, dif_pos hy]
  cases hchk : check12NK3 e node5 ((byQuery x).1 i).2.2 with
  | inl r =>
    right
    unfold report8SkipNK
    have htail : (Fin.tail fun k : Fin ((7 - i.val) + 1) => (byQuery x).1 ⟨i.val + k.val, by omega⟩) =
        (fun k : Fin (7 - i.val) => (byQuery x).1 ⟨i.val + 1 + k.val, by omega⟩) := by
      funext k; apply congrArg (byQuery x).1; apply Fin.ext; simp only [Fin.val_succ]; omega
    rw [htail]
    exact observe8NK_rs_length e _ _ _ vt _
      (fun rs₁ rs₂ z b v hl => by simp only [renderPaymentNK, Wire.assemble, hl])
      _ (fun _ _ _ _ => rfl) _ (fun _ _ _ => rfl)
      (7 - i.val) _ _ _ (by simp)
  | inr opt =>
    cases opt with
    | none => left; rfl
    | some z =>
      have h12 : check12NK e node5 ((byQuery x).1 i).2.2 = .inr (some z) :=
        (check12NK3_some_iff e node5 _ z).mp hchk
      obtain ⟨_, _, _, hz⟩ := (publishes12NK e node5 _ z).mp h12
      subst hz
      exact False.elim (hnw ⟨hal, h12⟩)

/-! ## 2. Ideal NK trace override (`traceIdealOverrideNK`) -/

section OverrideNK
variable {I V : Type} (R : Finset Bytes) (e : Fin orderF ≃ F)
  (a : I → Online.Input) (w8 : ∀ i, Witness8NK (a i))

/-- Ideal NK trace where payment `target` (when reached) uses fixed outcome `oFix`. -/
def traceIdealOverrideNK : {n r : ℕ} → Client I V n r → Store → CoinsForNK n r → ℕ → ℕ → Outcome → IdealTrace I n r
  | _, _, .done _, _, _, _, _, _ =>
    ⟨fun _ => none, fun _ => start, fun _ => 0, fun _ => none, fun _ => start, fun _ => .failedSeed⟩
  | _, _, .ask b k, h, y, pDone, target, oFix =>
    let ans := response R h b (y.2 0)
    let sub := traceIdealOverrideNK (k ans) (save R h b (y.2 0)) (y.1, Fin.tail y.2) pDone target oFix
    ⟨Fin.cons (some b) sub.askKey, Fin.cons h sub.askStore, Fin.cons pDone sub.askPay,
     sub.payReq, sub.payStore, sub.payOut⟩
  | _, _, .pay i k, h, y, pDone, target, oFix =>
    let o := if pDone = target then oFix
             else report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    let sub := traceIdealOverrideNK (k (serialise o)) (publish h o) (Fin.tail y.1, y.2) (pDone + 1) target oFix
    ⟨sub.askKey, sub.askStore, sub.askPay,
     Fin.cons (some i) sub.payReq, Fin.cons h sub.payStore, Fin.cons o sub.payOut⟩

theorem traceIdealOverrideNK_indep_target {n r : ℕ}
    (t : Client I V n r) (h : Store) (y₁ y₂ : CoinsForNK n r) (pDone target : ℕ) (oFix : Outcome)
    (hy2 : y₁.2 = y₂.2)
    (hy1 : ∀ m : Fin n, pDone + m.val ≠ target → y₁.1 m = y₂.1 m) :
    traceIdealOverrideNK R e a w8 t h y₁ pDone target oFix =
    traceIdealOverrideNK R e a w8 t h y₂ pDone target oFix := by
  induction t generalizing h pDone with
  | done _ => rfl
  | ask b k ih =>
    have h0 : y₁.2 0 = y₂.2 0 := congrFun hy2 0
    have hsub := ih (response R h b (y₂.2 0)) (save R h b (y₂.2 0))
      (y₁.1, Fin.tail y₁.2) (y₂.1, Fin.tail y₂.2) pDone (congrArg Fin.tail hy2) hy1
    simp only [traceIdealOverrideNK, h0, hsub]
  | pay i k ih =>
    have ho : (if pDone = target then oFix else report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₁.1 0)) =
        (if pDone = target then oFix else report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)) := by
      split_ifs with hp
      · rfl
      · rw [hy1 0 (by simpa using hp)]
    have hsub := ih (serialise (if pDone = target then oFix else report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
      (publish h (if pDone = target then oFix else report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y₂.1 0)))
      (Fin.tail y₁.1, y₁.2) (Fin.tail y₂.1, y₂.2) (pDone + 1) hy2
      (fun m' hm' => hy1 m'.succ (by simp only [Fin.val_succ]; omega))
    simp only [traceIdealOverrideNK, ho, hsub]

theorem traceIdealOverrideNK_askPay_ge {n r : ℕ}
    (t : Client I V n r) (h : Store) (y : CoinsForNK n r) (pDone target : ℕ) (oFix : Outcome)
    (j : Fin r) (hne : (traceIdealOverrideNK R e a w8 t h y pDone target oFix).askKey j ≠ none) :
    pDone ≤ (traceIdealOverrideNK R e a w8 t h y pDone target oFix).askPay j := by
  induction t generalizing h pDone with
  | done _ => exact Fin.elim0 j
  | ask b k ih =>
    cases j using Fin.cases with
    | zero => simp [traceIdealOverrideNK]
    | succ j' =>
      simp only [traceIdealOverrideNK, Fin.cons_succ] at hne ⊢
      exact ih _ _ (y.1, Fin.tail y.2) pDone j' hne
  | pay i k ih =>
    simp only [traceIdealOverrideNK] at hne ⊢
    exact Nat.le_of_succ_le (ih _ _ (Fin.tail y.1, y.2) (pDone + 1) j hne)

theorem traceIdealOverrideNK_eq_before {n r : ℕ}
    (t : Client I V n r) (h : Store) (y : CoinsForNK n r) (pDone target : ℕ) (oFix : Outcome) :
    (∀ j : Fin r,
      ((traceIdealNK R e a w8 t h y pDone).askKey j ≠ none ∧
       (traceIdealNK R e a w8 t h y pDone).askPay j ≤ target) ↔
      ((traceIdealOverrideNK R e a w8 t h y pDone target oFix).askKey j ≠ none ∧
       (traceIdealOverrideNK R e a w8 t h y pDone target oFix).askPay j ≤ target)) ∧
    (∀ j : Fin r,
      (traceIdealNK R e a w8 t h y pDone).askKey j ≠ none →
      (traceIdealNK R e a w8 t h y pDone).askPay j ≤ target →
      (traceIdealNK R e a w8 t h y pDone).askKey j =
        (traceIdealOverrideNK R e a w8 t h y pDone target oFix).askKey j ∧
      (traceIdealNK R e a w8 t h y pDone).askPay j =
        (traceIdealOverrideNK R e a w8 t h y pDone target oFix).askPay j) ∧
    (∀ m : Fin n, pDone + m.val ≤ target →
      (traceIdealNK R e a w8 t h y pDone).payReq m =
        (traceIdealOverrideNK R e a w8 t h y pDone target oFix).payReq m) := by
  induction t generalizing h pDone with
  | done _ => exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun m => Fin.elim0 m⟩
  | ask b k ih =>
    have hsub := ih (response R h b (y.2 0)) (save R h b (y.2 0)) (y.1, Fin.tail y.2) pDone
    refine ⟨fun j => Fin.cases (by simp [traceIdealNK, traceIdealOverrideNK]) (fun j' => hsub.1 j') j,
            fun j => Fin.cases (fun _ _ => by simp [traceIdealNK, traceIdealOverrideNK]) (fun j' => hsub.2.1 j') j,
            hsub.2.2⟩
  | pay i k ih =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    by_cases hlt : pDone < target
    · have hne : pDone ≠ target := Nat.ne_of_lt hlt
      have hsub := ih (serialise o) (publish h o) (Fin.tail y.1, y.2) (pDone + 1)
      simp only [traceIdealNK, traceIdealOverrideNK, if_neg hne]
      refine ⟨hsub.1, hsub.2.1, fun m =>
        Fin.cases (fun _ => rfl) (fun m' hm' => hsub.2.2 m' (by simp only [Fin.val_succ] at hm'; omega)) m⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro j
        constructor
        · intro ⟨hne, hle⟩
          simp only [traceIdealNK] at hne hle
          have hge := traceIdealNK_askPay_ge R e a w8 _ _ (Fin.tail y.1, y.2) (pDone + 1) j hne
          omega
        · intro ⟨hne, hle⟩
          simp only [traceIdealOverrideNK] at hne hle
          have hge := traceIdealOverrideNK_askPay_ge R e a w8 _ _ (Fin.tail y.1, y.2) (pDone + 1) target oFix j hne
          omega
      · intro j hne hle
        simp only [traceIdealNK] at hne hle
        have hge := traceIdealNK_askPay_ge R e a w8 _ _ (Fin.tail y.1, y.2) (pDone + 1) j hne
        omega
      · intro m hm
        cases m using Fin.cases with
        | zero => rfl
        | succ m' => simp only [Fin.val_succ] at hm; omega

theorem traceIdealOverrideNK_eq_of_eq {n r : ℕ}
    (t : Client I V n r) (h : Store) (y : CoinsForNK n r) (pDone target : ℕ) (oFix : Outcome)
    (heq : ∀ (m : Fin n) (idx : I), pDone + m.val = target →
      (traceIdealNK R e a w8 t h y pDone).payReq m = some idx →
      report8NK e (renderPaymentNK e (a idx)) (w8 idx).D (w8 idx).vt (w8 idx).f (y.1 m) = oFix) :
    traceIdealOverrideNK R e a w8 t h y pDone target oFix =
    traceIdealNK R e a w8 t h y pDone := by
  induction t generalizing h pDone with
  | done _ => rfl
  | ask b k ih =>
    have hsub := ih (response R h b (y.2 0)) (save R h b (y.2 0)) (y.1, Fin.tail y.2) pDone heq
    simp only [traceIdealOverrideNK, traceIdealNK, hsub]
  | pay i k ih =>
    let o := report8NK e (renderPaymentNK e (a i)) (w8 i).D (w8 i).vt (w8 i).f (y.1 0)
    have htail : ∀ (m' : Fin _) (idx : I), (pDone + 1) + m'.val = target →
        (traceIdealNK R e a w8 (k (serialise o)) (publish h o) (Fin.tail y.1, y.2) (pDone + 1)).payReq m' = some idx →
        report8NK e (renderPaymentNK e (a idx)) (w8 idx).D (w8 idx).vt (w8 idx).f (Fin.tail y.1 m') = oFix :=
      fun m' idx hsum hreq => heq m'.succ idx (by simp only [Fin.val_succ]; omega) hreq
    have hsub := ih (serialise o) (publish h o) (Fin.tail y.1, y.2) (pDone + 1) htail
    by_cases hp : pDone = target
    · have ho : o = oFix := heq 0 i (by simp [hp]) rfl
      simp only [traceIdealOverrideNK, traceIdealNK, ite_eq_left hp]
      rw [← ho] at hsub
      rw [← ho]
      exact congrArg (fun sub : IdealTrace I _ _ =>
        IdealTrace.mk sub.askKey sub.askStore sub.askPay
          (Fin.cons (some i) sub.payReq) (Fin.cons h sub.payStore) (Fin.cons o sub.payOut)) hsub
    · simp only [traceIdealOverrideNK, traceIdealNK, ite_eq_right hp]
      exact congrArg (fun sub : IdealTrace I _ _ =>
        IdealTrace.mk sub.askKey sub.askStore sub.askPay
          (Fin.cons (some i) sub.payReq) (Fin.cons h sub.payStore) (Fin.cons o sub.payOut)) hsub

end OverrideNK

/-! ## 3. Pure-NK retry prefix `reachNK`, exact independence (`fresh`), and `attemptLiveNK_prob` -/

/-- Pure-NK attempt-`k` reachability prefix: every earlier attempt `j < k` on payment `m`
missed the certified NK rank guard `check12NK`. -/
def reachNK {n r : ℕ} (e : EnumerationNK) (m : Fin n) (k : ℕ) (y : CoinsForNK n r) : Prop :=
  ∀ j : Fin 8, j.val < k → miss12NK e ((byQuery (y.1 m)).1 j).2.2

theorem attemptLiveNK_imp_reachNK {n r : ℕ} (e : EnumerationNK) (m : Fin n) (i : Fin 8)
    (y : CoinsForNK n r) (hal : attemptLiveNK e (y.1 m) i) :
    reachNK e m i.val y := by
  intro j hj heq
  have hleft := (hal.2 j hj).2
  rw [heq] at hleft
  simp at hleft

theorem reachNK_next {n r : ℕ} (e : EnumerationNK) (m : Fin n) (i : Fin 8) (y : CoinsForNK n r)
    (h : reachNK e m (i.val + 1) y) :
    reachNK e m i.val y ∧ miss12NK e ((byQuery (y.1 m)).1 i).2.2 :=
  ⟨fun j hj => h j (by omega), h i (by omega)⟩

private theorem chance_pi_coord_indep {X A B : Type} [Fintype X] [Nonempty X]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (e : X ≃ (Fin 8 → A) × B) (i : Fin 8)
    (P : (Fin 8 → A) → Prop) (E : A → Prop)
    (hP : ∀ p₁ p₂, (∀ j ≠ i, p₁ j = p₂ j) → (P p₁ ↔ P p₂)) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype X) (fun x => P (e x).1 ∧ E ((e x).1 i)) =
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype X) (fun x => P (e x).1) *
      V2.ZK5.Honest.chance (V2.ZK5.uniformOfFintype A) E := by
  have htot : Fintype.card X = Fintype.card (Fin 8 → A) * Fintype.card B := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_proj : ∀ Q : (Fin 8 → A) → Prop,
      (Finset.univ.filter (fun x : X => Q (e x).1)).card =
        (Finset.univ.filter Q).card * Fintype.card B := by
    intro Q
    have hbij : Fintype.card {x : X // Q (e x).1} =
        Fintype.card ({p : Fin 8 → A // Q p} × B) := by
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨x, hx⟩ => (⟨(e x).1, hx⟩, (e x).2)
          invFun := fun ⟨⟨p, hp⟩, b⟩ => ⟨e.symm (p, b), by
            have h1 : (e (e.symm (p, b))).1 = p := congrArg Prod.fst (e.apply_symm_apply (p, b))
            rw [h1]; exact hp⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
          right_inv := fun ⟨⟨p, _⟩, b⟩ => by
            dsimp only
            have h := e.apply_symm_apply (p, b)
            apply Prod.ext
            · apply Subtype.ext; dsimp only; rw [h]
            · dsimp only; rw [h] }
    rw [Fintype.card_prod] at hbij
    simpa only [Fintype.card_subtype] using hbij
  let RestIdx := {j : Fin 8 // j ≠ i}
  let ePi : (Fin 8 → A) ≃ (RestIdx → A) × A :=
    { toFun := fun p => (fun j => p j.1, p i)
      invFun := fun ⟨r, z⟩ j => if h : j = i then z else r ⟨j, h⟩
      left_inv := fun p => by funext j; by_cases h : j = i <;> simp [h]
      right_inv := fun ⟨r, z⟩ => by
        apply Prod.ext
        · funext ⟨j, hj⟩; simp [hj]
        · simp }
  let P' : (RestIdx → A) → Prop := fun r => P (ePi.symm (r, Classical.arbitrary A))
  have hPiff : ∀ p, P p ↔ P' (ePi p).1 := fun p => by
    apply hP
    intro j hj
    dsimp only [ePi]
    simp [hj]
  have hc1 : (Finset.univ.filter (fun p : Fin 8 → A => P p ∧ E (p i))).card =
      (Finset.univ.filter P').card * (Finset.univ.filter E).card := by
    have hbij : Fintype.card {p : Fin 8 → A // P p ∧ E (p i)} =
        Fintype.card ({r : RestIdx → A // P' r} × {z : A // E z}) := by
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨p, hp, hE⟩ => (⟨(ePi p).1, (hPiff p).mp hp⟩, ⟨(ePi p).2, hE⟩)
          invFun := fun ⟨⟨r, hr⟩, ⟨z, hz⟩⟩ => ⟨ePi.symm (r, z), by
            refine ⟨?_, ?_⟩
            · rw [hPiff]; simpa only [Equiv.apply_symm_apply] using hr
            · change E (ePi (ePi.symm (r, z))).2
              rw [Equiv.apply_symm_apply]; exact hz⟩
          left_inv := fun ⟨p, _⟩ => Subtype.ext (ePi.symm_apply_apply p)
          right_inv := fun ⟨⟨r, _⟩, ⟨z, _⟩⟩ => by
            have h := ePi.apply_symm_apply (r, z)
            apply Prod.ext <;> apply Subtype.ext <;> simp [h] }
    rw [Fintype.card_prod] at hbij
    simpa only [Fintype.card_subtype] using hbij
  have hc2 : (Finset.univ.filter P).card =
      (Finset.univ.filter P').card * Fintype.card A := by
    have hbij : Fintype.card {p : Fin 8 → A // P p} =
        Fintype.card ({r : RestIdx → A // P' r} × A) := by
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨p, hp⟩ => (⟨(ePi p).1, (hPiff p).mp hp⟩, (ePi p).2)
          invFun := fun ⟨⟨r, hr⟩, z⟩ => ⟨ePi.symm (r, z), by
            rw [hPiff]; simpa only [Equiv.apply_symm_apply] using hr⟩
          left_inv := fun ⟨p, _⟩ => Subtype.ext (ePi.symm_apply_apply p)
          right_inv := fun ⟨⟨r, _⟩, z⟩ => by
            have h := ePi.apply_symm_apply (r, z)
            apply Prod.ext
            · apply Subtype.ext; simp [h]
            · simp [h] }
    rw [Fintype.card_prod] at hbij
    simpa only [Fintype.card_subtype] using hbij
  have hE5 : V2.ZK5.Honest.chance (V2.ZK5.uniformOfFintype A) E =
      ((Finset.univ.filter E).card : ℝ) / (Fintype.card A : ℝ) := by
    change V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype A) E = _
    exact chance_uniform_eq E
  have hf1 : (Finset.univ.filter (fun x : X => P (e x).1 ∧ E ((e x).1 i))).card =
      (Finset.univ.filter (fun p : Fin 8 → A => P p ∧ E (p i))).card * Fintype.card B := by
    convert hcard_proj (fun p => P p ∧ E (p i))
  have hf2 : (Finset.univ.filter (fun x : X => P (e x).1)).card =
      (Finset.univ.filter P).card * Fintype.card B := by
    convert hcard_proj P
  rw [chance_uniform_eq, chance_uniform_eq, hE5]
  rw [hf1, hf2, htot, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hB, mul_div_mul_right _ _ hB,
    hc1, hc2, Nat.cast_mul, Nat.cast_mul]
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF : (Fintype.card (Fin 8 → A) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_mul_div_comm]
  apply (div_eq_div_iff hF (mul_ne_zero hF hA)).mpr
  ring

/-- Exact coordinate independence on `AllWords`: the prefix predicate `∀ j < i, miss12NK ...`
and any event `E` on attempt `i`'s pool draw `((byQuery x).1 i).2.2` factor multiplicatively. -/
theorem reachNK_fresh_allWords (e : EnumerationNK) (i : Fin 8) (E : PoolNK → Prop) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype AllWords)
      (fun x => (∀ j : Fin 8, j.val < i.val → miss12NK e ((byQuery x).1 j).2.2) ∧
        E ((byQuery x).1 i).2.2) =
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype AllWords)
      (fun x => ∀ j : Fin 8, j.val < i.val → miss12NK e ((byQuery x).1 j).2.2) *
      probPoolNK E := by
  let P8 : (Fin 8 → PoolNK) → Prop := fun p => ∀ j : Fin 8, j.val < i.val → miss12NK e (p j)
  let RowHead := PrivateDraws.Row × Observer.Expansion
  let Aux := (Fin 8 → RowHead) × Schedule.Rest
  let eAll : AllWords ≃ (Fin 8 → PoolNK) × Aux :=
    { toFun := fun x =>
        (fun j => ((byQuery x).1 j).2.2,
         (fun j => (((byQuery x).1 j).1, ((byQuery x).1 j).2.1), (byQuery x).2))
      invFun := fun ⟨p, h, r⟩ =>
        byQuery.symm (fun j => ((h j).1, (h j).2, p j), r)
      left_inv := fun x => byQuery.symm_apply_apply x
      right_inv := fun ⟨p, h, r⟩ => by dsimp only; rw [byQuery.apply_symm_apply] }
  have : Nonempty Aux :=
    ⟨((fun _ => (0, fun _ => 0)), (fun _ _ => 0, fun _ => 0))⟩
  have hP8_indep : ∀ p₁ p₂ : Fin 8 → PoolNK, (∀ j ≠ i, p₁ j = p₂ j) → (P8 p₁ ↔ P8 p₂) := by
    intro p₁ p₂ heq
    constructor <;> intro h j hj
    · rw [← heq j (Fin.ne_of_lt hj)]; exact h j hj
    · rw [heq j (Fin.ne_of_lt hj)]; exact h j hj
  unfold probPoolNK
  exact chance_pi_coord_indep eAll i P8 E hP8_indep

theorem reachNK_fresh {n r : ℕ} (e : EnumerationNK) (m : Fin n) (i : Fin 8) (E : PoolNK → Prop) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype (CoinsForNK n r))
      (fun y => reachNK e m i.val y ∧ E ((byQuery (y.1 m)).1 i).2.2) =
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype (CoinsForNK n r)) (reachNK e m i.val) *
      probPoolNK E := by
  have h1 := chance_proj_word (n := n) (r := r) m
    (fun x => (∀ j : Fin 8, j.val < i.val → miss12NK e ((byQuery x).1 j).2.2) ∧ E ((byQuery x).1 i).2.2)
  have h2 := chance_proj_word (n := n) (r := r) m
    (fun x => ∀ j : Fin 8, j.val < i.val → miss12NK e ((byQuery x).1 j).2.2)
  change V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype (CoinsForNK n r))
      (fun y => (∀ j : Fin 8, j.val < i.val → miss12NK e ((byQuery (y.1 m)).1 j).2.2) ∧
        E ((byQuery (y.1 m)).1 i).2.2) =
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype (CoinsForNK n r))
      (fun y => ∀ j : Fin 8, j.val < i.val → miss12NK e ((byQuery (y.1 m)).1 j).2.2) * probPoolNK E
  rw [h1, h2]
  exact reachNK_fresh_allWords e i E

/-- Pure-NK attempt liveness probability bound from `GuardSZ.failure12NK`:
`chance (uniformOfFintype AllWords) (attemptLiveNK e · i) ≤ (Trial.Four.cost)^i`. -/
theorem attemptLiveNK_prob_allWords (e : EnumerationNK) (i : Fin 8) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype AllWords) (fun x => attemptLiveNK e x i) ≤
      (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ i.val := by
  have hmono : ∀ x : AllWords, attemptLiveNK e x i →
      ∀ j : Fin 8, j.val < i.val → miss12NK e ((byQuery x).1 j).2.2 := by
    intro x hal j hj heq
    have hleft := (hal.2 j hj).2
    rw [heq] at hleft
    simp at hleft
  refine (chance_mono_uniform hmono).trans ?_
  -- Prove the bound by induction on `k ≤ 8` using `reachNK_fresh_allWords` and `miss12NK_bound`!
  suffices h : ∀ (k : ℕ), k < 8 →
      V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype AllWords)
        (fun x => ∀ j : Fin 8, j.val < k → miss12NK e ((byQuery x).1 j).2.2) ≤
        (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ k from h i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero]
    exact chance_le_one_uniform _
  | succ k ih =>
    intro hk
    let kf : Fin 8 := ⟨k, by omega⟩
    have hstep : ∀ x : AllWords,
        (∀ j : Fin 8, j.val < k + 1 → miss12NK e ((byQuery x).1 j).2.2) →
        (∀ j : Fin 8, j.val < k → miss12NK e ((byQuery x).1 j).2.2) ∧
        miss12NK e ((byQuery x).1 kf).2.2 :=
      fun x hx => ⟨fun j hj => hx j (by omega), hx kf (by dsimp only [kf]; omega)⟩
    refine (chance_mono_uniform hstep).trans ?_
    rw [reachNK_fresh_allWords e kf (miss12NK e), pow_succ]
    have hnn_pool : 0 ≤ probPoolNK (miss12NK e) := by
      unfold probPoolNK V2.ZK5.Honest.chance V2.ZK5.avg
      exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split_ifs <;> norm_num)
    exact mul_le_mul (ih (by omega)) (miss12NK_bound e) hnn_pool (pow_nonneg four_cost_nonneg k)

theorem attemptLiveNK_prob {n r : ℕ} (e : EnumerationNK) (m : Fin n) (i : Fin 8) :
    V2.ZK3.Honest.chance (V2.ZK3.uniformOfFintype (CoinsForNK n r)) (fun y => attemptLiveNK e (y.1 m) i) ≤
      (V2.ZK3.Honest.Trial.Four.cost : ℝ) ^ i.val := by
  rw [chance_proj_word m (fun x => attemptLiveNK e x i)]
  exact attemptLiveNK_prob_allWords e i

/-! ## 4. Adaptive bad-event probability bounds (`prob_B1NK..prob_B4eNK`) and `TrialsFourNK` -/

section BadBoundsNK
variable {I V : Type} {n r : ℕ} (U : Finset Bytes) (e : EnumerationNK)
  (family : I → PublicPayment)
  (w8 : ∀ i, Witness8NK (statement (family i)))
  (actOf : ∀ _ : I, ActiveFnNK)
  (t : Client I V n r)

local notation "μ" => V2.ZK3.uniformOfFintype (CoinsForNK n r)
local notation "trOf" => traceIdealNK U e (statement ∘ family) w8 t start
local notation "trOv" => traceIdealOverrideNK U e (statement ∘ family) w8 t start

/-- `B1NK` probability bound: `≤ (n * internal)^2 / radix`. -/
theorem prob_B1NK :
    V2.ZK3.Honest.chance μ (B1NK (n := n) (r := r)) ≤ ((n * internal : ℝ) ^ 2) / (radix : ℝ) := by
  have hsub : ∀ y : CoinsForNK n r, B1NK y →
      ∃ p : (Fin n × Fin internal) × (Fin n × Fin internal),
        p.1 ≠ p.2 ∧ y.1 p.1.1 p.1.2 = y.1 p.2.1 p.2.2 := by
    rintro y ⟨m₁, m₂, s₁, s₂, hne, heq⟩; exact ⟨((m₁, s₁), (m₂, s₂)), hne, heq⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hterm : ∀ p : (Fin n × Fin internal) × (Fin n × Fin internal),
      V2.ZK3.Honest.chance μ (fun y => p.1 ≠ p.2 ∧ y.1 p.1.1 p.1.2 = y.1 p.2.1 p.2.2) ≤ 1 / (radix : ℝ) := by
    intro ⟨⟨m₁, s₁⟩, ⟨m₂, s₂⟩⟩
    by_cases hne : (m₁, s₁) = (m₂, s₂)
    · have h0 : V2.ZK3.Honest.chance μ (fun y => (m₁, s₁) ≠ (m₂, s₂) ∧ y.1 m₁ s₁ = y.1 m₂ s₂) = 0 := by
        rw [chance_uniform_eq]
        have : Finset.univ.filter (fun y : CoinsForNK n r => (m₁, s₁) ≠ (m₂, s₂) ∧ y.1 m₁ s₁ = y.1 m₂ s₂) = ∅ := by
          ext y; simp [hne]
        rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [h0]; exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · have h1 := chance_guess1_adapt (n := n) (r := r) (fun _ => True)
        (fun _ => .inl (m₁, s₁)) (fun y => y.1 m₂ s₂)
        (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fun y d => getCoord_setCoord_ne y (c₁ := .inl (m₁, s₁)) (c₂ := .inl (m₂, s₂))
          (fun h => hne (Sum.inl.inj h)) d)
      have heq : (fun y : CoinsForNK n r => (m₁, s₁) ≠ (m₂, s₂) ∧ y.1 m₁ s₁ = y.1 m₂ s₂) =
          (fun y => True ∧ getCoord y (.inl (m₁, s₁)) = y.1 m₂ s₂) := by
        funext y; exact propext ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨hne, h.2⟩⟩
      rw [heq, h1]
      exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring_nf; exact le_rfl

/-- Adaptive NK frontier-leaf index `(i_w, u)` determined by `(trIdx, idx, bit)` from
`(byQuery x).1` and `(coinsAt e x).ok`, invariant under all tree-slot updates. -/
def frontierTargetNK (e : EnumerationNK) (x : AllWords) (trIdx : Fin 3) (idx : Fin 21) (bit : Bool) :
    Fin 8 × Leaf :=
  if h : ∃ i : Fin 8, wonAttemptNK e x i ∧ (chooseSet ((byQuery x).1 i).2.2.1.2).isSome then
    let i := h.choose
    let q := (chooseSet ((byQuery x).1 i).2.2.1.2).get h.choose_spec.2
    let loc := location trIdx (IOP.order q idx).val
    let base := 2 * (loc / 2) + if bit then 1 else 0
    have hlt : base < N := by
      have hloc := location_lt trIdx (IOP.order q idx).val
      have hN : N = 2 ^ 21 := rfl
      cases bit <;> simp only [base, Bool.false_eq_true, if_false, if_true] <;> rw [hN] at hloc ⊢ <;> omega
    (i, ⟨base, hlt⟩)
  else (0, 0)

theorem frontierTargetNK_indep_treeSlot (x : AllWords) (trIdx : Fin 3) (idx : Fin 21) (bit : Bool)
    (t0 : Forest.Tree) (a0 : Leaf ⊕ Vertex) (d : V2.Sound.RO.Digest) :
    frontierTargetNK e (Function.update x (treeSlot (t0, a0)) d) trIdx idx bit =
    frontierTargetNK e x trIdx idx bit := by
  have hq := update_treeSlot_byQuery_fst x t0 a0 d
  have hwon : ∀ i, wonAttemptNK e (Function.update x (treeSlot (t0, a0)) d) i ↔ wonAttemptNK e x i :=
    fun i => update_treeSlot_wonAttemptNK e x t0 a0 d i
  unfold frontierTargetNK
  by_cases h : ∃ i : Fin 8, wonAttemptNK e x i ∧ (chooseSet ((byQuery x).1 i).2.2.1.2).isSome
  · have h' : ∃ i : Fin 8, wonAttemptNK e (Function.update x (treeSlot (t0, a0)) d) i ∧
        (chooseSet ((byQuery (Function.update x (treeSlot (t0, a0)) d)).1 i).2.2.1.2).isSome := by
      simpa only [hwon, hq] using h
    rw [dif_pos h', dif_pos h]
    have hich : h'.choose = h.choose :=
      wonAttemptNK_unique e x ((hwon _).mp h'.choose_spec.1) h.choose_spec.1
    apply Prod.ext
    · exact hich
    · apply Fin.ext; dsimp only
      have hqeq : (chooseSet ((byQuery (Function.update x (treeSlot (t0, a0)) d)).1 h'.choose).2.2.1.2).get h'.choose_spec.2 =
          (chooseSet ((byQuery x).1 h.choose).2.2.1.2).get h.choose_spec.2 := by
        apply Option.some.inj
        rw [Option.some_get, Option.some_get, hich]
        exact congrArg (fun b => chooseSet (b h.choose).2.2.1.2) hq
      rw [hqeq]
  · have h' : ¬ ∃ i : Fin 8, wonAttemptNK e (Function.update x (treeSlot (t0, a0)) d) i ∧
        (chooseSet ((byQuery (Function.update x (treeSlot (t0, a0)) d)).1 i).2.2.1.2).isSome := by
      simpa only [hwon, hq] using h
    rw [dif_neg h', dif_neg h]

theorem frontierTargetNK_covers (x : AllWords) (i : Fin 8) (trIdx : Fin 3) (u : Leaf)
    (hfr : isFrontierLeafNK e x i trIdx u) :
    ∃ (idx : Fin 21) (bit : Bool), frontierTargetNK e x trIdx idx bit = (i, u) := by
  obtain ⟨hwon, q, hq, ln, hln, hdiv⟩ := hfr
  obtain ⟨idx, hidx⟩ := (IOP.order q).surjective ⟨ln, hln⟩
  have hsome : (chooseSet ((byQuery x).1 i).2.2.1.2).isSome = true := by rw [hq]; rfl
  have hex : ∃ i' : Fin 8, wonAttemptNK e x i' ∧ (chooseSet ((byQuery x).1 i').2.2.1.2).isSome :=
    ⟨i, hwon, hsome⟩
  have hich : hex.choose = i := wonAttemptNK_unique e x hex.choose_spec.1 hwon
  let bit : Bool := decide (u.val % 2 = 1)
  refine ⟨idx, bit, ?_⟩
  unfold frontierTargetNK
  rw [dif_pos hex]
  have hq_eq : (chooseSet ((byQuery x).1 hex.choose).2.2.1.2).get hex.choose_spec.2 = q := by
    have h1 : chooseSet ((byQuery x).1 hex.choose).2.2.1.2 = some q := by rw [hich, hq]
    exact Option.some.inj (by rw [← h1, Option.some_get])
  apply Prod.ext
  · exact hich
  · apply Fin.ext; dsimp only
    rw [hq_eq, hidx]
    change 2 * (location trIdx ln / 2) + (if decide (u.val % 2 = 1) then 1 else 0) = u.val
    rw [hdiv]
    by_cases hodd : u.val % 2 = 1 <;> simp [hodd] <;> omega

/-- `B2NK` probability bound: `≤ 126 * n * r / radix`. -/
theorem prob_B2NK (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (B2NK U e family w8 t) ≤ 126 * (n : ℝ) * (r : ℝ) / (radix : ℝ) := by
  let Ev (j : Fin r) (m : Fin n) (trIdx : Fin 3) (idx : Fin 21) (bit : Bool) (y : CoinsForNK n r) : Prop :=
    let iu := frontierTargetNK e (y.1 m) trIdx idx bit
    let tr := trOf y 0
    (tr.askKey j ≠ none ∧ (tr.askPay j ≤ m.val ∨ ¬ isOpenedLeafNK e (y.1 m) iu.1 trIdx iu.2)) ∧
    getCoord y (.inl (m, treeSlot ((iu.1, trIdx), .inl iu.2))) = leafDigest ((tr.askKey j).getD [])
  have hsub : ∀ y : CoinsForNK n r, B2NK U e family w8 t y →
      ∃ p : Fin r × Fin n × Fin 3 × Fin 21 × Bool, Ev p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 y := by
    rintro y ⟨j, b, m, i, trIdx, u, hak, hfr, hor, ho⟩
    obtain ⟨idx, bit, htgt⟩ := frontierTargetNK_covers e (y.1 m) i trIdx u hfr
    refine ⟨(j, m, trIdx, idx, bit), ?_⟩
    dsimp only [Ev]; rw [htgt]
    simp only [origin2, treeAt, Equiv.symm_apply_apply] at ho
    refine ⟨⟨by rw [hak]; exact nofun, hor⟩, ?_⟩
    change y.1 m (treeSlot ((i, trIdx), .inl u)) = leafDigest (((trOf y 0).askKey j).getD [])
    rw [hak, Option.getD_some]; exact ho.2.symm
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hterm : ∀ p : Fin r × Fin n × Fin 3 × Fin 21 × Bool,
      V2.ZK3.Honest.chance μ (Ev p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ≤ 1 / (radix : ℝ) := by
    intro ⟨j, m, trIdx, idx, bit⟩
    let c : CoinsForNK n r → Coord n r := fun y =>
      let iu := frontierTargetNK e (y.1 m) trIdx idx bit
      .inl (m, treeSlot ((iu.1, trIdx), .inl iu.2))
    let E : CoinsForNK n r → Prop := fun y =>
      let iu := frontierTargetNK e (y.1 m) trIdx idx bit
      let tr := trOf y 0
      tr.askKey j ≠ none ∧ (tr.askPay j ≤ m.val ∨ ¬ isOpenedLeafNK e (y.1 m) iu.1 trIdx iu.2)
    let f : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      let iu := frontierTargetNK e (y.1 m) trIdx idx bit
      if isOpenedLeafNK e (y.1 m) iu.1 trIdx iu.2 then
        leafDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
      else
        leafDigest (((trOf y 0).askKey j).getD [])
    have hc_inv : ∀ y d, c (setCoord y (c y) d) = c y := fun y d => by
      dsimp only [c, setCoord]
      rw [Function.update_self, frontierTargetNK_indep_treeSlot]
    have hop_inv : ∀ y d,
        isOpenedLeafNK e ((setCoord y (c y) d).1 m) (frontierTargetNK e ((setCoord y (c y) d).1 m) trIdx idx bit).1 trIdx
          (frontierTargetNK e ((setCoord y (c y) d).1 m) trIdx idx bit).2 ↔
        isOpenedLeafNK e (y.1 m) (frontierTargetNK e (y.1 m) trIdx idx bit).1 trIdx
          (frontierTargetNK e (y.1 m) trIdx idx bit).2 := fun y d => by
      dsimp only [c, setCoord]
      rw [Function.update_self, frontierTargetNK_indep_treeSlot]
      exact update_treeSlot_isOpenedLeafNK e (y.1 m) _ _ d _ trIdx _
    have htr_unop : ∀ y d, ¬ isOpenedLeafNK e (y.1 m) (frontierTargetNK e (y.1 m) trIdx idx bit).1 trIdx
        (frontierTargetNK e (y.1 m) trIdx idx bit).2 →
        trOf (setCoord y (c y) d) 0 = trOf y 0 := fun y d hnop => by
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'
          dsimp only [c, setCoord]; rw [Function.update_self, hw8f idx']
          exact report8NK_indep_unopened_salt_render e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
            (y.1 m') _ trIdx _ d hnop
        · dsimp only [c, setCoord]; rw [Function.update_of_ne hm']
    have htrOv_inv : ∀ y d, trOv (setCoord y (c y) d) 0 m.val .failedScan = trOv y 0 m.val .failedScan :=
      fun y d => traceIdealOverrideNK_indep_target _ _ _ _ _ _ _ _ _ _ _ rfl
        (fun m' hne => by
          have hm' : m' ≠ m := fun h => hne (by rw [h]; simp)
          dsimp only [c, setCoord]; rw [Function.update_of_ne hm'])
    have hE_inv : ∀ y d, E (setCoord y (c y) d) ↔ E y := fun y d => by
      let iu := frontierTargetNK e (y.1 m) trIdx idx bit
      let iu' := frontierTargetNK e ((setCoord y (c y) d).1 m) trIdx idx bit
      by_cases hop : isOpenedLeafNK e (y.1 m) iu.1 trIdx iu.2
      · have hop' : isOpenedLeafNK e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2 := (hop_inv y d).mpr hop
        dsimp only [E]
        change ((trOf (setCoord y (c y) d) 0).askKey j ≠ none ∧
            ((trOf (setCoord y (c y) d) 0).askPay j ≤ m.val ∨
             ¬ isOpenedLeafNK e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2)) ↔
          ((trOf y 0).askKey j ≠ none ∧
            ((trOf y 0).askPay j ≤ m.val ∨ ¬ isOpenedLeafNK e (y.1 m) iu.1 trIdx iu.2))
        simp only [hop', hop, not_true_eq_false, or_false]
        rw [(traceIdealOverrideNK_eq_before U e (statement ∘ family) w8 t start (setCoord y (c y) d) 0 m.val .failedScan).1 j,
            (traceIdealOverrideNK_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).1 j,
            htrOv_inv y d]
      · have hop' : ¬ isOpenedLeafNK e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2 := mt (hop_inv y d).mp hop
        dsimp only [E]
        change ((trOf (setCoord y (c y) d) 0).askKey j ≠ none ∧
            ((trOf (setCoord y (c y) d) 0).askPay j ≤ m.val ∨
             ¬ isOpenedLeafNK e ((setCoord y (c y) d).1 m) iu'.1 trIdx iu'.2)) ↔
          ((trOf y 0).askKey j ≠ none ∧
            ((trOf y 0).askPay j ≤ m.val ∨ ¬ isOpenedLeafNK e (y.1 m) iu.1 trIdx iu.2))
        simp only [hop', hop, not_false_eq_true, or_true, and_true]
        rw [htr_unop y d hop]
    have hf_inv : ∀ y d, f (setCoord y (c y) d) = f y := fun y d => by
      let iu := frontierTargetNK e (y.1 m) trIdx idx bit
      by_cases hop : isOpenedLeafNK e (y.1 m) iu.1 trIdx iu.2
      · have hop' := (hop_inv y d).mpr hop
        dsimp only [f]; rw [if_pos hop', if_pos hop, htrOv_inv y d]
      · have hop' := mt (hop_inv y d).mp hop
        dsimp only [f]; rw [if_neg hop', if_neg hop, htr_unop y d hop]
    have himp : ∀ y, Ev j m trIdx idx bit y → E y ∧ getCoord y (c y) = f y := by
      intro y ⟨hE, hg⟩
      refine ⟨hE, ?_⟩
      dsimp only [f]
      by_cases hop : isOpenedLeafNK e (y.1 m) (frontierTargetNK e (y.1 m) trIdx idx bit).1 trIdx
          (frontierTargetNK e (y.1 m) trIdx idx bit).2
      · rw [if_pos hop]
        have hle : (trOf y 0).askPay j ≤ m.val := hE.2.resolve_right (not_not.mpr hop)
        have hkeq := ((traceIdealOverrideNK_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j hE.1 hle).1
        rw [← hkeq]; exact hg
      · rw [if_neg hop]; exact hg
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess1_adapt E c f hE_inv hc_inv hf_inv]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring_nf; exact le_rfl

/-- Per-payment, per-attempt slice of `B3NK` for `TrialsFourNK.hit`. -/
def B3AtNK (m : Fin n) (i : Fin 8) (y : CoinsForNK n r) : Prop :=
  let tr := trOf y 0
  ∃ (j : Fin r) (b : Bytes) (k : Fin 245),
    tr.askKey j = some b ∧ attemptLiveNK e (y.1 m) i ∧
    (tr.askPay j ≤ m.val ∨ ¬ wonAttemptNK e (y.1 m) i) ∧
    marked2 (y.1 m) b i k

/-- Per-(payment, attempt) local cost for `TrialsFourNK`:
`chance μ (B3AtNK m i) ≤ chance μ (reachNK e m i.val) * (491 * r / radix)`. -/
theorem prob_B3AtNK (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx))
    (m : Fin n) (i : Fin 8) :
    V2.ZK3.Honest.chance μ (B3AtNK U e family w8 t m i) ≤
      V2.ZK3.Honest.chance μ (reachNK e m i.val) * (491 * (r : ℝ) / (radix : ℝ)) := by
  let B3Root (j : Fin r) (y : CoinsForNK n r) : Prop :=
    let tr := trOf y 0
    attemptLiveNK e (y.1 m) i ∧ tr.askKey j ≠ none ∧
    (tr.askPay j ≤ m.val ∨ ¬ wonAttemptNK e (y.1 m) i) ∧
    y.1 m (Online.slot (treeAt i 0 0)) = markedDigest ((tr.askKey j).getD [])
  let B3Read (j : Fin r) (rIdx : Fin 245) (y : CoinsForNK n r) : Prop :=
    let tr := trOf y 0
    attemptLiveNK e (y.1 m) i ∧ tr.askKey j ≠ none ∧
    (tr.askPay j ≤ m.val ∨ ¬ wonAttemptNK e (y.1 m) i) ∧
    y.1 m (hashAt (i, rIdx)) = markedDigest ((tr.askKey j).getD [])
  have hsub : ∀ y : CoinsForNK n r, B3AtNK U e family w8 t m i y →
      (∃ j : Fin r, B3Root j y) ∨ (∃ p : Fin r × Fin 245, B3Read p.1 p.2 y) := by
    rintro y ⟨j, b, k, hak, hal, hor, ⟨_, o₂, p₂, hp₂, hext₂, hdig₂⟩⟩
    have hmd : markedDigest (((trOf y 0).askKey j).getD []) = y.1 m (Online.slot p₂) := by
      rw [hak, Option.getD_some, markedDigest_eq b o₂ hext₂, hdig₂]
    rcases hp₂ with rfl | ⟨rIdx, rfl⟩
    · left; exact ⟨j, hal, by rw [hak]; exact nofun, hor, hmd.symm⟩
    · right; exact ⟨(j, rIdx), hal, by rw [hak]; exact nofun, hor, hmd.symm⟩
  have hlive_le : V2.ZK3.Honest.chance μ (fun y => attemptLiveNK e (y.1 m) i) ≤
      V2.ZK3.Honest.chance μ (reachNK e m i.val) :=
    chance_mono_uniform (fun y hal => attemptLiveNK_imp_reachNK e m i y hal)
  refine (chance_mono_uniform hsub).trans ((chance_union_uniform _ _).trans ?_)
  have hroot_term : ∀ j : Fin r,
      V2.ZK3.Honest.chance μ (B3Root j) ≤
        V2.ZK3.Honest.chance μ (reachNK e m i.val) / (radix : ℝ) := by
    intro j
    let c : CoinsForNK n r → Coord n r := fun _ => .inl (m, Online.slot (treeAt i 0 0))
    let E : CoinsForNK n r → Prop := fun y => attemptLiveNK e (y.1 m) i
    let f : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if wonAttemptNK e (y.1 m) i then
        markedDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
      else
        markedDigest (((trOf y 0).askKey j).getD [])
    have hslot : Online.slot (treeAt i 0 0) = treeSlot ((i, 0), .inr 0) := rfl
    have hE_inv : ∀ y d, E (setCoord y (c y) d) ↔ E y := fun y d => by
      dsimp only [E, c, setCoord]; rw [Function.update_self, hslot]
      exact update_treeSlot_attemptLiveNK e (y.1 m) (i, 0) (.inr 0) d i
    have hwon_inv : ∀ y d, wonAttemptNK e ((setCoord y (c y) d).1 m) i ↔ wonAttemptNK e (y.1 m) i := fun y d => by
      dsimp only [c, setCoord]; rw [Function.update_self, hslot]
      exact update_treeSlot_wonAttemptNK e (y.1 m) (i, 0) (.inr 0) d i
    have htrOv_inv : ∀ y d, trOv (setCoord y (c y) d) 0 m.val .failedScan = trOv y 0 m.val .failedScan :=
      fun y d => traceIdealOverrideNK_indep_target _ _ _ _ _ _ _ _ _ _ _ rfl
        (fun m' hne => by
          have hm' : m' ≠ m := fun h => hne (by rw [h]; simp)
          dsimp only [c, setCoord]; rw [Function.update_of_ne hm'])
    have htr_nw : ∀ y d, ¬ wonAttemptNK e (y.1 m) i → trOf (setCoord y (c y) d) 0 = trOf y 0 := fun y d hnw => by
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'
          dsimp only [c, setCoord]; rw [Function.update_self, hw8f idx']
          exact report8NK_indep_nonwin_root e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx') (y.1 m') i d hnw
        · dsimp only [c, setCoord]; rw [Function.update_of_ne hm']
    have hf_inv : ∀ y d, f (setCoord y (c y) d) = f y := fun y d => by
      by_cases hw : wonAttemptNK e (y.1 m) i
      · have hw' := (hwon_inv y d).mpr hw
        dsimp only [f]; rw [if_pos hw', if_pos hw, htrOv_inv y d]
      · have hw' : ¬ wonAttemptNK e ((setCoord y (c y) d).1 m) i := mt (hwon_inv y d).mp hw
        dsimp only [f]; rw [if_neg hw', if_neg hw, htr_nw y d hw]
    have himp : ∀ y, B3Root j y → E y ∧ getCoord y (c y) = f y := fun y ⟨hal, hne, hor, hg⟩ => by
      refine ⟨hal, ?_⟩
      dsimp only [f, c, getCoord]
      by_cases hw : wonAttemptNK e (y.1 m) i
      · rw [if_pos hw]
        have hle : (trOf y 0).askPay j ≤ m.val := hor.resolve_right (not_not.mpr hw)
        have hkeq := ((traceIdealOverrideNK_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j hne hle).1
        rw [← hkeq]; exact hg
      · rw [if_neg hw]; exact hg
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess1_adapt E c f hE_inv (fun _ _ => rfl) hf_inv]
    exact div_le_div_of_nonneg_right hlive_le (Nat.cast_nonneg _)
  have hread_term : ∀ p : Fin r × Fin 245,
      V2.ZK3.Honest.chance μ (B3Read p.1 p.2) ≤
        2 * V2.ZK3.Honest.chance μ (reachNK e m i.val) / (radix : ℝ) := by
    intro ⟨j, rIdx⟩
    let c : CoinsForNK n r → Coord n r := fun _ => .inl (m, hashAt (i, rIdx))
    let E : CoinsForNK n r → Prop := fun y => attemptLiveNK e (y.1 m) i
    let f₁ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      markedDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
    let f₂ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      match (trOv y 0 m.val .failedScan).payReq m with
      | none => 0
      | some idx =>
        markedDigest (((trOv y 0 m.val
          (report8SkipNK e (statement (family idx)) (w8 idx).D (w8 idx).vt (actOf idx) i (y.1 m))).askKey j).getD [])
    have hE_inv : ∀ y d, E (setCoord y (c y) d) ↔ E y := fun y d => by
      dsimp only [E, c, setCoord]; rw [Function.update_self]
      exact update_hashAt_attemptLiveNK e (y.1 m) i rIdx d
    have htrOv_inv : ∀ y d o, trOv (setCoord y (c y) d) 0 m.val o = trOv y 0 m.val o :=
      fun y d o => traceIdealOverrideNK_indep_target _ _ _ _ _ _ _ _ _ _ o rfl
        (fun m' hne => by
          have hm' : m' ≠ m := fun h => hne (by rw [h]; simp)
          dsimp only [c, setCoord]; rw [Function.update_of_ne hm'])
    have hf₁_inv : ∀ y d, f₁ (setCoord y (c y) d) = f₁ y := fun y d => by
      dsimp only [f₁]; rw [htrOv_inv y d .failedScan]
    have hf₂_inv : ∀ y d, f₂ (setCoord y (c y) d) = f₂ y := fun y d => by
      dsimp only [f₂]
      rw [htrOv_inv y d .failedScan]
      cases (trOv y 0 m.val .failedScan).payReq m with
      | none => rfl
      | some idx =>
        dsimp only [c, setCoord]
        rw [Function.update_self, report8SkipNK_indep_hashAt]
        have := htrOv_inv y d (report8SkipNK e (statement (family idx)) (w8 idx).D (w8 idx).vt (actOf idx) i (y.1 m))
        dsimp only [c, setCoord] at this
        rw [this]
    have himp : ∀ y, B3Read j rIdx y →
        (E y ∧ getCoord y (c y) = f₁ y) ∨ (E y ∧ getCoord y (c y) = f₂ y) := by
      rintro y ⟨hal, hne, hor, hg⟩
      by_cases hle : (trOf y 0).askPay j ≤ m.val
      · left
        refine ⟨hal, ?_⟩
        have hkeq := ((traceIdealOverrideNK_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j hne hle).1
        dsimp only [c, getCoord, f₁]; rw [← hkeq]; exact hg
      · have hnw : ¬ wonAttemptNK e (y.1 m) i := hor.resolve_left hle
        have hreq_ne : (trOf y 0).payReq m ≠ none := by
          have hge_pay : ∀ {n' r' : ℕ} (t' : Client I V n' r') (h0 : Store) (y' : CoinsForNK n' r') (pD : ℕ)
              (m' : Fin n') (j' : Fin r'),
              (traceIdealNK U e (statement ∘ family) w8 t' h0 y' pD).askKey j' ≠ none →
              pD + m'.val < (traceIdealNK U e (statement ∘ family) w8 t' h0 y' pD).askPay j' →
              (traceIdealNK U e (statement ∘ family) w8 t' h0 y' pD).payReq m' ≠ none := by
            intro n' r' t'
            induction t' with
            | done _ => intro _ _ _ _ j'; exact Fin.elim0 j'
            | ask b k ih =>
              intro h0 y' pD m' j'
              refine Fin.cases ?_ ?_ j'
              · intro _ hlt; simp only [traceIdealNK, Fin.cons_zero] at hlt; omega
              · intro j'' hj'' hlt'; exact ih _ _ _ _ m' j'' hj'' hlt'
            | pay idx' k ih =>
              intro h0 y' pD m' j'
              refine Fin.cases ?_ ?_ m'
              · intro _ _; simp [traceIdealNK]
              · intro m'' hj' hlt'
                dsimp only [traceIdealNK] at hj' hlt'
                simp only [Fin.val_succ] at hlt'
                exact ih _ _ _ (pD + 1) m'' j' hj' (by omega)
          exact hge_pay t start y 0 m j hne (by simp; omega)
        obtain ⟨idx, hidx⟩ := Option.ne_none_iff_exists'.mp hreq_ne
        have hidx_ov : (trOv y 0 m.val .failedScan).payReq m = some idx := by
          rw [← (traceIdealOverrideNK_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.2 m (by simp), hidx]
        have htwo := report8NK_two_outcomes e (statement (family idx)) (w8 idx).D (w8 idx).vt (actOf idx) (y.1 m) i hal hnw
        rcases htwo with hfs | hsk
        · left
          refine ⟨hal, ?_⟩
          have hov : trOv y 0 m.val .failedScan = trOf y 0 := by
            apply traceIdealOverrideNK_eq_of_eq
            intro m' idx' hm' hreq'
            have hm_eq : m' = m := Fin.ext (by simp at hm'; exact hm')
            subst hm_eq
            obtain rfl := Option.some.inj (hidx.symm.trans hreq')
            rw [hw8f idx]; exact hfs
          dsimp only [c, getCoord, f₁]; rw [hov]; exact hg
        · right
          refine ⟨hal, ?_⟩
          let oSk := report8SkipNK e (statement (family idx)) (w8 idx).D (w8 idx).vt (actOf idx) i (y.1 m)
          have hov : trOv y 0 m.val oSk = trOf y 0 := by
            apply traceIdealOverrideNK_eq_of_eq
            intro m' idx' hm' hreq'
            have hm_eq : m' = m := Fin.ext (by simp at hm'; exact hm')
            subst hm_eq
            obtain rfl := Option.some.inj (hidx.symm.trans hreq')
            rw [hw8f idx]; exact hsk
          dsimp only [c, getCoord, f₂]; rw [hidx_ov]; dsimp only; rw [hov]; exact hg
    refine (chance_mono_uniform himp).trans ((chance_union_uniform _ _).trans ?_)
    rw [chance_guess1_adapt E c f₁ hE_inv (fun _ _ => rfl) hf₁_inv,
        chance_guess1_adapt E c f₂ hE_inv (fun _ _ => rfl) hf₂_inv]
    have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
    have h1 := div_le_div_of_nonneg_right hlive_le hrad
    dsimp only [E] at *
    rw [mul_div_assoc]
    linarith
  have hsum1 : V2.ZK3.Honest.chance μ (fun y => ∃ j : Fin r, B3Root j y) ≤
      (r : ℝ) * (V2.ZK3.Honest.chance μ (reachNK e m i.val) / (radix : ℝ)) := by
    refine (chance_exists_fintype _).trans ((Finset.sum_le_sum fun j _ => hroot_term j).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : V2.ZK3.Honest.chance μ (fun y => ∃ p : Fin r × Fin 245, B3Read p.1 p.2 y) ≤
      (r : ℝ) * 245 * (2 * V2.ZK3.Honest.chance μ (reachNK e m i.val) / (radix : ℝ)) := by
    refine (chance_exists_fintype _).trans ((Finset.sum_le_sum fun p _ => hread_term p).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact le_rfl
  calc V2.ZK3.Honest.chance μ (fun y => ∃ j : Fin r, B3Root j y) +
        V2.ZK3.Honest.chance μ (fun y => ∃ p : Fin r × Fin 245, B3Read p.1 p.2 y)
      ≤ (r : ℝ) * (V2.ZK3.Honest.chance μ (reachNK e m i.val) / (radix : ℝ)) +
        (r : ℝ) * 245 * (2 * V2.ZK3.Honest.chance μ (reachNK e m i.val) / (radix : ℝ)) :=
        add_le_add hsum1 hsum2
    _ = V2.ZK3.Honest.chance μ (reachNK e m i.val) * (491 * (r : ℝ) / (radix : ℝ)) := by ring

/-- Combined publication bad event (`B1NK ∨ B2NK ∨ B3NK`) for `TrialsFourNK`. -/
def publishHitNK (y : CoinsForNK n r) : Prop :=
  B1NK y ∨ B2NK U e family w8 t y ∨ B3NK U e family w8 t y

/-- **Concrete `TrialsFourNK` witness** for the NK campaign on `CoinsForNK n r`, driven purely
by `check12NK` / `GuardSZ.failure12NK` with exact `drawsNK = 8,246` (`reads drawsNK = 151,520,000`). -/
def trialsFourNK (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    TrialsFourNK (CoinsForNK n r) n r e (publishHitNK U e family w8 t) where
  fixed := fun y => B1NK y ∨ B2NK U e family w8 t y
  reach := reachNK e
  pool := fun m i y => ((byQuery (y.1 m)).1 i).2.2
  hit := B3AtNK U e family w8 t
  cover := by
    intro y h
    rcases h with h1 | h2 | ⟨j, b, m, i, k, ha, hal, hor, hm⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨m, i, j, b, k, ha, hal, hor, hm⟩
  fixedCost := by
    refine (chance_union_uniform _ _).trans ?_
    have h1 := prob_B1NK (n := n) (r := r)
    have h2 := prob_B2NK U e family w8 actOf t hw8f
    have hreads : V2.ZK3.Pin3.reads drawsNK = internal := by decide
    rw [hreads]
    linarith [show ((n * internal : ℝ) ^ 2) / (radix : ℝ) + 126 * (n : ℝ) * (r : ℝ) / (radix : ℝ) =
      (((n : ℝ) * (internal : ℝ)) ^ 2 + 126 * (n : ℝ) * (r : ℝ)) / (radix : ℝ) by ring]
  fresh := fun m i E => reachNK_fresh e m i E
  next := fun m i y h => reachNK_next e m i y h
  localCost := fun m i => prob_B3AtNK U e family w8 actOf t hw8f m i

/-- Publication bad-event probability bound (`≤ publicationNK n r`), discharged directly by
`GuardSZ.publishFourNK`. -/
theorem prob_publishHitNK
    (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (publishHitNK U e family w8 t) ≤ publicationNK n r :=
  publishFourNK (trialsFourNK U e family w8 actOf t hw8f)

/-- `B4aNK` probability bound: `≤ n * 24 * (N / 2) * r^2 / radix^2`. -/
theorem prob_B4aNK (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (B4aNK U e family w8 t) ≤
      (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 / ((radix : ℝ) ^ 2) := by
  let S := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 8)) ×ˢ
    (Finset.univ : Finset (Fin 3)) ×ˢ height1Parents ×ˢ
    (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin r))
  let Ev (p : Fin n × Fin 8 × Fin 3 × Parent × Fin r × Fin r) (y : CoinsForNK n r) : Prop :=
    let ⟨m, i, trIdx, qp, jL, jR⟩ := p
    let tr := trOf y 0
    N / 2 - 1 ≤ qp.val ∧ isDeepLeafNK e (y.1 m) (treeAt i trIdx (Forest.left qp)) ∧
    (∃ bL, tr.askKey jL = some bL ∧ origin2 (y.1 m) bL (treeAt i trIdx (Forest.left qp))) ∧
    (∃ bR, tr.askKey jR = some bR ∧ origin2 (y.1 m) bR (treeAt i trIdx (Forest.right qp)))
  have hsub : ∀ y, B4aNK U e family w8 t y → ∃ p ∈ S, Ev p y := by
    rintro y ⟨m, i, trIdx, qp, hq, hdeepL, ⟨jL, bL, haL, hoL⟩, ⟨jR, bR, haR, hoR⟩⟩
    exact ⟨(m, i, trIdx, qp, jL, jR), by simp [S, height1Parents]; omega, hq, hdeepL, ⟨bL, haL, hoL⟩, ⟨bR, haR, hoR⟩⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_finset S Ev).trans ?_)
  have hterm : ∀ p ∈ S, V2.ZK3.Honest.chance μ (Ev p) ≤ 1 / ((radix : ℝ) ^ 2) := by
    rintro ⟨m, i, trIdx, qp, jL, jR⟩ hp
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, height1Parents, Finset.mem_filter] at hp
    have hq : N / 2 - 1 ≤ qp.val := by omega
    obtain ⟨uL, uR, hne_u, hL, hR⟩ := height1_children_leaves qp hq
    let c₁ : CoinsForNK n r → Coord n r := fun _ => .inl (m, treeSlot ((i, trIdx), .inl uL))
    let c₂ : CoinsForNK n r → Coord n r := fun _ => .inl (m, treeSlot ((i, trIdx), .inl uR))
    let E : CoinsForNK n r → Prop := fun y =>
      isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl uL)))
    let f₁ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if E y then leafDigest (((trOf y 0).askKey jL).getD []) else 0
    let f₂ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if E y then leafDigest (((trOf y 0).askKey jR).getD []) else 0
    have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h =>
      hne_u (Sum.inl.inj (Prod.mk.inj (treeSlot_injective (Prod.mk.inj (Sum.inl.inj h)).2)).2)
    have hnot_open : ∀ y, E y → ¬ isOpenedLeafNK e (y.1 m) i trIdx uL ∧ ¬ isOpenedLeafNK e (y.1 m) i trIdx uR := by
      intro y hdlL
      have hdlR : isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl uR))) := by
        rw [← hR]; exact (left_right_deep_iff_nk e (y.1 m) i trIdx qp).mp (by rw [hL]; exact hdlL)
      have hnfL : ¬ isFrontierLeafNK e (y.1 m) i trIdx uL := by
        obtain ⟨i', t', u', heq, hnf⟩ := hdlL
        have h1 := Prod.mk.inj (Sum.inl.inj heq)
        rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
        obtain rfl := Sum.inl.inj (vertex.injective h1.2)
        exact hnf
      have hnfR : ¬ isFrontierLeafNK e (y.1 m) i trIdx uR := by
        obtain ⟨i', t', u', heq, hnf⟩ := hdlR
        have h1 := Prod.mk.inj (Sum.inl.inj heq)
        rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
        obtain rfl := Sum.inl.inj (vertex.injective h1.2)
        exact hnf
      exact ⟨fun ⟨hw, q, hq', ln, hln, hloc⟩ => hnfL ⟨hw, q, hq', ln, hln, by rw [hloc]⟩,
             fun ⟨hw, q, hq', ln, hln, hloc⟩ => hnfR ⟨hw, q, hq', ln, hln, by rw [hloc]⟩⟩
    have hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y := fun y d => by
      dsimp only [E, c₁, setCoord]; rw [Function.update_self]
      exact update_treeSlot_isDeepLeafNK e (y.1 m) _ _ d _
    have hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y := fun y d => by
      dsimp only [E, c₂, setCoord]; rw [Function.update_self]
      exact update_treeSlot_isDeepLeafNK e (y.1 m) _ _ d _
    have htr_inv₁ : ∀ y d, E y → trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hEy => by
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'; dsimp only [c₁, setCoord]; rw [Function.update_self, hw8f idx']
          exact report8NK_indep_unopened_salt_render e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
            (y.1 m') i trIdx uL d (hnot_open y hEy).1
        · dsimp only [c₁, setCoord]; rw [Function.update_of_ne hm']
    have htr_inv₂ : ∀ y d, E y → trOf (setCoord y (c₂ y) d) 0 = trOf y 0 := fun y d hEy => by
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'; dsimp only [c₂, setCoord]; rw [Function.update_self, hw8f idx']
          exact report8NK_indep_unopened_salt_render e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
            (y.1 m') i trIdx uR d (hnot_open y hEy).2
        · dsimp only [c₂, setCoord]; rw [Function.update_of_ne hm']
    have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁]; rw [if_pos ((hE₁ y d).mpr hEy), if_pos hEy, htr_inv₁ y d hEy]
      · dsimp only [f₁]; rw [if_neg (mt (hE₁ y d).mp hEy), if_neg hEy]
    have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁]; rw [if_pos ((hE₂ y d).mpr hEy), if_pos hEy, htr_inv₂ y d hEy]
      · dsimp only [f₁]; rw [if_neg (mt (hE₂ y d).mp hEy), if_neg hEy]
    have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₂]; rw [if_pos ((hE₁ y d).mpr hEy), if_pos hEy, htr_inv₁ y d hEy]
      · dsimp only [f₂]; rw [if_neg (mt (hE₁ y d).mp hEy), if_neg hEy]
    have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₂]; rw [if_pos ((hE₂ y d).mpr hEy), if_pos hEy, htr_inv₂ y d hEy]
      · dsimp only [f₂]; rw [if_neg (mt (hE₂ y d).mp hEy), if_neg hEy]
    have himp : ∀ y, Ev (m, i, trIdx, qp, jL, jR) y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
      rintro y ⟨_, hdeepL, ⟨bL, haL, hoL⟩, ⟨bR, haR, hoR⟩⟩
      have hEy : E y := by dsimp only [E]; rw [← hL]; exact hdeepL
      rw [hL] at hoL; rw [hR] at hoR
      simp only [origin2, treeAt, Equiv.symm_apply_apply] at hoL hoR
      refine ⟨hEy, ?_, ?_⟩
      · dsimp only [c₁, getCoord, f₁]; rw [if_pos hEy, haL, Option.getD_some]; exact hoL.2.symm
      · dsimp only [c₂, getCoord, f₂]; rw [if_pos hEy, haR, Option.getD_some]; exact hoR.2.symm
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c hE₁ hE₂
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_fin, card_height1Parents]
  push_cast; ring_nf; exact le_rfl

/-- `B4bNK` probability bound: `≤ 2 * n * 24 * (N / 2) * r^2 / radix^2`. -/
theorem prob_B4bNK (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (B4bNK U e family w8 t) ≤
      2 * (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 / ((radix : ℝ) ^ 2) := by
  let S := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ
    (Finset.univ : Finset (Fin 8)) ×ˢ (Finset.univ : Finset (Fin 3)) ×ˢ height1Parents ×ˢ
    (Finset.univ : Finset (Fin r)) ×ˢ (Finset.univ : Finset (Fin r))
  let Ev (p : Bool × Fin n × Fin 8 × Fin 3 × Parent × Fin r × Fin r) (y : CoinsForNK n r) : Prop :=
    let ⟨side, m, i, trIdx, qp, j₁, j₂⟩ := p
    let tr := trOf y 0
    N / 2 - 1 ≤ qp.val ∧ isDeepLeafNK e (y.1 m) (treeAt i trIdx (Forest.left qp)) ∧
    ∃ b₁ b₂, tr.askKey j₁ = some b₁ ∧ tr.askKey j₂ = some b₂ ∧
      b₂.length = 66 ∧ b₂.head? = some 0x52 ∧
      if side then
        origin2 (y.1 m) b₁ (treeAt i trIdx (Forest.right qp)) ∧
        digest b₂ 2 = y.1 m (Online.slot (treeAt i trIdx (Forest.left qp)))
      else
        origin2 (y.1 m) b₁ (treeAt i trIdx (Forest.left qp)) ∧
        digest b₂ 34 = y.1 m (Online.slot (treeAt i trIdx (Forest.right qp)))
  have hsub : ∀ y, B4bNK U e family w8 t y → ∃ p ∈ S, Ev p y := by
    rintro y ⟨m, i, trIdx, qp, j₁, j₂, b₁, b₂, hq, hdeepL, ha1, ha2, hlen, hhd, hor⟩
    rcases hor with ⟨hoL, hdR⟩ | ⟨hoR, hdL⟩
    · exact ⟨(false, m, i, trIdx, qp, j₁, j₂), by simp [S, height1Parents]; omega, hq, hdeepL, b₁, b₂, ha1, ha2, hlen, hhd, hoL, hdR⟩
    · exact ⟨(true, m, i, trIdx, qp, j₁, j₂), by simp [S, height1Parents]; omega, hq, hdeepL, b₁, b₂, ha1, ha2, hlen, hhd, hoR, hdL⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_finset S Ev).trans ?_)
  have hterm : ∀ p ∈ S, V2.ZK3.Honest.chance μ (Ev p) ≤ 1 / ((radix : ℝ) ^ 2) := by
    rintro ⟨side, m, i, trIdx, qp, j₁, j₂⟩ hp
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, height1Parents, Finset.mem_filter] at hp
    have hq : N / 2 - 1 ≤ qp.val := by omega
    obtain ⟨uL, uR, _, hL, hR⟩ := height1_children_leaves qp hq
    let uSalt : Leaf := if side then uR else uL
    let uOut : Leaf := if side then uL else uR
    let c₁ : CoinsForNK n r → Coord n r := fun _ => .inl (m, treeSlot ((i, trIdx), .inl uSalt))
    let c₂ : CoinsForNK n r → Coord n r := fun _ => .inl (m, Online.slot (treeAt i trIdx (vertex (.inl uOut))))
    let E : CoinsForNK n r → Prop := fun y =>
      isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl uL)))
    let f₁ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if E y then leafDigest (((trOf y 0).askKey j₁).getD []) else 0
    let f₂ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if E y then (if side then leftDigest else rightDigest) (((trOf y 0).askKey j₂).getD []) else 0
    have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h =>
      slot_ne_salt (i, trIdx) (i, trIdx) (vertex (.inl uOut)) uSalt (Prod.mk.inj (Sum.inl.inj h)).2.symm
    have hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y := fun y d => by
      dsimp only [E, c₁, setCoord]; rw [Function.update_self]
      exact update_treeSlot_isDeepLeafNK e (y.1 m) _ _ d _
    have hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y := fun y d => by
      dsimp only [E, c₂, setCoord]; rw [Function.update_self]
      have hs : Online.slot (treeAt i trIdx (vertex (.inl uOut))) = treeSlot ((i, trIdx), .inr (vertex (.inl uOut))) := rfl
      rw [hs]; exact update_treeSlot_isDeepLeafNK e (y.1 m) _ _ d _
    have hdl_both : ∀ y, E y →
        isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl uSalt))) ∧
        isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl uOut))) := fun y hEy => by
      have hdlR : isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl uR))) := by
        rw [← hR]; exact (left_right_deep_iff_nk e (y.1 m) i trIdx qp).mp (by rw [hL]; exact hEy)
      cases side <;> simp only [uSalt, uOut, Bool.false_eq_true, if_false, if_true]
      · exact ⟨hEy, hdlR⟩
      · exact ⟨hdlR, hEy⟩
    have htr_inv₁ : ∀ y d, E y → trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hEy => by
      have hdlS := (hdl_both y hEy).1
      have hnop : ¬ isOpenedLeafNK e (y.1 m) i trIdx uSalt := by
        obtain ⟨i', t', u', heq, hnf⟩ := hdlS
        have h1 := Prod.mk.inj (Sum.inl.inj heq)
        rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
        obtain rfl := Sum.inl.inj (vertex.injective h1.2)
        exact fun ⟨hw, q, hq', ln, hln, hloc⟩ => hnf ⟨hw, q, hq', ln, hln, by rw [hloc]⟩
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'; dsimp only [c₁, setCoord]; rw [Function.update_self, hw8f idx']
          exact report8NK_indep_unopened_salt_render e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
            (y.1 m') i trIdx uSalt d hnop
        · dsimp only [c₁, setCoord]; rw [Function.update_of_ne hm']
    have htr_inv₂ : ∀ y d, E y → trOf (setCoord y (c₂ y) d) 0 = trOf y 0 := fun y d hEy => by
      have hdlO := (hdl_both y hEy).2
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'; dsimp only [c₂, setCoord]; rw [Function.update_self, hw8f idx']
          symm
          apply report8NK_deepAgreeNK e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
          intro s hs
          exact (Function.update_of_ne (fun heq => hs _ hdlO heq.symm) d (y.1 m')).symm
        · dsimp only [c₂, setCoord]; rw [Function.update_of_ne hm']
    have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁]; rw [if_pos ((hE₁ y d).mpr hEy), if_pos hEy, htr_inv₁ y d hEy]
      · dsimp only [f₁]; rw [if_neg (mt (hE₁ y d).mp hEy), if_neg hEy]
    have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁]; rw [if_pos ((hE₂ y d).mpr hEy), if_pos hEy, htr_inv₂ y d hEy]
      · dsimp only [f₁]; rw [if_neg (mt (hE₂ y d).mp hEy), if_neg hEy]
    have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₂]; rw [if_pos ((hE₁ y d).mpr hEy), if_pos hEy, htr_inv₁ y d hEy]
      · dsimp only [f₂]; rw [if_neg (mt (hE₁ y d).mp hEy), if_neg hEy]
    have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₂]; rw [if_pos ((hE₂ y d).mpr hEy), if_pos hEy, htr_inv₂ y d hEy]
      · dsimp only [f₂]; rw [if_neg (mt (hE₂ y d).mp hEy), if_neg hEy]
    have himp : ∀ y, Ev (side, m, i, trIdx, qp, j₁, j₂) y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
      rintro y ⟨_, hdeepL, b₁, b₂, ha1, ha2, _, _, hcond⟩
      have hEy : E y := by dsimp only [E]; rw [← hL]; exact hdeepL
      refine ⟨hEy, ?_, ?_⟩
      · cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hcond
        · rw [hL] at hcond
          simp only [origin2, treeAt, Equiv.symm_apply_apply] at hcond
          dsimp only [c₁, getCoord, f₁, uSalt]; rw [if_pos hEy, ha1, Option.getD_some]; exact hcond.1.2.symm
        · rw [hR] at hcond
          simp only [origin2, treeAt, Equiv.symm_apply_apply] at hcond
          dsimp only [c₁, getCoord, f₁, uSalt]; rw [if_pos hEy, ha1, Option.getD_some]; exact hcond.1.2.symm
      · cases side <;> simp only [Bool.false_eq_true, if_false, if_true] at hcond
        · rw [hR] at hcond
          dsimp only [c₂, getCoord, f₂, uOut, rightDigest]; rw [if_pos hEy, ha2, Option.getD_some]; exact hcond.2.symm
        · rw [hL] at hcond
          dsimp only [c₂, getCoord, f₂, uOut, leftDigest]; rw [if_pos hEy, ha2, Option.getD_some]; exact hcond.2.symm
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c hE₁ hE₂
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, card_height1Parents]
  push_cast; ring_nf; exact le_rfl

/-- `B4cNK` probability bound: `≤ n * 24 * (N - 1) * r / radix^2`. -/
theorem prob_B4cNK (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (B4cNK U e family w8 t) ≤
      (n : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * (r : ℝ) / ((radix : ℝ) ^ 2) := by
  let Ev (p : Fin r × Fin n × Fin 8 × Fin 3 × Parent) (y : CoinsForNK n r) : Prop :=
    let ⟨j, m, i, trIdx, qp⟩ := p
    let tr := trOf y 0
    ∃ b, tr.askKey j = some b ∧
      (tr.askPay j ≤ m.val ∨ ¬ isDisclosedParentNK e (y.1 m) i trIdx qp) ∧
      origin2 (y.1 m) b (treeAt i trIdx (vertex (.inr qp)))
  have hsub : ∀ y, B4cNK U e family w8 t y → ∃ p : Fin r × Fin n × Fin 8 × Fin 3 × Parent, Ev p y := by
    rintro y ⟨j, b, m, i, trIdx, qp, ha, hor, ho⟩
    exact ⟨(j, m, i, trIdx, qp), b, ha, hor, ho⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hterm : ∀ p : Fin r × Fin n × Fin 8 × Fin 3 × Parent, V2.ZK3.Honest.chance μ (Ev p) ≤ 1 / ((radix : ℝ) ^ 2) := by
    rintro ⟨j, m, i, trIdx, qp⟩
    let c₁ : CoinsForNK n r → Coord n r := fun _ => .inl (m, Online.slot (treeAt i trIdx (Forest.left qp)))
    let c₂ : CoinsForNK n r → Coord n r := fun _ => .inl (m, Online.slot (treeAt i trIdx (Forest.right qp)))
    let E : CoinsForNK n r → Prop := fun _ => True
    let f₁ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if isDisclosedParentNK e (y.1 m) i trIdx qp then
        leftDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
      else
        leftDigest (((trOf y 0).askKey j).getD [])
    let f₂ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if isDisclosedParentNK e (y.1 m) i trIdx qp then
        rightDigest (((trOv y 0 m.val .failedScan).askKey j).getD [])
      else
        rightDigest (((trOf y 0).askKey j).getD [])
    have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h => by
      have heq := Prod.mk.inj (Sum.inl.inj (Online.distinct (Prod.mk.inj (Sum.inl.inj h)).2))
      have hv := congrArg Fin.val heq.2
      change 2 * qp.val + 1 = 2 * qp.val + 2 at hv; omega
    have hdp_inv₁ : ∀ y d, isDisclosedParentNK e ((setCoord y (c₁ y) d).1 m) i trIdx qp ↔
        isDisclosedParentNK e (y.1 m) i trIdx qp := fun y d => by
      dsimp only [c₁, setCoord]; rw [Function.update_self]
      have hs : Online.slot (treeAt i trIdx (Forest.left qp)) = treeSlot ((i, trIdx), .inr (Forest.left qp)) := rfl
      rw [hs]; simp only [isDisclosedParentNK, update_treeSlot_wonAttemptNK, update_treeSlot_byQuery_fst]
    have hdp_inv₂ : ∀ y d, isDisclosedParentNK e ((setCoord y (c₂ y) d).1 m) i trIdx qp ↔
        isDisclosedParentNK e (y.1 m) i trIdx qp := fun y d => by
      dsimp only [c₂, setCoord]; rw [Function.update_self]
      have hs : Online.slot (treeAt i trIdx (Forest.right qp)) = treeSlot ((i, trIdx), .inr (Forest.right qp)) := rfl
      rw [hs]; simp only [isDisclosedParentNK, update_treeSlot_wonAttemptNK, update_treeSlot_byQuery_fst]
    have htrOv_inv₁ : ∀ y d, trOv (setCoord y (c₁ y) d) 0 m.val .failedScan = trOv y 0 m.val .failedScan :=
      fun y d => traceIdealOverrideNK_indep_target _ _ _ _ _ _ _ _ _ _ _ rfl
        (fun m' hne => by dsimp only [c₁, setCoord]; rw [Function.update_of_ne (fun h => hne (by rw [h]; simp))])
    have htrOv_inv₂ : ∀ y d, trOv (setCoord y (c₂ y) d) 0 m.val .failedScan = trOv y 0 m.val .failedScan :=
      fun y d => traceIdealOverrideNK_indep_target _ _ _ _ _ _ _ _ _ _ _ rfl
        (fun m' hne => by dsimp only [c₂, setCoord]; rw [Function.update_of_ne (fun h => hne (by rw [h]; simp))])
    have htr_ndp₁ : ∀ y d, ¬ isDisclosedParentNK e (y.1 m) i trIdx qp →
        trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hndp => by
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'; dsimp only [c₁, setCoord]; rw [Function.update_self, hw8f idx']
          exact report8NK_indep_undisclosed_child e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
            (y.1 m') i trIdx qp false d hndp
        · dsimp only [c₁, setCoord]; rw [Function.update_of_ne hm']
    have htr_ndp₂ : ∀ y d, ¬ isDisclosedParentNK e (y.1 m) i trIdx qp →
        trOf (setCoord y (c₂ y) d) 0 = trOf y 0 := fun y d hndp => by
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m' idx'
        by_cases hm' : m' = m
        · subst hm'; dsimp only [c₂, setCoord]; rw [Function.update_self, hw8f idx']
          exact report8NK_indep_undisclosed_child e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
            (y.1 m') i trIdx qp true d hndp
        · dsimp only [c₂, setCoord]; rw [Function.update_of_ne hm']
    have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
      by_cases hdp : isDisclosedParentNK e (y.1 m) i trIdx qp
      · dsimp only [f₁]; rw [if_pos ((hdp_inv₁ y d).mpr hdp), if_pos hdp, htrOv_inv₁ y d]
      · dsimp only [f₁]; rw [if_neg (mt (hdp_inv₁ y d).mp hdp), if_neg hdp, htr_ndp₁ y d hdp]
    have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
      by_cases hdp : isDisclosedParentNK e (y.1 m) i trIdx qp
      · dsimp only [f₁]; rw [if_pos ((hdp_inv₂ y d).mpr hdp), if_pos hdp, htrOv_inv₂ y d]
      · dsimp only [f₁]; rw [if_neg (mt (hdp_inv₂ y d).mp hdp), if_neg hdp, htr_ndp₂ y d hdp]
    have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun y d => by
      by_cases hdp : isDisclosedParentNK e (y.1 m) i trIdx qp
      · dsimp only [f₂]; rw [if_pos ((hdp_inv₁ y d).mpr hdp), if_pos hdp, htrOv_inv₁ y d]
      · dsimp only [f₂]; rw [if_neg (mt (hdp_inv₁ y d).mp hdp), if_neg hdp, htr_ndp₁ y d hdp]
    have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
      by_cases hdp : isDisclosedParentNK e (y.1 m) i trIdx qp
      · dsimp only [f₂]; rw [if_pos ((hdp_inv₂ y d).mpr hdp), if_pos hdp, htrOv_inv₂ y d]
      · dsimp only [f₂]; rw [if_neg (mt (hdp_inv₂ y d).mp hdp), if_neg hdp, htr_ndp₂ y d hdp]
    have himp : ∀ y, Ev (j, m, i, trIdx, qp) y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
      rintro y ⟨b, ha, hor, ho⟩
      simp only [origin2, treeAt, Equiv.symm_apply_apply] at ho
      refine ⟨trivial, ?_, ?_⟩
      · dsimp only [c₁, getCoord, f₁, leftDigest]
        by_cases hdp : isDisclosedParentNK e (y.1 m) i trIdx qp
        · rw [if_pos hdp]
          have hle : (trOf y 0).askPay j ≤ m.val := hor.resolve_right (not_not.mpr hdp)
          have hkeq := ((traceIdealOverrideNK_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j
            (by rw [ha]; exact nofun) hle).1
          rw [← hkeq, ha, Option.getD_some]; exact ho.2.2.1.symm
        · rw [if_neg hdp, ha, Option.getD_some]; exact ho.2.2.1.symm
      · dsimp only [c₂, getCoord, f₂, rightDigest]
        by_cases hdp : isDisclosedParentNK e (y.1 m) i trIdx qp
        · rw [if_pos hdp]
          have hle : (trOf y 0).askPay j ≤ m.val := hor.resolve_right (not_not.mpr hdp)
          have hkeq := ((traceIdealOverrideNK_eq_before U e (statement ∘ family) w8 t start y 0 m.val .failedScan).2.1 j
            (by rw [ha]; exact nofun) hle).1
          rw [← hkeq, ha, Option.getD_some]; exact ho.2.2.2.symm
        · rw [if_neg hdp, ha, Option.getD_some]; exact ho.2.2.2.symm
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring_nf; exact le_rfl

/-- `B4dNK` probability bound: `≤ n * 24 * N * r * (n * internal) / radix^2`. -/
theorem prob_B4dNK (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (B4dNK U e family w8 t) ≤
      (n : ℝ) * 24 * (N : ℝ) * (r : ℝ) * ((n * internal : ℕ) : ℝ) / ((radix : ℝ) ^ 2) := by
  let Ev (p : Fin r × Fin n × Fin 8 × Fin 3 × Leaf × Fin n × Fin internal) (y : CoinsForNK n r) : Prop :=
    let ⟨j, m, i, trIdx, u, m', s'⟩ := p
    let tr := trOf y 0
    ∃ b, tr.askKey j = some b ∧ tr.askStore j b = none ∧
      isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl u))) ∧
      origin2 (y.1 m) b (treeAt i trIdx (vertex (.inl u))) ∧
      y.2 j = y.1 m' s'
  have hsub : ∀ y, B4dNK U e family w8 t y →
      ∃ p : Fin r × Fin n × Fin 8 × Fin 3 × Leaf × Fin n × Fin internal, Ev p y := by
    rintro y ⟨j, b, m, i, trIdx, u, m', s', ha, hs, hdl, ho, heq⟩
    exact ⟨(j, m, i, trIdx, u, m', s'), b, ha, hs, hdl, ho, heq⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hterm : ∀ p : Fin r × Fin n × Fin 8 × Fin 3 × Leaf × Fin n × Fin internal,
      V2.ZK3.Honest.chance μ (Ev p) ≤ 1 / ((radix : ℝ) ^ 2) := by
    rintro ⟨j, m, i, trIdx, u, m', s'⟩
    let c₁ : CoinsForNK n r → Coord n r := fun _ => .inl (m, treeSlot ((i, trIdx), .inl u))
    let c₂ : CoinsForNK n r → Coord n r := fun _ => .inr j
    let E : CoinsForNK n r → Prop := fun y => isDeepLeafNK e (y.1 m) (treeAt i trIdx (vertex (.inl u)))
    let f₁ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if E y then leafDigest (((trOf y 0).askKey j).getD []) else 0
    let f₂ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
      if (m', s') = (m, treeSlot ((i, trIdx), .inl u)) then f₁ y else y.1 m' s'
    have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h => by cases h
    have hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y := fun y d => by
      dsimp only [E, c₁, setCoord]; rw [Function.update_self]
      exact update_treeSlot_isDeepLeafNK e (y.1 m) _ _ d _
    have hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y := fun _ _ => Iff.rfl
    have htr_inv₁ : ∀ y d, E y → trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hEy => by
      have hnop : ¬ isOpenedLeafNK e (y.1 m) i trIdx u := by
        obtain ⟨i', t', u', heq, hnf⟩ := hEy
        have h1 := Prod.mk.inj (Sum.inl.inj heq)
        rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
        obtain rfl := Sum.inl.inj (vertex.injective h1.2)
        exact fun ⟨hw, q, hq', ln, hln, hloc⟩ => hnf ⟨hw, q, hq', ln, hln, by rw [hloc]⟩
      apply traceIdealNK_eq_of_payOut_eq
      · rfl
      · intro m₀ idx'
        by_cases hm₀ : m₀ = m
        · subst hm₀; dsimp only [c₁, setCoord]; rw [Function.update_self, hw8f idx']
          exact report8NK_indep_unopened_salt_render e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
            (y.1 m₀) i trIdx u d hnop
        · dsimp only [c₁, setCoord]; rw [Function.update_of_ne hm₀]
    have hak_inv₂ : ∀ y d, (trOf (setCoord y (c₂ y) d) 0).askKey j = (trOf y 0).askKey j := fun y d =>
      (traceIdealNK_ask_indep_ge U e (statement ∘ family) w8 t start (setCoord y (c₂ y) d) y 0 j rfl
        (fun j' hj' => by dsimp only [setCoord, c₂]; exact Function.update_of_ne (Fin.ne_of_lt hj') d y.2)).1
    have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
      by_cases hEy : E y
      · dsimp only [f₁]; rw [if_pos ((hE₁ y d).mpr hEy), if_pos hEy, htr_inv₁ y d hEy]
      · dsimp only [f₁]; rw [if_neg (mt (hE₁ y d).mp hEy), if_neg hEy]
    have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
      dsimp only [f₁]; rw [hak_inv₂ y d]; simp only [hE₂ y d]
    have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun y d => by
      dsimp only [f₂]
      split_ifs with hsame
      · exact hf₁₁ y d
      · exact getCoord_setCoord_ne y (c₁ := .inl (m, treeSlot ((i, trIdx), .inl u))) (c₂ := .inl (m', s'))
          (fun h => hsame (Sum.inl.inj h).symm) d
    have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
      dsimp only [f₂]
      split_ifs with hsame
      · exact hf₁₂ y d
      · rfl
    have himp : ∀ y, Ev (j, m, i, trIdx, u, m', s') y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
      rintro y ⟨b, ha, _, hdl, ho, heq⟩
      simp only [origin2, treeAt, Equiv.symm_apply_apply] at ho
      have h1 : getCoord y (c₁ y) = f₁ y := by
        dsimp only [c₁, getCoord, f₁]; rw [if_pos hdl, ha, Option.getD_some]; exact ho.2.symm
      refine ⟨hdl, h1, ?_⟩
      dsimp only [c₂, getCoord, f₂]
      split_ifs with hsame
      · rcases Prod.mk.inj hsame with ⟨rfl, rfl⟩
        exact heq.trans h1
      · exact heq
    refine (chance_mono_uniform himp).trans ?_
    rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c hE₁ hE₂
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
    exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring_nf; exact le_rfl

/-- `B4eNK` probability bound: `≤ r^2 * n * 24 * N / radix^2`. -/
theorem prob_B4eNK (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (B4eNK U e family w8 t) ≤
      (r : ℝ) ^ 2 * (n : ℝ) * 24 * (N : ℝ) / ((radix : ℝ) ^ 2) := by
  let Ev (p : Fin r × Fin r × Fin n × Fin 8 × Fin 3 × Leaf) (y : CoinsForNK n r) : Prop :=
    let ⟨j₁, j₂, m₁, i₁, trIdx₁, u₁⟩ := p
    let tr := trOf y 0
    j₁ < j₂ ∧ ∃ b₁, tr.askKey j₁ = some b₁ ∧ tr.askStore j₁ b₁ = none ∧
      isDeepLeafNK e (y.1 m₁) (treeAt i₁ trIdx₁ (vertex (.inl u₁))) ∧
      origin2 (y.1 m₁) b₁ (treeAt i₁ trIdx₁ (vertex (.inl u₁))) ∧
      y.2 j₂ = y.2 j₁
  have hsub : ∀ y, B4eNK U e family w8 t y →
      ∃ p : Fin r × Fin r × Fin n × Fin 8 × Fin 3 × Leaf, Ev p y := by
    rintro y ⟨j₁, j₂, hlt, ⟨b₁, m₁, i₁, trIdx₁, u₁, ha, hs, hdl, ho⟩, heq⟩
    exact ⟨(j₁, j₂, m₁, i₁, trIdx₁, u₁), hlt, b₁, ha, hs, hdl, ho, heq⟩
  refine (chance_mono_uniform hsub).trans ((chance_exists_fintype _).trans ?_)
  have hterm : ∀ p : Fin r × Fin r × Fin n × Fin 8 × Fin 3 × Leaf,
      V2.ZK3.Honest.chance μ (Ev p) ≤ 1 / ((radix : ℝ) ^ 2) := by
    rintro ⟨j₁, j₂, m₁, i₁, trIdx₁, u₁⟩
    by_cases hlt : j₁ < j₂
    · let c₁ : CoinsForNK n r → Coord n r := fun _ => .inl (m₁, treeSlot ((i₁, trIdx₁), .inl u₁))
      let c₂ : CoinsForNK n r → Coord n r := fun _ => .inr j₂
      let E : CoinsForNK n r → Prop := fun y => isDeepLeafNK e (y.1 m₁) (treeAt i₁ trIdx₁ (vertex (.inl u₁)))
      let f₁ : CoinsForNK n r → V2.Sound.RO.Digest := fun y =>
        if E y then leafDigest (((trOf y 0).askKey j₁).getD []) else 0
      let f₂ : CoinsForNK n r → V2.Sound.RO.Digest := fun y => y.2 j₁
      have hne_c : ∀ y, E y → c₁ y ≠ c₂ y := fun _ _ h => by cases h
      have hE₁ : ∀ y d, E (setCoord y (c₁ y) d) ↔ E y := fun y d => by
        dsimp only [E, c₁, setCoord]; rw [Function.update_self]
        exact update_treeSlot_isDeepLeafNK e (y.1 m₁) _ _ d _
      have hE₂ : ∀ y d, E (setCoord y (c₂ y) d) ↔ E y := fun _ _ => Iff.rfl
      have htr_inv₁ : ∀ y d, E y → trOf (setCoord y (c₁ y) d) 0 = trOf y 0 := fun y d hEy => by
        have hnop : ¬ isOpenedLeafNK e (y.1 m₁) i₁ trIdx₁ u₁ := by
          obtain ⟨i', t', u', heq, hnf⟩ := hEy
          have h1 := Prod.mk.inj (Sum.inl.inj heq)
          rcases Prod.mk.inj h1.1 with ⟨rfl, rfl⟩
          obtain rfl := Sum.inl.inj (vertex.injective h1.2)
          exact fun ⟨hw, q, hq', ln, hln, hloc⟩ => hnf ⟨hw, q, hq', ln, hln, by rw [hloc]⟩
        apply traceIdealNK_eq_of_payOut_eq
        · rfl
        · intro m₀ idx'
          by_cases hm₀ : m₀ = m₁
          · subst hm₀; dsimp only [c₁, setCoord]; rw [Function.update_self, hw8f idx']
            exact report8NK_indep_unopened_salt_render e (statement (family idx')) (w8 idx').D (w8 idx').vt (actOf idx')
              (y.1 m₀) i₁ trIdx₁ u₁ d hnop
          · dsimp only [c₁, setCoord]; rw [Function.update_of_ne hm₀]
      have hak_inv₂ : ∀ y d, (trOf (setCoord y (c₂ y) d) 0).askKey j₁ = (trOf y 0).askKey j₁ := fun y d =>
        (traceIdealNK_ask_indep_ge U e (statement ∘ family) w8 t start (setCoord y (c₂ y) d) y 0 j₁ rfl
          (fun j' hj' => by dsimp only [setCoord, c₂]; exact Function.update_of_ne (Fin.ne_of_lt (lt_trans hj' hlt)) d y.2)).1
      have hf₁₁ : ∀ y d, f₁ (setCoord y (c₁ y) d) = f₁ y := fun y d => by
        by_cases hEy : E y
        · dsimp only [f₁]; rw [if_pos ((hE₁ y d).mpr hEy), if_pos hEy, htr_inv₁ y d hEy]
        · dsimp only [f₁]; rw [if_neg (mt (hE₁ y d).mp hEy), if_neg hEy]
      have hf₁₂ : ∀ y d, f₁ (setCoord y (c₂ y) d) = f₁ y := fun y d => by
        dsimp only [f₁]; rw [hak_inv₂ y d]; simp only [hE₂ y d]
      have hf₂₁ : ∀ y d, f₂ (setCoord y (c₁ y) d) = f₂ y := fun _ _ => rfl
      have hf₂₂ : ∀ y d, f₂ (setCoord y (c₂ y) d) = f₂ y := fun y d => by
        dsimp only [f₂, setCoord, c₂]; exact Function.update_of_ne (Fin.ne_of_lt hlt) d y.2
      have himp : ∀ y, Ev (j₁, j₂, m₁, i₁, trIdx₁, u₁) y → E y ∧ getCoord y (c₁ y) = f₁ y ∧ getCoord y (c₂ y) = f₂ y := by
        rintro y ⟨_, b₁, ha, _, hdl, ho, heq⟩
        simp only [origin2, treeAt, Equiv.symm_apply_apply] at ho
        refine ⟨hdl, ?_, heq⟩
        dsimp only [c₁, getCoord, f₁]; rw [if_pos hdl, ha, Option.getD_some]; exact ho.2.symm
      refine (chance_mono_uniform himp).trans ?_
      rw [chance_guess2_adapt E c₁ c₂ f₁ f₂ hne_c hE₁ hE₂
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hf₁₁ hf₁₂ hf₂₁ hf₂₂]
      exact div_le_div_of_nonneg_right (chance_le_one_uniform _) (sq_nonneg _)
    · have h0 : V2.ZK3.Honest.chance μ (Ev (j₁, j₂, m₁, i₁, trIdx₁, u₁)) = 0 := by
        rw [chance_uniform_eq]
        have : Finset.univ.filter (Ev (j₁, j₂, m₁, i₁, trIdx₁, u₁)) = ∅ := by
          ext y; simp [Ev, hlt]
        rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [h0]; exact div_nonneg zero_le_one (sq_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring_nf; exact le_rfl

/-- Combined tree-path bad event (`B4aNK ∨ B4bNK ∨ B4cNK ∨ B4dNK ∨ B4eNK`) for `KeyTapeMatchingFourNK`. -/
def pathHitNK (y : CoinsForNK n r) : Prop :=
  B4aNK U e family w8 t y ∨ B4bNK U e family w8 t y ∨ B4cNK U e family w8 t y ∨
  B4dNK U e family w8 t y ∨ B4eNK U e family w8 t y

/-- **Tree-path bad-event bound (`≤ treeCostNK n r`)** matching `nkmodel/PrivacyNK.lean` exactly. -/
theorem prob_pathHitNK
    (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (pathHitNK U e family w8 t) ≤ treeCostNK n r := by
  have u1 := chance_union_uniform (B4aNK U e family w8 t)
    (fun y => B4bNK U e family w8 t y ∨ B4cNK U e family w8 t y ∨ B4dNK U e family w8 t y ∨ B4eNK U e family w8 t y)
  have u2 := chance_union_uniform (B4bNK U e family w8 t)
    (fun y => B4cNK U e family w8 t y ∨ B4dNK U e family w8 t y ∨ B4eNK U e family w8 t y)
  have u3 := chance_union_uniform (B4cNK U e family w8 t)
    (fun y => B4dNK U e family w8 t y ∨ B4eNK U e family w8 t y)
  have u4 := chance_union_uniform (B4dNK U e family w8 t) (B4eNK U e family w8 t)
  have b4a := prob_B4aNK U e family w8 actOf t hw8f
  have b4b := prob_B4bNK U e family w8 actOf t hw8f
  have b4c := prob_B4cNK U e family w8 actOf t hw8f
  have b4d := prob_B4dNK U e family w8 actOf t hw8f
  have b4e := prob_B4eNK U e family w8 actOf t hw8f
  have hreads : V2.ZK3.Pin3.reads drawsNK = internal := by decide
  have hsum :
      (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 / ((radix : ℝ) ^ 2) +
      2 * (n : ℝ) * 24 * ((N / 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 / ((radix : ℝ) ^ 2) +
      (n : ℝ) * 24 * ((N - 1 : ℕ) : ℝ) * (r : ℝ) / ((radix : ℝ) ^ 2) +
      (n : ℝ) * 24 * (N : ℝ) * (r : ℝ) * ((n * internal : ℕ) : ℝ) / ((radix : ℝ) ^ 2) +
      (r : ℝ) ^ 2 * (n : ℝ) * 24 * (N : ℝ) / ((radix : ℝ) ^ 2) =
      treeCostNK n r := by
    unfold treeCostNK; rw [hreads]; ring
  unfold pathHitNK
  linarith

/-- **Complete `GoodIdealNK` complement bound (`≤ publicationNK n r + treeCostNK n r`)**. -/
theorem goodIdealNK_compl_bound
    (hw8f : ∀ idx, (w8 idx).f = realFamilyNK e (statement (family idx)) (w8 idx).D (actOf idx)) :
    V2.ZK3.Honest.chance μ (fun y => ¬ GoodIdealNK U e family w8 t y) ≤
      publicationNK n r + treeCostNK n r := by
  have hsub : ∀ y, ¬ GoodIdealNK U e family w8 t y →
      publishHitNK U e family w8 t y ∨ pathHitNK U e family w8 t y := by
    intro y hng
    by_contra hnone
    push Not at hnone
    obtain ⟨hp1, hp2⟩ := hnone
    unfold publishHitNK at hp1
    unfold pathHitNK at hp2
    push Not at hp1 hp2
    exact hng ⟨hp1.1, hp1.2.1, hp1.2.2, hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, hp2.2.2.2.2⟩
  refine (chance_mono_uniform hsub).trans ((chance_union_uniform _ _).trans ?_)
  exact add_le_add (prob_publishHitNK U e family w8 actOf t hw8f)
    (prob_pathHitNK U e family w8 actOf t hw8f)

end BadBoundsNK

#print axioms report8NK_congr_disclosed
#print axioms report8NK_indep_undisclosed_child
#print axioms report8NK_indep_nonwin_root
#print axioms report8NK_deepAgreeNK
#print axioms report8SkipNK_indep_hashAt
#print axioms report8NK_two_outcomes
#print axioms reachNK_fresh
#print axioms attemptLiveNK_prob
#print axioms prob_B1NK
#print axioms prob_B2NK
#print axioms prob_B3AtNK
#print axioms prob_publishHitNK
#print axioms prob_pathHitNK
#print axioms goodIdealNK_compl_bound

end V2.NKWallet.Join.RenderMeasureNK
