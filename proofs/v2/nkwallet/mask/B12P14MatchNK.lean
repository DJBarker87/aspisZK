import nkwallet.mask.B12P14CausalNK
import B12P14Match
import B12Adaptivity

/-!
# NK Attempt Matching, Unopened-Salt Invariance, and Deep-Leaf Predicates (`B12P14MatchNK`)

Ports the NK-dependent layer of `B12P14ReplayDeep.lean`, `B12P14Match.lean`, and
`B12Adaptivity.lean` onto the `V2-PIN-8` / `NKSPLIT` layout driven by the certified
NK rank guard `check12NK` / `check12NK3` (`fourNK`, `ColumnsNK.passes`).

Provides:
1. `Witness8NK`: bundled NK payment witness `(D, vt, f, norm)` for `coeffRelationNK`.
2. `attemptLiveNK`, `wonAttemptNK`, `isFrontierLeafNK`, `isOpenedLeafNK`, `isDeepLeafNK`:
   exact NK attempt-liveness, winning-attempt, frontier-leaf, opened-leaf, and deep-leaf
   predicates driven by `check12NK`.
3. `wonAttemptNK_unique`, `attemptLiveNK_succ`, `update_treeSlot_*`:
   structural lemmas linking attempt liveness to `check12NK e node5 _ ≠ .inr (some _)`.
4. `emit_realFamilyNK_eq`: exact emission identity for `realFamilyNK` at the winning attempt.
5. `observe8NK_congr` and `report8NK_indep_unopened_salt`: proves that `report8NK` depends
   only on disclosed transcript/frontier slots and is completely invariant under updating
   any unopened leaf salt slot `treeSlot ((i, t), .inl u)` — the key independence property
   driving `B4bNK..B4eNK` and `swapCoinsNK`.
-/

noncomputable section
namespace V2.NKWallet.Mask.MatchNK

open PMF Finset
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.IOP.Payment.NKCopy
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK5 V2.ZK5.Concrete
open V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩
local notation "node5" => V2.ZK5.Honest.Trial.Domain.node

attribute [local irreducible] coeffRelationNK baseNK

/-! ## 1. Bundled NK attempt witness (`Witness8NK`) and NK attempt predicates -/

/-- Bundled attempt-indexed NK witness for an online payment input `a`. -/
structure Witness8NK (a : Online.Input) where
  D : Geometry M F G
  vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)
  f : Family8NK a D
  norm : normalNK vt.val

/-- Attempt `i` is live under the certified NK rank guard `check12NK` if its draws succeed
and every earlier attempt `j < i` succeeded its draws and returned a retry (`.inl _`). -/
def attemptLiveNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) : Prop :=
  (coinsAt e x).ok i = true ∧
  ∀ j < i, (coinsAt e x).ok j = true ∧
    (check12NK e node5 ((byQuery x).1 j).2.2).isLeft = true

/-- Attempt `i` wins under `check12NK` if it is live and `check12NK` accepts its pool draw. -/
def wonAttemptNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) : Prop :=
  attemptLiveNK e x i ∧
    check12NK e node5 ((byQuery x).1 i).2.2 = .inr (some ((byQuery x).1 i).2.2)

/-- Leaf `u` of tree `(i, t)` is a frontier leaf if attempt `i` wins and `u` shares a
height-1 parent with a queried scan leaf. -/
def isFrontierLeafNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3) (u : Leaf) : Prop :=
  wonAttemptNK e x i ∧
    ∃ q : V2.Sound.Sample, chooseSet ((byQuery x).1 i).2.2.1.2 = some q ∧
      ∃ l ∈ q.val, location t l / 2 = u.val / 2

/-- Leaf `u` of tree `(i, t)` is opened if attempt `i` wins and `u` is itself a queried scan leaf. -/
def isOpenedLeafNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (t : Fin 3) (u : Leaf) : Prop :=
  wonAttemptNK e x i ∧
    ∃ q : V2.Sound.Sample, chooseSet ((byQuery x).1 i).2.2.1.2 = some q ∧
      ∃ l ∈ q.val, location t l = u.val

/-- Deep-leaf event under `check12NK`: a leaf hash event not on the disclosed frontier. -/
def isDeepLeafNK (e : Fin orderF ≃ F) (x : AllWords) (ev : Event) : Prop :=
  ∃ (i : Fin 8) (t : Fin 3) (u : Leaf),
    ev = treeAt i t (vertex (.inl u)) ∧ ¬ isFrontierLeafNK e x i t u

/-- At most one attempt wins on any tape `x`. -/
theorem wonAttemptNK_unique (e : Fin orderF ≃ F) (x : AllWords) {i j : Fin 8}
    (hi : wonAttemptNK e x i) (hj : wonAttemptNK e x j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hleft := (hj.1.2 i hlt).2
    rw [hi.2] at hleft
    simp at hleft
  · have hleft := (hi.1.2 j hgt).2
    rw [hj.2] at hleft
    simp at hleft

/-- Step-down property for `attemptLiveNK`: reaching attempt `i + 1` implies attempt `i` was
live and missed the certified NK rank guard `check12NK`. -/
theorem attemptLiveNK_succ (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8) (hi : i.val + 1 < 8)
    (h : attemptLiveNK e x ⟨i.val + 1, hi⟩) :
    attemptLiveNK e x i ∧ check12NK e node5 ((byQuery x).1 i).2.2 ≠ .inr (some ((byQuery x).1 i).2.2) := by
  have hlt : i < ⟨i.val + 1, hi⟩ := by simp [Fin.lt_def]
  obtain ⟨hok, hleft⟩ := h.2 i hlt
  refine ⟨⟨hok, fun j hj => h.2 j (lt_trans hj hlt)⟩, ?_⟩
  intro heq
  rw [heq] at hleft
  simp at hleft

/-- Updating any tree slot leaves `attemptLiveNK`, `wonAttemptNK`, `isFrontierLeafNK`,
`isOpenedLeafNK`, and `isDeepLeafNK` identically unchanged. -/
theorem update_treeSlot_attemptLiveNK (e : Fin orderF ≃ F) (x : AllWords)
    (t0 : Forest.Tree) (a0 : Leaf ⊕ Vertex) (d : V2.Sound.RO.Digest) (i : Fin 8) :
    attemptLiveNK e (Function.update x (treeSlot (t0, a0)) d) i ↔ attemptLiveNK e x i := by
  simp only [attemptLiveNK, update_treeSlot_byQuery_fst, update_treeSlot_coinsAt_ok]

theorem update_treeSlot_wonAttemptNK (e : Fin orderF ≃ F) (x : AllWords)
    (t0 : Forest.Tree) (a0 : Leaf ⊕ Vertex) (d : V2.Sound.RO.Digest) (i : Fin 8) :
    wonAttemptNK e (Function.update x (treeSlot (t0, a0)) d) i ↔ wonAttemptNK e x i := by
  simp only [wonAttemptNK, update_treeSlot_attemptLiveNK, update_treeSlot_byQuery_fst]

theorem update_treeSlot_isFrontierLeafNK (e : Fin orderF ≃ F) (x : AllWords)
    (t0 : Forest.Tree) (a0 : Leaf ⊕ Vertex) (d : V2.Sound.RO.Digest)
    (i : Fin 8) (t : Fin 3) (u : Leaf) :
    isFrontierLeafNK e (Function.update x (treeSlot (t0, a0)) d) i t u ↔
      isFrontierLeafNK e x i t u := by
  simp only [isFrontierLeafNK, update_treeSlot_wonAttemptNK, update_treeSlot_byQuery_fst]

theorem update_treeSlot_isOpenedLeafNK (e : Fin orderF ≃ F) (x : AllWords)
    (t0 : Forest.Tree) (a0 : Leaf ⊕ Vertex) (d : V2.Sound.RO.Digest)
    (i : Fin 8) (t : Fin 3) (u : Leaf) :
    isOpenedLeafNK e (Function.update x (treeSlot (t0, a0)) d) i t u ↔
      isOpenedLeafNK e x i t u := by
  simp only [isOpenedLeafNK, update_treeSlot_wonAttemptNK, update_treeSlot_byQuery_fst]

theorem update_treeSlot_isDeepLeafNK (e : Fin orderF ≃ F) (x : AllWords)
    (t0 : Forest.Tree) (a0 : Leaf ⊕ Vertex) (d : V2.Sound.RO.Digest) (ev : Event) :
    isDeepLeafNK e (Function.update x (treeSlot (t0, a0)) d) ev ↔ isDeepLeafNK e x ev := by
  simp only [isDeepLeafNK, update_treeSlot_isFrontierLeafNK]

/-! ## 2. Emission identity (`emit_realFamilyNK_eq`) and unopened-salt invariance of `report8NK` -/

/-- Exact emission identity: at any pool draw `z`, `realFamilyNK` produces the exact NK
base-trace opening, `430`-entry displacement, and `139`-link message vector. -/
theorem emit_realFamilyNK_eq (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (u : Schedule.Rest) (idx : Fin 8) (z : PoolNK)
    (x1 : V M 8246) (y0 : V F 3072) :
    let p := V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining z)
    let raw := replies (nodes (tape u z)) idx
    let act := actOf x1 (copyCh e raw)
    let fix := realFixedNK e vt.1 x1 raw act
    let uc := correctedNK p (takeNK y0)
    let fixFam := realFamilyNK e a D actOf u idx vt x1 (V2.ZK5.Honest.Trial.remaining z)
    (openingsNK p uc + displacementNK p fixFam.batch fixFam.active =
      openingsNK p uc + displacementNK p fix.batch fix.active) ∧
    (messageNK p a.statement fixFam (V2.ZK5.Honest.value e 21 z.2) uc =
      messageNK p a.statement fix (V2.ZK5.Honest.value e 21 z.2) uc) := by
  have hfam := realFamilyNK_eq e a D actOf u idx vt x1 z
  exact ⟨by rw [hfam], by rw [hfam]⟩

/-- Congruence lemma for `observe8NK`: on the same sample bundle `t`, matching families and
accepting encoders yield identical outcomes. -/
theorem observe8NK_congr {Z : Type} (e : Fin orderF ≃ F) (s : Statement) (D : Geometry M F G)
    (f₁ f₂ : Fin 8 → CoeffFamilyNK s D) (v : V2.ZK5.Honest.ValidTrace (coeffRelationNK s D))
    (enc₁ enc₂ : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → Z)
    (err : List V2.ZK3.Honest.Reason → Bool → Z)
    (fail : List V2.ZK3.Honest.Reason → Z)
    (n : ℕ) (t : Fin n → Observer.Sample) (rs : List V2.ZK3.Honest.Reason)
    (hf : ∀ k, k < n →
      f₁ (Fin.ofNat 8 (rs.length + k)) = f₂ (Fin.ofNat 8 (rs.length + k)))
    (he : ∀ rs' i b z, rs'.length < rs.length + n →
      check12NK3 e node5 i = .inr (some i) →
      enc₁ rs' i b z = enc₂ rs' i b z) :
    observe8NK e s D f₁ v enc₁ err fail n t rs =
      observe8NK e s D f₂ v enc₂ err fail n t rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    unfold observe8NK
    dsimp only
    split_ifs
    · rfl
    · rfl
    · rfl
    · simp only [Observer.readVec]
      split_ifs
      · cases hg : check12NK3 e node5 (t 0).2.2 with
        | inl r =>
          apply ih (Fin.tail t) (rs ++ [r])
          · intro k hk
            simpa only [List.length_append, List.length_singleton, Nat.add_assoc,
              Nat.add_comm 1 k] using hf (k + 1) (by omega)
          · intro rs' i b z hlen hi
            exact he rs' i b z (by simp only [List.length_append, List.length_singleton] at hlen; omega) hi
        | inr opt =>
          cases opt with
          | none => rfl
          | some i =>
            have h0 := hf 0 (by omega)
            simp only [Nat.add_zero] at h0
            have hgi : check12NK3 e node5 i = .inr (some i) := by
              have h12 := (check12NK3_some_iff e node5 (t 0).2.2 i).mp hg
              obtain ⟨_, _, _, rfl⟩ := (publishes12NK e node5 (t 0).2.2 i).mp h12
              exact hg
            rw [h0]
            exact he rs i _ _ (by omega) hgi
      · rfl
      · rfl
      · rfl

attribute [local irreducible] check12NK check12NK3
  freeMapNK V2.ZK5.Concrete.full blocksNK correctedNK displacementNK messageNK openingsNK
  V2.ZK3.Hybrid.Lazy.Forest.tapes PrivateDraws.baseWord PrivateDraws.pairRead
  V2.ZK5.Honest.Trial.pointsOf

private theorem observe8NK_step_congr (e : Fin orderF ≃ F) (s : Statement) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK s D))
    (f1 f2 : Fin 8 → CoeffFamilyNK s D)
    (r1 r2 : List V2.ZK3.Honest.Reason → PoolNK → V2.ZK5.Base M → JointSpace × V F 270 → Outcome)
    (x : AllWords) (hf12 : ∀ k, f1 k = f2 k)
    (hrend : ∀ (rs : List V2.ZK3.Honest.Reason) (idx : Fin 8)
      (_ : rs.length = idx.val) (_ : wonAttemptNK e x idx)
      (b : V2.ZK5.Base M) (o : JointSpace × V F 270),
      r1 rs ((byQuery x).1 idx).2.2 b o = r2 rs ((byQuery x).1 idx).2.2 b o)
    (n : ℕ) (rs : List V2.ZK3.Honest.Reason) (hlen : rs.length + n = 8)
    (hprev : ∀ j : Fin 8, j.val < rs.length →
      (coinsAt e x).ok j = true ∧ (check12NK e node5 ((byQuery x).1 j).2.2).isLeft = true) :
    observe8NK e s D f1 vt r1 Online.failed (fun _ => .failedSeed) n
      (fun k => (byQuery x).1 ⟨rs.length + k.val, by have := k.isLt; omega⟩) rs =
    observe8NK e s D f2 vt r2 Online.failed (fun _ => .failedSeed) n
      (fun k => (byQuery x).1 ⟨rs.length + k.val, by have := k.isLt; omega⟩) rs := by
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
      · cases hg : check12NK3 e node5 ((byQuery x).1 idx).2.2 with
        | inl r =>
          have hleft : (check12NK e node5 ((byQuery x).1 idx).2.2).isLeft = true := by
            unfold check12NK3 at hg
            cases hc : check12NK e node5 ((byQuery x).1 idx).2.2 with
            | inl _ => rfl
            | inr opt => rw [hc] at hg; cases hg
          have hok : (coinsAt e x).ok idx = true :=
            (supply_ok_iff e (byQuery x).1 idx).mpr ⟨h1, h2, h3, (usable_iff_readVec e _).mpr ⟨h4, h5, h6⟩⟩
          have htail : Fin.tail (fun k : Fin (n + 1) => (byQuery x).1 ⟨rs.length + k.val, by have := k.isLt; omega⟩) =
              (fun k : Fin n => (byQuery x).1 ⟨(rs ++ [r]).length + k.val, by have := k.isLt; simp; omega⟩) := by
            funext k; exact congrArg (byQuery x).1 (Fin.ext (by simp; omega))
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
            have h12 : check12NK e node5 ((byQuery x).1 idx).2.2 = .inr (some z) :=
              (check12NK3_some_iff e node5 _ z).mp hg
            obtain ⟨_, _, _, hzeq⟩ := (publishes12NK e node5 _ z).mp h12
            subst hzeq
            have hok : (coinsAt e x).ok idx = true :=
              (supply_ok_iff e (byQuery x).1 idx).mpr ⟨h1, h2, h3, (usable_iff_readVec e _).mpr ⟨h4, h5, h6⟩⟩
            have hwon : wonAttemptNK e x idx := ⟨⟨hok, fun j hj => hprev j hj⟩, h12⟩
            rw [hf12 (Fin.ofNat 8 rs.length)]
            exact hrend rs idx rfl hwon _ _
      · rfl
      · rfl
      · rfl

/-- `report8NK` with `realFamilyNK` is completely invariant under updating any unopened leaf
salt slot `treeSlot ((i, t), .inl u)` of `x : AllWords`! -/
theorem report8NK_indep_unopened_salt (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (x : AllWords) (i : Fin 8) (t : Fin 3) (u : Leaf) (d : V2.Sound.RO.Digest)
    (hnop : ¬ isOpenedLeafNK e x i t u) :
    report8NK e (renderPayment e a) D vt (realFamilyNK e a D actOf)
      (Function.update x (treeSlot ((i, t), .inl u)) d) =
    report8NK e (renderPayment e a) D vt (realFamilyNK e a D actOf) x := by
  let x' := Function.update x (treeSlot ((i, t), .inl u)) d
  have hfst : (byQuery x').1 = (byQuery x).1 := update_treeSlot_byQuery_fst x (i, t) (.inl u) d
  have hhash : ∀ (i' : Fin 8) (m' : Fin 245), x' (hashAt (i', m')) = x (hashAt (i', m')) := by
    intro i' m'
    have hne : hashAt (i', m') ≠ treeSlot ((i, t), .inl u) := by
      intro h; simp only [hashAt, treeSlot, Schedule.prior, Equiv.apply_eq_iff_eq, reduceCtorEq] at h
    exact Function.update_of_ne hne d x
  have hroot : ∀ (i' : Fin 8) (t' : Fin 3),
      x' (treeSlot ((i', t'), .inr 0)) = x (treeSlot ((i', t'), .inr 0)) := by
    intro i' t'
    exact Function.update_of_ne (slot_ne_salt (i', t') (i, t) 0 u) d x
  have hfam : ∀ (k : Fin 8),
      realFamilyNK e a D actOf (byQuery x').2 k = realFamilyNK e a D actOf (byQuery x).2 k := by
    intro k
    funext vt' x1 rest
    have h1 := realFamilyNK_eq e a D actOf (byQuery x').2 k vt' x1 ((byQuery x').1 k).2.2
    have h2 := realFamilyNK_eq e a D actOf (byQuery x).2 k vt' x1 ((byQuery x).1 k).2.2
    change realFamilyNK e a D actOf (byQuery x').2 k vt' x1 (V2.ZK5.Honest.Trial.remaining ((byQuery x').1 k).2.2) =
      realFamilyNK e a D actOf (byQuery x).2 k vt' x1 (V2.ZK5.Honest.Trial.remaining ((byQuery x).1 k).2.2)
    rw [h1, h2]
    have hraw : replies (nodes (tape (byQuery x').2 ((byQuery x').1 k).2.2)) k =
        replies (nodes (tape (byQuery x).2 ((byQuery x).1 k).2.2)) k := by
      funext m
      change tape (byQuery x').2 ((byQuery x').1 k).2.2 (hashAt (k, m)) =
        tape (byQuery x).2 ((byQuery x).1 k).2.2 (hashAt (k, m))
      rw [tape_hashAt_same x' k m, tape_hashAt_same x k m, hhash k m]
    rw [hraw]
  have hrend : ∀ (rs : List V2.ZK3.Honest.Reason) (idx : Fin 8)
      (hrslen : rs.length = idx.val) (hwon : wonAttemptNK e x idx)
      (b : V2.ZK5.Base M) (o : JointSpace × V F 270),
      renderPayment e a (byQuery x').2 rs ((byQuery x).1 idx).2.2 b o =
        renderPayment e a (byQuery x).2 rs ((byQuery x).1 idx).2.2 b o := by
    intro rs idx hrslen hwon b o
    have hidx_eq : Fin.ofNat 8 rs.length = idx := Fin.ext (by rw [hrslen]; exact Nat.mod_eq_of_lt idx.isLt)
    have hraw_eq : replies (nodes (tape (byQuery x').2 ((byQuery x).1 idx).2.2)) idx =
        replies (nodes (tape (byQuery x).2 ((byQuery x).1 idx).2.2)) idx := by
      funext m0
      change tape (byQuery x').2 ((byQuery x).1 idx).2.2 (hashAt (idx, m0)) =
        tape (byQuery x).2 ((byQuery x).1 idx).2.2 (hashAt (idx, m0))
      have hL : tape (byQuery x').2 ((byQuery x).1 idx).2.2 (hashAt (idx, m0)) = x' (hashAt (idx, m0)) := by
        rw [← hfst]; exact tape_hashAt_same x' idx m0
      rw [hL, tape_hashAt_same x idx m0, hhash idx m0]
    simp only [renderPayment, Wire.assemble, hidx_eq]
    unfold conclude
    rw [assembledScan, assembledScan, hraw_eq]
    have hch : challenges (replies (nodes (tape (byQuery x).2 ((byQuery x).1 idx).2.2)) idx) =
        ((byQuery x).1 idx).2.2 := challenged _ _ idx
    rw [hch]
    cases hqset : chooseSet ((byQuery x).1 idx).2.2.1.2 with
    | none => rfl
    | some q =>
      apply congrArg (Outcome.published idx q)
      funext ev
      unfold release
      by_cases hdisc : disclose idx q ev
      · rw [ite_eq_left hdisc, ite_eq_left hdisc]
        rcases ev with ⟨⟨i', t'⟩, v⟩ | ⟨i', m'⟩
        · have hi' : i' = idx := hdisc.1; subst i'
          change some (tree (tape (byQuery x').2 ((byQuery x).1 idx).2.2) _ (idx, t') v,
              tape (byQuery x').2 ((byQuery x).1 idx).2.2 (Online.slot (treeAt idx t' v))) =
            some (tree (tape (byQuery x).2 ((byQuery x).1 idx).2.2) _ (idx, t') v,
              tape (byQuery x).2 ((byQuery x).1 idx).2.2 (Online.slot (treeAt idx t' v)))
          rw [Option.some.injEq, Prod.mk.injEq]
          refine ⟨?_, ?_⟩
          · obtain ⟨av, rfl⟩ := vertex.surjective v
            rcases av with ul | qp
            · simp only [tree, Equiv.symm_apply_apply]
              rw [tape_treeSlot x' _ (idx, t') (.inl ul), tape_treeSlot x _ (idx, t') (.inl ul)]
              have hop : isOpenedLeafNK e x idx t' ul :=
                ⟨hwon, q, hqset, disclose_leaf_eq idx q t' ul hdisc⟩
              have hne : treeSlot ((idx, t'), .inl ul) ≠ treeSlot ((i, t), .inl u) := by
                intro h
                have heq := treeSlot_injective h
                rcases Prod.mk.inj heq with ⟨ht, hu⟩
                rcases Prod.mk.inj ht with ⟨rfl, rfl⟩
                obtain rfl := Sum.inl.inj hu
                exact hnop hop
              rw [show x' (treeSlot ((idx, t'), .inl ul)) = x (treeSlot ((idx, t'), .inl ul)) from
                Function.update_of_ne hne d x]
            · simp only [tree, Equiv.symm_apply_apply]
              change branch (tape (byQuery x').2 _ (treeSlot ((idx, t'), .inr (Forest.left qp))))
                  (tape (byQuery x').2 _ (treeSlot ((idx, t'), .inr (Forest.right qp)))) =
                branch (tape (byQuery x).2 _ (treeSlot ((idx, t'), .inr (Forest.left qp))))
                  (tape (byQuery x).2 _ (treeSlot ((idx, t'), .inr (Forest.right qp))))
              rw [tape_treeSlot, tape_treeSlot, tape_treeSlot, tape_treeSlot]
              exact congrArg₂ branch
                (Function.update_of_ne (slot_ne_salt (idx, t') (i, t) (Forest.left qp) u) d x)
                (Function.update_of_ne (slot_ne_salt (idx, t') (i, t) (Forest.right qp) u) d x)
          · change tape (byQuery x').2 _ (treeSlot ((idx, t'), .inr v)) =
              tape (byQuery x).2 _ (treeSlot ((idx, t'), .inr v))
            rw [tape_treeSlot, tape_treeSlot]
            exact Function.update_of_ne (slot_ne_salt (idx, t') (i, t) v u) d x
        · have hi' : i' = idx := hdisc; subst i'
          have hrt_eq : ∀ t' : Fin 3,
              root (nodes (tape (byQuery x').2 ((byQuery x).1 idx).2.2)) idx t' =
              root (nodes (tape (byQuery x).2 ((byQuery x).1 idx).2.2)) idx t' := fun t' => by
            change tape (byQuery x').2 _ (treeSlot ((idx, t'), .inr 0)) =
              tape (byQuery x).2 _ (treeSlot ((idx, t'), .inr 0))
            rw [tape_treeSlot, tape_treeSlot, hroot idx t']
          change (absorb (tape (byQuery x').2 ((byQuery x).1 idx).2.2) _ e a idx m').map
              (fun k => (k, tape (byQuery x').2 ((byQuery x).1 idx).2.2 (hashAt (idx, m')))) =
            (absorb (tape (byQuery x).2 ((byQuery x).1 idx).2.2) _ e a idx m').map
              (fun k => (k, tape (byQuery x).2 ((byQuery x).1 idx).2.2 (hashAt (idx, m'))))
          have hslot_m : tape (byQuery x').2 ((byQuery x).1 idx).2.2 (hashAt (idx, m')) =
              tape (byQuery x).2 ((byQuery x).1 idx).2.2 (hashAt (idx, m')) := by
            have hL : tape (byQuery x').2 ((byQuery x).1 idx).2.2 (hashAt (idx, m')) = x' (hashAt (idx, m')) := by
              rw [← hfst]; exact tape_hashAt_same x' idx m'
            rw [hL, tape_hashAt_same x idx m', hhash idx m']
          rw [hslot_m]
          apply congrArg (Option.map _)
          unfold Wire.absorb contents
          simp only [hraw_eq, hrt_eq]
      · rw [ite_eq_right hdisc, ite_eq_right hdisc]
  change observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x').2) vt
      (renderPayment e a (byQuery x').2) Online.failed (fun _ => .failedSeed) 8 (byQuery x').1 [] =
    observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x).2) vt
      (renderPayment e a (byQuery x).2) Online.failed (fun _ => .failedSeed) 8 (byQuery x).1 []
  rw [hfst]
  simpa only [List.length_nil, zero_add] using
    observe8NK_step_congr e a.statement D vt
      (realFamilyNK e a D actOf (byQuery x').2) (realFamilyNK e a D actOf (byQuery x).2)
      (renderPayment e a (byQuery x').2) (renderPayment e a (byQuery x).2)
      x hfam hrend 8 [] rfl (fun _ h => absurd h (Nat.not_lt_zero _))

#print axioms wonAttemptNK_unique
#print axioms attemptLiveNK_succ
#print axioms update_treeSlot_isDeepLeafNK
#print axioms emit_realFamilyNK_eq
#print axioms observe8NK_congr
#print axioms report8NK_indep_unopened_salt

end V2.NKWallet.Mask.MatchNK
