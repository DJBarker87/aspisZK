import nkwallet.join.ReplayDeepNK
import nkwallet.join.RenderInjectNK
import nkwallet.join.RealCausalNK
import B12P14Match

/-!
# Exact Outcome Equality Between Real Masked NK `runPaymentNK` and Ideal `report8NK` (`MatchRealNK`)

Ports `B12P14Match.lean` onto `RealArithInstanceNK.realArithNK` / `renderPaymentNK`,
`ReplayDeepNK`, `RenderInjectNK` (`report8NK`), and `GuardSZ.check12NK` / `check12NK3`.
Proves `realArithNK_matches_report8NK`: on any injective deep-clear tape `x`,
`(runPaymentNK R e ⟨a.bytes, arith⟩ h0 x).1 = report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x`.
-/

noncomputable section
namespace V2.NKWallet.Join.MatchRealNK

open PMF
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.ZK3.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK3.Campaign.Seeded.Online.Wire.TrialHash (aligned fields capKey complete signal sameCircle salts whenTree openSlot agreeTo enabledPast allReady found enabledAll alwaysOpen)
open V2.Coupling.NK.R3.Stop12
open V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.RealArithNK
open V2.NKWallet.Mask.AttemptedNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.MatchNK
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.RealCausalNK V2.NKWallet.Join.OnlineNK
open V2.NKWallet.Join.ReplayJoinNK V2.NKWallet.Join.ReplayDeepNK
open scoped Classical V2.Sound.Concrete

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local notation "node5" => V2.ZK5.Honest.Trial.Domain.node
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Exact `realArithNK` witness predicate (`normalNK tw ∧ arith = realArithNK e a tw actOf`). -/
def IsRealArithNK (e : Fin orderF ≃ F) (a : Online.Input) (tw : IOP.Witness M)
    (actOf : ActiveFnNK) (arith : Online.Arithmetic) : Prop :=
  normalNK tw ∧ arith = realArithNK e a tw actOf

attribute [local irreducible] V2.ZK5.Concrete.column V2.ZK3.Concrete.column
  blocksNK correctedNK V2.ZK5.Concrete.full V2.ZK3.Concrete.full
  V2.NKWallet.Mask.RealArithNK.freeMapNK displacementNK
  openingsNK messageNK realFixedNK realFamilyNK renderPaymentNK
  V2.ZK5.Honest.Trial.model check12NK check12NK3

private theorem rev5_eq_rev3 (k : ℕ) :
    ∀ u, V2.ZK5.Honest.Trial.Domain.rev k u = V2.ZK3.Honest.Trial.Domain.rev k u := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro u
    simp only [V2.ZK5.Honest.Trial.Domain.rev, V2.ZK3.Honest.Trial.Domain.rev, ih]

private theorem power5_eq_power3 (k : ℕ) :
    V2.ZK5.Honest.Trial.Domain.power k = V2.ZK3.Honest.Trial.Domain.power k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [V2.ZK5.Honest.Trial.Domain.power, V2.ZK3.Honest.Trial.Domain.power, ih]
    rfl

theorem pointsOf5_eq_pointsNK (e : Fin orderF ≃ F) (z : PoolNK) :
    V2.ZK5.Honest.Trial.pointsOf e node5 (V2.ZK5.Honest.Trial.remaining z) = pointsNK e z := by
  have hnode : node5 = V2.ZK3.Honest.Trial.Domain.node := by
    funext i
    unfold V2.ZK5.Honest.Trial.Domain.node V2.ZK3.Honest.Trial.Domain.node
      V2.ZK5.Honest.Trial.Domain.factored V2.ZK3.Honest.Trial.Domain.factored
    rw [rev5_eq_rev3, rev5_eq_rev3, power5_eq_power3, power5_eq_power3]
    rfl
  unfold pointsNK pts5of3 Wire.points V2.ZK5.Honest.Trial.pointsOf V2.ZK3.Honest.Trial.pointsOf
  rw [hnode]
  rfl

theorem neededNK_of_wonNK (e : Fin orderF ≃ F) (w : Coins) (l : Log) (i : Fin 8)
    (hl : live12 e w l i) (hv : verdict12 e l i = .inr (some (challenges (replies l i)))) (t : ℕ) :
    neededNK e w l i t := by
  obtain ⟨⟨hcirc,hscan,_,_⟩,_,_,_⟩ := (publishes12NK e node5 _ _).mp hv
  have hcirc' : circles e (challenges (replies l i)).1.1 ≠ none := by
    simpa [V2.ZK5.Honest.Trial.model, V2.ZK5.Concrete.attempt] using hcirc
  have hscan' : chooseSet (challenges (replies l i)).1.2 ≠ none := by
    simpa [V2.ZK5.Honest.Trial.model, V2.ZK5.Concrete.attempt] using hscan
  exact ⟨hl,fun j _ => found _ _ _ _ (allReady e (replies l i) hcirc' j),
    fun _ => hcirc',fun _ => hscan',fun _ => hv⟩

/-! ### Exact outcome equality between real masked `runPayment` and ideal `report8` -/

theorem priorRead_t1 (i : Fin 8) (k : Fin 245) (v : Vertex) (hk : k.val < 13) :
    time (readAt i k) < time (treeAt i 1 v) := by
  rw [readTime,Joint.treeTime]
  simp only [hk,if_true,show (1 : Fin 3) ≠ 0 by decide,if_false]
  change 1 * 4194303 + k.val + 12583154 * i.val <
    1 * 4194303 + 13 + (4194302 - v.val) + 12583154 * i.val
  have := v.isLt
  omega

theorem alignedWhenLive_nonDeepNK (e : Fin orderF ≃ F) (x : AllWords) (w : Coins) (l : Log)
    (law : nonDeepLabelsNK e w x l (8 * widthAttempt)) (i : Fin 8) (a : live12 e w l i) :
    aligned e (replies l i) (fun k => x (hashAt (i,k))) := by
  intro k lt g on
  refine law (readAt i k) (Online.order _).isLt ⟨?_,fun _ => on⟩ (readAt_not_deepLeafNK e x i k)
  exact ⟨a,g.1,g.2,fun z => False.elim (by change 221 ≤ k.val at z; omega),
    fun z => False.elim (by change 224 ≤ k.val at z; omega)⟩

theorem signal_verdict12_eq (e : Fin orderF ≃ F) (x : AllWords) (l : Log)
    (law : nonDeepLabelsNK e (coinsAt e x) x l (8 * widthAttempt)) :
    ∀ i : Fin 8,
      (live12 e (coinsAt e x) l i ↔ attemptLiveNK e x i) ∧
      (live12 e (coinsAt e x) l i →
        decidePoolNK e (challenges (replies l i)) = decidePoolNK e ((byQuery x).1 i).2.2) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hlive : live12 e (coinsAt e x) l i ↔ attemptLiveNK e x i := by
      unfold live12 attemptLiveNK
      constructor
      · rintro ⟨hok,hprev⟩
        refine ⟨hok,fun j hj => ?_⟩
        have hlj : live12 e (coinsAt e x) l j := ⟨(hprev j hj).1,fun k hk => hprev k (hk.trans hj)⟩
        have hsig := (ih j hj).2 hlj
        refine ⟨(hprev j hj).1,?_⟩
        have hleft : (decidePoolNK e (challenges (replies l j))).isLeft = (verdict12 e l j).isLeft := by
          unfold decidePoolNK verdict12 check12NK3; cases check12NK e node5 (challenges (replies l j)) <;> rfl
        have hleft2 : (decidePoolNK e ((byQuery x).1 j).2.2).isLeft =
            (check12NK e node5 ((byQuery x).1 j).2.2).isLeft := by
          unfold decidePoolNK check12NK3; cases check12NK e node5 ((byQuery x).1 j).2.2 <;> rfl
        rw [← hleft2,← hsig,hleft]
        exact (hprev j hj).2
      · rintro ⟨hok,hprev⟩
        refine ⟨hok,fun j hj => ?_⟩
        have haj : attemptLiveNK e x j := ⟨(hprev j hj).1,fun k hk => hprev k (hk.trans hj)⟩
        have hlj : live12 e (coinsAt e x) l j := (ih j hj).1.mpr haj
        have hsig := (ih j hj).2 hlj
        refine ⟨(hprev j hj).1,?_⟩
        have hleft : (decidePoolNK e (challenges (replies l j))).isLeft = (verdict12 e l j).isLeft := by
          unfold decidePoolNK verdict12 check12NK3; cases check12NK e node5 (challenges (replies l j)) <;> rfl
        have hleft2 : (decidePoolNK e ((byQuery x).1 j).2.2).isLeft =
            (check12NK e node5 ((byQuery x).1 j).2.2).isLeft := by
          unfold decidePoolNK check12NK3; cases check12NK e node5 ((byQuery x).1 j).2.2 <;> rfl
        rw [← hleft,hsig,hleft2]
        exact (hprev j hj).2
    refine ⟨hlive,fun hl => ?_⟩
    have hal := alignedWhenLive_nonDeepNK e x (coinsAt e x) l law i hl
    have hdec := stoppedDecisionNK e (replies l i) (fun k => x (hashAt (i,k))) hal
    have hch : challenges (fun k => x (hashAt (i,k))) = ((byQuery x).1 i).2.2 := rfl
    rw [hch] at hdec
    exact hdec

theorem check12NK_inr_some_eq (e : Fin orderF ≃ F) (z z' : Trial.Pool)
    (h : check12NK e node5 z = .inr (some z')) : z' = z :=
  ((publishes12NK e node5 z z').mp h).2.2.2.symm

theorem verdict12_some_iff (e : Fin orderF ≃ F) (x : AllWords) (l : Log)
    (law : nonDeepLabelsNK e (coinsAt e x) x l (8 * widthAttempt)) (i : Fin 8) :
    (live12 e (coinsAt e x) l i ∧ verdict12 e l i = .inr (some (challenges (replies l i)))) ↔
    wonAttemptNK e x i := by
  have hsv := signal_verdict12_eq e x l law i
  constructor
  · rintro ⟨hl,hv⟩
    refine ⟨hsv.1.mp hl,?_⟩
    have hsig := hsv.2 hl
    unfold decidePoolNK check12NK3 at hsig
    change check12NK e node5 (challenges (replies l i)) = _ at hv
    rw [hv] at hsig
    cases hc : check12NK e node5 ((byQuery x).1 i).2.2 with
    | inl r => rw [hc] at hsig; cases hsig
    | inr opt =>
      rw [hc] at hsig
      cases opt with
      | none => cases hsig
      | some z' =>
        have rflz := check12NK_inr_some_eq e _ _ hc
        subst rflz; rfl
  · rintro ⟨ha,hc⟩
    have hl := hsv.1.mpr ha
    refine ⟨hl,?_⟩
    have hsig := hsv.2 hl
    unfold decidePoolNK check12NK3 at hsig
    rw [hc] at hsig
    cases hv : check12NK e node5 (challenges (replies l i)) with
    | inl r => rw [hv] at hsig; cases hsig
    | inr opt =>
      rw [hv] at hsig
      cases opt with
      | none => cases hsig
      | some z' =>
        have rflz := check12NK_inr_some_eq e _ _ hv
        subst rflz; exact hv

theorem verdict12_none_iff (e : Fin orderF ≃ F) (x : AllWords) (l : Log)
    (law : nonDeepLabelsNK e (coinsAt e x) x l (8 * widthAttempt)) (i : Fin 8) :
    (live12 e (coinsAt e x) l i ∧ verdict12 e l i = .inr none) ↔
    (attemptLiveNK e x i ∧ check12NK e node5 ((byQuery x).1 i).2.2 = .inr none) := by
  have hsv := signal_verdict12_eq e x l law i
  constructor
  · rintro ⟨hl,hv⟩
    refine ⟨hsv.1.mp hl,?_⟩
    have hsig := hsv.2 hl
    unfold decidePoolNK check12NK3 at hsig
    change check12NK e node5 (challenges (replies l i)) = _ at hv
    rw [hv] at hsig
    cases hc : check12NK e node5 ((byQuery x).1 i).2.2 with
    | inl r => rw [hc] at hsig; cases hsig
    | inr opt =>
      rw [hc] at hsig
      cases opt with
      | none => rfl
      | some z' => cases hsig
  · rintro ⟨ha,hc⟩
    have hl := hsv.1.mpr ha
    refine ⟨hl,?_⟩
    have hsig := hsv.2 hl
    unfold decidePoolNK check12NK3 at hsig
    rw [hc] at hsig
    cases hv : check12NK e node5 (challenges (replies l i)) with
    | inl r => rw [hv] at hsig; cases hsig
    | inr opt =>
      rw [hv] at hsig
      cases opt with
      | none => exact hv
      | some z' => cases hsig

theorem disclose_not_deepLeafNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8)
    (hwon : wonAttemptNK e x i) (q : Sound.Sample)
    (hq : chooseSet ((byQuery x).1 i).2.2.1.2 = some q) (j : Event)
    (hd : disclose i q j) : ¬ isDeepLeafNK e x j := by
  rintro ⟨i',t,u,rfl,hnf⟩
  have h1 : i' = i := hd.1
  subst i'
  obtain ⟨l,hl,hloc⟩ := disclose_leaf_eq i q t u hd
  exact hnf ⟨hwon,q,hq,l,hl,by rw [hloc]⟩

theorem disclose_parent_children_not_deepNK (e : Fin orderF ≃ F) (x : AllWords) (i : Fin 8)
    (hwon : wonAttemptNK e x i) (q : Sound.Sample)
    (hq : chooseSet ((byQuery x).1 i).2.2.1.2 = some q) (t : Fin 3) (qp : Parent)
    (hd : disclose i q (.inl ((i,t),vertex (.inr qp)))) :
    ¬ isDeepLeafNK e x (treeAt i t (Forest.left qp)) ∧
    ¬ isDeepLeafNK e x (treeAt i t (Forest.right qp)) := by
  suffices hL : ¬ isDeepLeafNK e x (treeAt i t (Forest.left qp)) by
    exact ⟨hL,fun hR => hL ((left_right_deep_iff_NK e x i t qp).mpr hR)⟩
  rintro ⟨i',t',uL,heq,hnf⟩
  have h1 := Sum.inl.inj heq
  rcases Prod.mk.inj (Prod.mk.inj h1).1 with ⟨rfl,rfl⟩
  have hLv : (Forest.left qp).val = (vertex (.inl uL)).val := congrArg Fin.val (Prod.mk.inj h1).2
  rw [vertex_inl_val] at hLv
  simp only [Forest.left] at hLv
  obtain ⟨_,l,hl,d,heq'⟩ := hd
  have hqv : (vertex (.inr qp)).val = qp.val := rfl
  rw [hqv] at heq'
  have hloc : location t l < N := by
    unfold location
    split_ifs
    · exact l.1.isLt.trans (by decide : N / 4 < N)
    · exact (Exchange.line l).isLt
  have hqp_lt : qp.val < N - 1 := qp.isLt
  have hqp_ge : N / 2 - 1 ≤ qp.val := by unfold N at *; omega
  have hd1 : d.val = 1 := by
    by_cases hd0 : d.val = 0
    · rw [hd0,pow_zero,Nat.div_one] at heq'; omega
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
  rw [hd1,pow_one] at heq'
  have hdiv : location t l / 2 = uL.val / 2 := by unfold N at *; omega
  exact hnf ⟨hwon,q,hq,l,hl,hdiv⟩

/-! #### Characterizing `observe8` / `report8` by attempt outcome -/

/-- Recursive characterization of `observe8` on a suffix of length `m` starting at index `8 - m`. -/
theorem observe8NK_cases (e : Fin orderF ≃ F) (a : Online.Input) (D : Geometry M F G)
    (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D)) (actOf : ActiveFnNK)
    (x : AllWords) :
    ∀ (m : ℕ) (hm : m ≤ 8) (rs : List Reason) (hrs : rs.length = 8 - m)
      (hprev : ∀ j : Fin 8, j.val < 8 - m →
        (coinsAt e x).ok j = true ∧ (check12NK e node5 ((byQuery x).1 j).2.2).isLeft = true),
    let b := (byQuery x).1
    let u := (byQuery x).2
    let t : Fin m → Observer.Sample := fun k => b ⟨8 - m + k.val,by omega⟩
    let res := observe8NK e a.statement D (realFamilyNK e a D actOf u) vt
      (renderPaymentNK e a u) Online.failed (fun _ => .failedSeed) m t rs
    (∀ i : Fin 8, 8 - m ≤ i.val → wonAttemptNK e x i →
      let z := (b i).2.2
      let p := pointsNK e z
      let d := (b i).2.1
      let raw := replies (nodes (tape u z)) i
      let act := actOf (X d) (copyCh e raw)
      let fix := realFixedNK e vt.1 (X d) raw act
      let uc := correctedNK p (takeNK (Ydraw e d))
      let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p vt.1
      let y1 := openingsNK p uc + displacementNK p fix.batch fix.active
      let y2 := messageNK p a.statement fix (Honest.value e 21 z.2) uc
      ∃ rs' : List Reason, rs'.length = i.val ∧
        res = renderPaymentNK e a u rs' z bObs (y1,y2)) ∧
    ((∃ i : Fin 8, 8 - m ≤ i.val ∧ attemptLiveNK e x i ∧
        check12NK e node5 (b i).2.2 = .inr none) → res = .failedScan) ∧
    ((∀ i : Fin 8, 8 - m ≤ i.val →
        (coinsAt e x).ok i = true ∧ (check12NK e node5 (b i).2.2).isLeft = true) →
      res = .exhausted) ∧
    ((¬ ∃ i : Fin 8, 8 - m ≤ i.val ∧ wonAttemptNK e x i) →
     (¬ ∃ i : Fin 8, 8 - m ≤ i.val ∧ attemptLiveNK e x i ∧
        check12NK e node5 (b i).2.2 = .inr none) →
     (¬ ∀ i : Fin 8, (coinsAt e x).ok i = true) → res = .failedSeed) := by
  intro m
  induction m with
  | zero =>
    intro _ rs _ hprev
    refine ⟨?_,?_,?_,?_⟩
    · intro i hi; omega
    · rintro ⟨i,hi,_⟩; omega
    · intro _; rfl
    · intro _ _ hnok
      exact False.elim (hnok fun i => (hprev i i.isLt).1)
  | succ m ih =>
    intro hm rs hrs hprev
    let idx : Fin 8 := ⟨8 - (m + 1),by omega⟩
    have hidx_val : idx.val = 8 - (m + 1) := rfl
    have hidx_eq : Fin.ofNat 8 rs.length = idx := Fin.ext (by rw [hrs,hidx_val]; exact Nat.mod_eq_of_lt (by omega))
    have h0 : (⟨8 - (m + 1) + (0 : Fin (m + 1)).val,by omega⟩ : Fin 8) = idx :=
      Fin.ext (by simp [idx])
    have htail : Fin.tail (fun k : Fin (m + 1) => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) =
        (fun k : Fin m => (byQuery x).1 ⟨8 - m + k.val,by omega⟩) := by
      funext k; apply congrArg (byQuery x).1; apply Fin.ext; simp only [Fin.val_succ]; omega
    by_cases hok : (coinsAt e x).ok idx = true
    · obtain ⟨h1,h2,h3,hus⟩ := (supply_ok_iff e (byQuery x).1 idx).mp hok
      obtain ⟨hx0,hx1,hy⟩ := (usable_iff_readVec e ((byQuery x).1 idx).2.1).mp hus
      cases hchk : check12NK e node5 ((byQuery x).1 idx).2.2 with
      | inl r =>
        have hchk3 : check12NK3 e node5 ((byQuery x).1 idx).2.2 = .inl (reason3of5 r) := by
          unfold check12NK3; rw [hchk]
        have hstep :
            observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x).2) vt
              (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed) (m + 1)
              (fun k => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) rs =
            observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x).2) vt
              (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed) m
              (fun k => (byQuery x).1 ⟨8 - m + k.val,by omega⟩) (rs ++ [reason3of5 r]) := by
          rw [observe8NK]
          simp only [h0,if_neg h1,if_neg h2,if_neg h3,
            Observer.readVec,dif_pos hx0,dif_pos hx1,dif_pos hy,hchk3,htail]
        have hprev' : ∀ j : Fin 8, j.val < 8 - m →
            (coinsAt e x).ok j = true ∧ (check12NK e node5 ((byQuery x).1 j).2.2).isLeft = true := by
          intro j hj
          by_cases heq : j = idx
          · subst j; exact ⟨hok,by rw [hchk]; rfl⟩
          · exact hprev j (by have : j.val ≠ idx.val := fun h => heq (Fin.ext h); omega)
        have hih := ih (by omega) (rs ++ [reason3of5 r]) (by simp [hrs]; omega) hprev'
        dsimp only at hih ⊢
        rw [hstep]
        refine ⟨?_,?_,?_,?_⟩
        · intro i hi hwon
          have hne : i ≠ idx := by rintro rfl; have := hwon.2; rw [hchk] at this; cases this
          exact hih.1 i (by have : i.val ≠ idx.val := fun h => hne (Fin.ext h); omega) hwon
        · rintro ⟨i,hi,hal,hnone⟩
          have hne : i ≠ idx := by rintro rfl; rw [hchk] at hnone; cases hnone
          exact hih.2.1 ⟨i,by have : i.val ≠ idx.val := fun h => hne (Fin.ext h); omega,hal,hnone⟩
        · intro hall
          exact hih.2.2.1 (fun i hi => hall i (by omega))
        · intro hnw hns hnok
          apply hih.2.2.2
          · rintro ⟨i,hi,hw⟩; exact hnw ⟨i,by omega,hw⟩
          · rintro ⟨i,hi,ha,hn⟩; exact hns ⟨i,by omega,ha,hn⟩
          · exact hnok
      | inr opt =>
        cases opt with
        | none =>
          have hchk3 : check12NK3 e node5 ((byQuery x).1 idx).2.2 = .inr none := by
            unfold check12NK3; rw [hchk]
          have hstep :
              observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x).2) vt
                (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed) (m + 1)
                (fun k => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) rs = .failedScan := by
            rw [observe8NK]
            simp only [h0,if_neg h1,if_neg h2,if_neg h3,
              Observer.readVec,dif_pos hx0,dif_pos hx1,dif_pos hy,hchk3,Online.failed,if_true]
          dsimp only
          rw [hstep]
          refine ⟨?_,?_,?_,?_⟩
          · intro i hi hwon
            by_cases heq : i = idx
            · subst i; have := hwon.2; rw [hchk] at this; cases this
            · have hlt : idx < i := by
                change idx.val < i.val
                have : i.val ≠ idx.val := fun h => heq (Fin.ext h); omega
              have := (hwon.1.2 idx hlt).2
              rw [hchk] at this; cases this
          · intro _; rfl
          · intro hall
            have := (hall idx (by omega)).2
            rw [hchk] at this; cases this
          · intro _ hns _
            exact False.elim (hns ⟨idx,by omega,⟨hok,fun j hj => hprev j hj⟩,hchk⟩)
        | some z =>
          have hz_eq : z = ((byQuery x).1 idx).2.2 := check12NK_inr_some_eq e _ _ hchk
          subst z
          have hX : hx1.choose = X ((byQuery x).1 idx).2.1 := readVec_eq_X _ hx1
          have hY : hy.choose = Ydraw e ((byQuery x).1 idx).2.1 := readVec_eq_Ydraw e _ hy
          have hem := emit_realFamilyNK_eq e a D vt actOf (byQuery x).2 idx ((byQuery x).1 idx).2.2
            (X ((byQuery x).1 idx).2.1) (Ydraw e ((byQuery x).1 idx).2.1)
          have hchk3 : check12NK3 e node5 ((byQuery x).1 idx).2.2 = .inr (some ((byQuery x).1 idx).2.2) := by
            unfold check12NK3; rw [hchk]
          have hstep :
              observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x).2) vt
                (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed) (m + 1)
                (fun k => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) rs =
              let z := ((byQuery x).1 idx).2.2
              let p := pointsNK e z
              let d := ((byQuery x).1 idx).2.1
              let raw := replies (nodes (tape (byQuery x).2 z)) idx
              let act := actOf (X d) (copyCh e raw)
              let fix := realFixedNK e vt.1 (X d) raw act
              let uc := correctedNK p (takeNK (Ydraw e d))
              let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p vt.1
              let y1 := openingsNK p uc + displacementNK p fix.batch fix.active
              let y2 := messageNK p a.statement fix (Honest.value e 21 z.2) uc
              renderPaymentNK e a (byQuery x).2 rs z bObs (y1,y2) := by
            rw [observe8NK]
            simp only [h0,if_neg h1,if_neg h2,if_neg h3,
              Observer.readVec,dif_pos hx0,dif_pos hx1,dif_pos hy,hchk3,hidx_eq]
            rw [hX,hY]
            dsimp only at hem ⊢
            rw [hem.1, hem.2, pointsOf5_eq_pointsNK]
            rfl
          dsimp only
          rw [hstep]
          refine ⟨?_,?_,?_,?_⟩
          · intro i hi hwon
            have heq : i = idx := by
              by_contra hne
              have hlt : idx < i := by
                change idx.val < i.val
                have : i.val ≠ idx.val := fun h => hne (Fin.ext h); omega
              have := (hwon.1.2 idx hlt).2
              rw [hchk] at this; cases this
            subst i
            exact ⟨rs,hrs,rfl⟩
          · rintro ⟨i,hi,hal,hnone⟩
            by_cases heq : i = idx
            · subst i; rw [hchk] at hnone; cases hnone
            · have hlt : idx < i := by
                change idx.val < i.val
                have : i.val ≠ idx.val := fun h => heq (Fin.ext h); omega
              have := (hal.2 idx hlt).2
              rw [hchk] at this; cases this
          · intro hall
            have := (hall idx (by omega)).2
            rw [hchk] at this; cases this
          · intro hnw _ _
            exact False.elim (hnw ⟨idx,by omega,⟨⟨hok,fun j hj => hprev j hj⟩,hchk⟩⟩)
    · -- Seed gate fails at `idx`
      have hfail : observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x).2) vt
          (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed) (m + 1)
          (fun k => (byQuery x).1 ⟨8 - (m + 1) + k.val,by omega⟩) rs = .failedSeed := by
        rw [observe8NK]
        simp only [h0]
        have hnot : ¬(((byQuery x).1 idx).1 1 ≠ 0 ∧ ((byQuery x).1 idx).1 2 ≠ 0 ∧
            ((byQuery x).1 idx).1 3 ≠ 0 ∧ usable e ((byQuery x).1 idx).2.1) :=
          fun h => hok ((supply_ok_iff e (byQuery x).1 idx).mpr h)
        by_cases h1 : ((byQuery x).1 idx).1 1 = 0
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : ((byQuery x).1 idx).1 2 = 0
          · rw [if_pos h2]
          · rw [if_neg h2]
            by_cases h3 : ((byQuery x).1 idx).1 3 = 0
            · rw [if_pos h3]
            · rw [if_neg h3]
              have hnu : ¬ usable e ((byQuery x).1 idx).2.1 := fun hu => hnot ⟨h1,h2,h3,hu⟩
              rw [usable_iff_readVec] at hnu
              simp only [Observer.readVec]
              by_cases hx0 : ∃ y : V M 21345, List.ofFn (PrivateDraws.baseWord ∘ (Forest.tapes ((byQuery x).1 idx).2.1).1) = List.ofFn (some ∘ y)
              · rw [dif_pos hx0]
                by_cases hx1 : ∃ y : V M 8246, List.ofFn (PrivateDraws.baseWord ∘ (Forest.tapes ((byQuery x).1 idx).2.1).2.1) = List.ofFn (some ∘ y)
                · rw [dif_pos hx1]
                  have hny : ¬ ∃ y : V F 3072, List.ofFn (PrivateDraws.pairRead e ∘ (Forest.tapes ((byQuery x).1 idx).2.1).2.2) = List.ofFn (some ∘ y) :=
                    fun hy => hnu ⟨hx0,hx1,hy⟩
                  rw [dif_neg hny]
                · rw [dif_neg hx1]
              · rw [dif_neg hx0]
      dsimp only
      rw [hfail]
      refine ⟨?_,?_,?_,?_⟩
      · intro i hi hwon
        by_cases heq : i = idx
        · subst i; exact False.elim (hok hwon.1.1)
        · have hlt : idx < i := by
            change idx.val < i.val
            have : i.val ≠ idx.val := fun h => heq (Fin.ext h); omega
          exact False.elim (hok (hwon.1.2 idx hlt).1)
      · rintro ⟨i,hi,hal,_⟩
        by_cases heq : i = idx
        · subst i; exact False.elim (hok hal.1)
        · have hlt : idx < i := by
            change idx.val < i.val
            have : i.val ≠ idx.val := fun h => heq (Fin.ext h); omega
          exact False.elim (hok (hal.2 idx hlt).1)
      · intro hall
        exact False.elim (hok (hall idx (by omega)).1)
      · intro _ _ _; rfl

theorem realArithNK_folded_causal_open (e : Fin orderF ≃ F) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK) (d : Observer.Expansion) {r₁ r₂ : Prefix}
    (hlow : agreeTo r₁ r₂ 13)
    (hhi : ∀ k : Fin 245, 134 ≤ k.val → k.val < 200 → r₁ k = r₂ k) :
    (realArithNK e a t actOf).folded d r₁ = (realArithNK e a t actOf).folded d r₂ := by
  have hcopy : copyCh e r₁ = copyCh e r₂ := copyCh_eq e hlow
  have hmix : mixers e r₁ = mixers e r₂ := mixers_eq e (fun k h1 h2 => hhi k h1 (by omega))
  have hg : (points e (challenges r₁)).g = (points e (challenges r₂)).g :=
    points_g_eq e (fun k h1 h2 => hhi k (by omega) (by omega))
  have halpha : (points e (challenges r₁)).alpha = (points e (challenges r₂)).alpha :=
    points_alpha_eq e (hhi ⟨197,by decide⟩ (by decide) (by decide))
      (hhi ⟨198,by decide⟩ (by decide) (by decide))
  funext c k
  simp only [realArithNK,hcopy,hmix]
  apply congrArg (limb c.val)
  unfold reduced batchRest
  rw [halpha,hg]

/-! #### Modular disclosed-event agreement lemmas for the winning attempt -/

theorem pre_neededNK (e : Fin orderF ≃ F) (x : AllWords) (l : Log) (i : Fin 8)
    (hi_spec : live12 e (coinsAt e x) l i ∧ verdict12 e l i = .inr (some (challenges (replies l i))))
    (ev : Event) (t : ℕ)
    (hk : ∀ k : Fin 245, k.val < t → time (readAt i k) < time ev)
    (hi' : ∀ j < i, ∀ k : Fin 245, time (readAt j k) < time ev) :
    neededNK e (coinsAt e x) (fun j' => if time j' < time ev then l j' else none) i t := by
  let lpre : Log := fun j' => if time j' < time ev then l j' else none
  have hpre_ans : ∀ j', time j' < time ev → answer lpre j' = answer l j' := by
    intro j' hlt; unfold answer; simp only [lpre,if_pos hlt]
  have hneed := neededNK_of_wonNK e (coinsAt e x) l i hi_spec.1 hi_spec.2
  have hagr : agreeTo (replies lpre i) (replies l i) t :=
    fun k hkt => hpre_ans (readAt i k) (hk k hkt)
  have hprev_l : live12 e (coinsAt e x) lpre i := by
    refine ⟨hi_spec.1.1,fun j hj => ?_⟩
    have hrepj : replies lpre j = replies l j :=
      funext fun k => hpre_ans (readAt j k) (hi' j hj k)
    rw [verdict12,hrepj]
    exact hi_spec.1.2 j hj
  have hready := enabledPast e (replies lpre i) (replies l i) t t le_rfl hagr
    ⟨(hneed t).2.1,(hneed t).2.2.1⟩
  refine ⟨hprev_l,hready.1,hready.2,?_,?_⟩
  · intro h221
    rw [challengePast (replies lpre i) (replies l i) (fun k hk' => hagr k (hk'.trans_le h221))]
    exact (hneed t).2.2.2.1 h221
  · intro h224
    rw [verdict12,challengePast (replies lpre i) (replies l i) (fun k hk' => hagr k (by omega))]
    exact (hneed t).2.2.2.2 h224

theorem disclosed_leaf_eqNK (e : Fin orderF ≃ F) (a : Online.Input) (tw : IOP.Witness M)
    (actOf : ActiveFnNK) (arith : Online.Arithmetic)
    (hreal : IsRealArithNK e a tw actOf arith)
    (x : AllWords) (l : Log) (i : Fin 8) (q : Sound.Sample)
    (t : Fin 3) (ul : Leaf)
    (hdisc : disclose i q (.inl ((i,t),vertex (.inl ul))))
    (hcirc_l : circles e (challenges (replies l i)).1.1 ≠ none)
    (hq_z : chooseSet ((byQuery x).1 i).2.2.1.2 = some q)
    (hal : aligned e (replies l i) (replies (nodes (tape (byQuery x).2 ((byQuery x).1 i).2.2)) i)) :
    let u := (byQuery x).2
    let z := ((byQuery x).1 i).2.2
    let d := ((byQuery x).1 i).2.1
    let p := pointsNK e z
    let raw := replies (nodes (tape u z)) i
    let act := actOf (X d) (copyCh e raw)
    let fix := realFixedNK e tw (X d) raw act
    let uc := correctedNK p (takeNK (Ydraw e d))
    let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p tw
    let y1 := openingsNK p uc + displacementNK p fix.batch fix.active
    let y2 := messageNK p a.statement fix (Honest.value e 21 z.2) uc
    let lpre : Log := fun j' => if time j' < time (treeAt i t (vertex (.inl ul))) then l j' else none
    treeKey ⟨a.bytes,arith⟩ (coinsAt e x) lpre (i,t) (vertex (.inl ul)) =
      tree (tape u z) (decodeNK e raw a z bObs (y1,y2)) (i,t) (vertex (.inl ul)) := by
  intro u z d p raw act fix uc bObs y1 y2 lpre
  have hpre_ans : ∀ j', time j' < time (treeAt i t (vertex (.inl ul))) → answer lpre j' = answer l j' := by
    intro j' hlt; unfold answer; simp only [lpre,if_pos hlt]
  obtain ⟨ln,hln,hloc⟩ := disclose_leaf_eq i q t ul hdisc
  simp only [treeKey,tree,Equiv.symm_apply_apply]
  have hsalt : (coinsAt e x).salt (i,t) ul = tape u z (treeSlot ((i,t),.inl ul)) :=
    (tape_treeSlot x z (i,t) (.inl ul)).symm
  have hexp : (coinsAt e x).expansion i = d := rfl
  rw [hsalt,hexp,hreal.2]
  congr 2
  apply congrArg List.ofFn
  funext k
  have hdiv1 : k.val / 128 = k.val / 4 / 32 := by omega
  have hdiv2 : k.val / 40 = k.val / 4 / 10 := by omega
  have hch_z : challenges raw = z := challenged u z i
  rcases t with ⟨_ | _ | _ | t', ht'⟩
  · have ht0 : (⟨0,ht'⟩ : Fin 3) = 0 := rfl
    have hul : ul = Exchange.line ln := Fin.ext hloc.symm
    subst ul
    simp only [leafBytes,ht0,if_true,hdiv1]
    exact congrArg (fun w => octet w k.val)
      (realArithNK_firstLeaf e a tw actOf d raw z q hq_z ln hln (k.val / 4))
  · have ht1 : (⟨1,ht'⟩ : Fin 3) = 1 := rfl
    have hul : ul = Exchange.line ln := Fin.ext hloc.symm
    subst ul
    simp only [leafBytes,ht1,show (1 : Fin 3) ≠ 0 by decide,if_false,if_true,hdiv2]
    have hagr13 : agreeTo (replies lpre i) raw 13 := by
      intro k' hk'
      change answer lpre (readAt i k') = raw k'
      rw [hpre_ans (readAt i k') (priorRead_t1 i k' (vertex (.inl (Exchange.line ln))) hk')]
      exact hal k' (by omega) (enabledAll e (replies l i) hcirc_l _)
        (alwaysOpen _ _ (by omega) (by omega))
    rw [realArithNK_second_causal e a tw actOf d hagr13]
    exact congrArg (fun w => octet w k.val)
      (realArithNK_secondLeaf e a tw actOf d raw z q hq_z ln hln (k.val / 4))
  · have ht2 : (⟨2,ht'⟩ : Fin 3) = 2 := rfl
    have hul : ul = asLeaf ln := Fin.ext hloc.symm
    subst ul
    simp only [leafBytes,ht2,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
      if_false,hdiv2]
    have hlow13 : agreeTo (replies lpre i) raw 13 := by
      intro k' hk'
      change answer lpre (readAt i k') = raw k'
      rw [hpre_ans (readAt i k') (priorRead i k' (treeAt i 2 (vertex (.inl (asLeaf ln))))
        (Or.inr ⟨rfl,by change k'.val < 200; omega⟩))]
      exact hal k' (by omega) (enabledAll e (replies l i) hcirc_l _)
        (alwaysOpen _ _ (by omega) (by omega))
    have hhi200 : ∀ k' : Fin 245, 134 ≤ k'.val → k'.val < 200 → replies lpre i k' = raw k' := by
      intro k' h1 h2
      change answer lpre (readAt i k') = raw k'
      rw [hpre_ans (readAt i k') (priorRead i k' (treeAt i 2 (vertex (.inl (asLeaf ln))))
        (Or.inr ⟨rfl,by change k'.val < 200; exact h2⟩))]
      exact hal k' (by omega) (enabledAll e (replies l i) hcirc_l _)
        (alwaysOpen _ _ (by omega) (by omega))
    have hk40 : k.val / 4 < 40 := by
      have hk160 : k.val < 160 := k.isLt
      omega
    rw [realArithNK_folded_causal_open e a tw actOf d hlow13 hhi200]
    exact congrArg (fun w => octet w k.val)
      (realArithNK_foldedLeaf e a tw hreal.1 actOf d raw z hch_z q hq_z ln hln (k.val / 4) hk40)
  · omega

theorem disclosed_parent_eqNK (e : Fin orderF ≃ F) (c : Request)
    (x : AllWords) (l : Log) (i : Fin 8) (q : Sound.Sample)
    (t : Fin 3) (qp : Parent)
    (law : nonDeepLabelsNK e (coinsAt e x) x l (8 * widthAttempt))
    (hwon : wonAttemptNK e x i)
    (hneed : ∀ n, neededNK e (coinsAt e x) l i n)
    (hq_z : chooseSet ((byQuery x).1 i).2.2.1.2 = some q)
    (hdisc : disclose i q (.inl ((i,t),vertex (.inr qp))))
    (pubVal : Fields) :
    let u := (byQuery x).2
    let z := ((byQuery x).1 i).2.2
    let lpre : Log := fun j' => if time j' < time (treeAt i t (vertex (.inr qp))) then l j' else none
    treeKey c (coinsAt e x) lpre (i,t) (vertex (.inr qp)) =
      tree (tape u z) pubVal (i,t) (vertex (.inr qp)) := by
  intro u z lpre
  have hpre_ans : ∀ j', time j' < time (treeAt i t (vertex (.inr qp))) → answer lpre j' = answer l j' := by
    intro j' hlt; unfold answer; simp only [lpre,if_pos hlt]
  have hch := disclose_parent_children_not_deepNK e x i hwon q hq_z t qp hdisc
  have hv_eq : (vertex (.inr qp)).val = qp.val := rfl
  have hN : N = 2097152 := rfl
  have ltL : time (treeAt i t (Forest.left qp)) < time (treeAt i t (vertex (.inr qp))) := by
    rw [Joint.treeTime,Joint.treeTime,hv_eq]; have := qp.isLt; simp [Forest.left]; omega
  have ltR : time (treeAt i t (Forest.right qp)) < time (treeAt i t (vertex (.inr qp))) := by
    rw [Joint.treeTime,Joint.treeTime,hv_eq]; have := qp.isLt; simp [Forest.right]; omega
  have hL : answer lpre (treeAt i t (Forest.left qp)) = x (Online.slot (treeAt i t (Forest.left qp))) := by
    rw [hpre_ans _ ltL]
    exact law _ (Online.order _).isLt ⟨hneed (whenTree t),fun b => False.elim (Bool.false_ne_true b)⟩ hch.1
  have hR : answer lpre (treeAt i t (Forest.right qp)) = x (Online.slot (treeAt i t (Forest.right qp))) := by
    rw [hpre_ans _ ltR]
    exact law _ (Online.order _).isLt ⟨hneed (whenTree t),fun b => False.elim (Bool.false_ne_true b)⟩ hch.2
  simp only [treeKey,tree,Equiv.symm_apply_apply]
  change branch (answer lpre (treeAt i t (Forest.left qp))) (answer lpre (treeAt i t (Forest.right qp))) =
    branch (tape u z (treeSlot ((i,t),.inr (Forest.left qp)))) (tape u z (treeSlot ((i,t),.inr (Forest.right qp))))
  rw [hL,hR]
  exact congrArg₂ branch (tape_treeSlot x z (i,t) (.inr (Forest.left qp))).symm
    (tape_treeSlot x z (i,t) (.inr (Forest.right qp))).symm

theorem disclosed_transcript_eqNK (e : Fin orderF ≃ F) (a : Online.Input) (tw : IOP.Witness M)
    (actOf : ActiveFnNK) (arith : Online.Arithmetic)
    (hreal : IsRealArithNK e a tw actOf arith)
    (hv : ValidPaymentRowsNK a.statement tw actOf)
    (x : AllWords) (l : Log) (i : Fin 8) (m : Fin 245)
    (law : nonDeepLabelsNK e (coinsAt e x) x l (8 * widthAttempt))
    (hneed : ∀ n, neededNK e (coinsAt e x) l i n)
    (hcirc_l : circles e (challenges (replies l i)).1.1 ≠ none)
    (hscan_raw : chooseSet (challenges (replies (nodes (tape (byQuery x).2 ((byQuery x).1 i).2.2)) i)).1.2 ≠ none)
    (hal : aligned e (replies l i) (replies (nodes (tape (byQuery x).2 ((byQuery x).1 i).2.2)) i)) :
    let u := (byQuery x).2
    let z := ((byQuery x).1 i).2.2
    let d := ((byQuery x).1 i).2.1
    let p := pointsNK e z
    let raw := replies (nodes (tape u z)) i
    let act := actOf (X d) (copyCh e raw)
    let fix := realFixedNK e tw (X d) raw act
    let uc := correctedNK p (takeNK (Ydraw e d))
    let bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p tw
    let y1 := openingsNK p uc + displacementNK p fix.batch fix.active
    let y2 := messageNK p a.statement fix (Honest.value e 21 z.2) uc
    let lpre : Log := fun j' => if time j' < time (readAt i m) then l j' else none
    Online.transcript e ⟨a.bytes,arith⟩ (coinsAt e x) lpre i m =
      absorb (tape u z) (decodeNK e raw a z bObs (y1,y2)) e a i m := by
  intro u z d p raw act fix uc bObs y1 y2 lpre
  have hpre_ans : ∀ j', time j' < time (readAt i m) → answer lpre j' = answer l j' := by
    intro j' hlt; unfold answer; simp only [lpre,if_pos hlt]
  have hcirc_raw : circles e (challenges raw).1.1 ≠ none := by
    rw [← sameCircle e (replies l i) raw hal]; exact hcirc_l
  have hstops : stops e (replies l i) = stops e raw :=
    stops_eq_of_aligned e (replies l i) raw hal hcirc_l
  have hch_z : challenges raw = z := challenged u z i
  have hpre_m : agreeTo (replies lpre i) (replies l i) m.val :=
    fun k hkm => hpre_ans (readAt i k) (priorRead i k (readAt i m) (Or.inr ⟨rfl,hkm⟩))
  have hraw_open : ∀ k : Fin 245, k.val < m.val → openSlot e (replies lpre i) k.val →
      replies lpre i k = raw k := by
    intro k hkm hon
    rw [hpre_m k hkm]
    have hon_l : openSlot e (replies l i) k.val := by
      unfold openSlot at hon ⊢
      rwa [← operation_agreeTo e (replies lpre i) (replies l i) k.val (fun j hj => hpre_m j (hj.trans hkm))]
    by_cases hk220 : k.val ≤ 220
    · exact hal k hk220 (enabledAll e (replies l i) hcirc_l _) hon_l
    · exact (law (readAt i k) (Online.order _).isLt ⟨hneed k.val,fun _ => hon_l⟩
        (readAt_not_deepLeafNK e x i k)).trans (tape_hashAt_same x i k).symm
  have hop_eq : operation (stops e (replies lpre i)) m.val = operation (stops e raw) m.val :=
    (operation_agreeTo e (replies lpre i) (replies l i) m.val hpre_m).trans (by rw [hstops])
  have hpar_eq : parentAt (stops e (replies lpre i)) m.val = parentAt (stops e raw) m.val :=
    (parentAt_agreeTo e (replies lpre i) (replies l i) m.val hpre_m).trans (by rw [hstops])
  unfold Online.transcript Wire.absorb
  dsimp only
  have hd_eq : operation (stops e (replies lpre i)) m.val ≠ .skip →
      (if h : m.val = 0 then root lpre i 0 else
        replies lpre i ⟨parentAt (stops e (replies lpre i)) m.val,
          (backwards _ _ h).trans m.isLt⟩) =
      (if h : m.val = 0 then root (nodes (tape u z)) i 0 else
        replies (nodes (tape u z)) i ⟨parentAt (stops e (replies (nodes (tape u z)) i)) m.val,
          (backwards _ _ h).trans m.isLt⟩) := by
    intro hon
    by_cases hm0 : m.val = 0
    · rw [dif_pos hm0,dif_pos hm0]
      have hm_eq : m = 0 := Fin.ext hm0
      have lt0 : time (treeAt i 0 0) < time (readAt i m) := by
        rw [hm_eq,Joint.treeTime,readTime]; simp
      change answer lpre (treeAt i 0 0) = answer (nodes (tape u z)) (treeAt i 0 0)
      rw [hpre_ans _ lt0,
        law (treeAt i 0 0) (Online.order _).isLt
          ⟨hneed 0,fun b => False.elim (Bool.false_ne_true b)⟩ (root_not_deepLeafNK e x i 0)]
      exact (tape_treeSlot x z (i,0) (.inr 0)).symm
    · rw [dif_neg hm0,dif_neg hm0]
      have hbp : parentAt (stops e (replies lpre i)) m.val < m.val := backwards _ _ hm0
      have hon_p : openSlot e (replies lpre i) (parentAt (stops e (replies lpre i)) m.val) :=
        parentUsed (stops e (replies lpre i)) m.val hon
      have hreq := hraw_open ⟨parentAt (stops e (replies lpre i)) m.val,hbp.trans m.isLt⟩ hbp hon_p
      rw [hreq]
      exact congrArg raw (Fin.ext hpar_eq)
  have hloc_m := valid (stops e (replies lpre i)) m
  cases hop_val : operation (stops e (replies lpre i)) m.val with
  | skip =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .skip := hop_eq.symm.trans hop_val
    rw [hop2]
  | start =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .start := hop_eq.symm.trans hop_val
    rw [hop2,hd_eq (by rw [hop_val]; exact nofun)]
  | reseedAt =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .reseedAt := hop_eq.symm.trans hop_val
    rw [hop2,hd_eq (by rw [hop_val]; exact nofun)]
  | readAt tail =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .readAt tail := hop_eq.symm.trans hop_val
    rw [hop2,hd_eq (by rw [hop_val]; exact nofun)]
  | absorb r =>
    have hop2 : operation (stops e (replies (nodes (tape u z)) i)) m.val = .absorb r := hop_eq.symm.trans hop_val
    rw [hop2,hd_eq (by rw [hop_val]; exact nofun)]
    dsimp only
    rw [hop_val] at hloc_m
    cases hsh : Exchange.shape r with
    | none => simp only [Option.map_none]
    | some tn =>
      simp only [Option.map_some,Option.some.injEq]
      apply congrArg (fun rest =>
        octets (if h : m.val = 0 then root (nodes (tape u z)) i 0 else
          replies (nodes (tape u z)) i ⟨parentAt (stops e (replies (nodes (tape u z)) i)) m.val,
            (backwards _ _ h).trans m.isLt⟩) ++ [0,(160 + r).toUInt8] ++ tn.1 ++ le32 tn.2 ++ rest)
      unfold Online.body contents
      by_cases hr4 : r = 4
      · rw [if_pos hr4,if_pos hr4]
        have hm_4 : m.val = 13 := by rw [hloc_m.1,hr4]; decide
        have lt1 : time (treeAt i 1 0) < time (readAt i m) := by
          rw [Joint.treeTime,readTime,hm_4]
          simp only [show (1 : Fin 3) ≠ 0 by decide,if_false,if_true,
            show ¬(13 < 13) by decide,show (13 : ℕ) < 200 by decide]
          change 1 * 4194303 + 13 + (4194302 - 0) + 12583154 * i.val <
            2 * 4194303 + 13 + 12583154 * i.val
          omega
        apply congrArg octets
        change answer lpre (treeAt i 1 0) = answer (nodes (tape u z)) (treeAt i 1 0)
        rw [hpre_ans _ lt1,
          law (treeAt i 1 0) (Online.order _).isLt
            ⟨hneed 0,fun b => False.elim (Bool.false_ne_true b)⟩ (root_not_deepLeafNK e x i 1)]
        exact (tape_treeSlot x z (i,1) (.inr 0)).symm
      · rw [if_neg hr4,if_neg hr4]
        by_cases hr31 : r = 31
        · rw [if_pos hr31,if_pos hr31]
        · rw [if_neg hr31,if_neg hr31]
          have hword_eq : ∀ (len : ℕ), len ≤ (if r = 33 then 60 else tn.2 / 4) →
              Online.words ⟨a.bytes,arith⟩ (coinsAt e x) lpre i r len =
                rowWords (decodeNK e raw a z bObs (y1,y2)) r len := by
            intro len hlen
            unfold Online.words rowWords
            congr 1
            apply congrArg List.ofFn
            funext kw
            have hkw : kw.val < if r = 33 then 60 else tn.2 / 4 := lt_of_lt_of_le kw.isLt hlen
            have hc_eq : arith.body ((coinsAt e x).expansion i) (replies lpre i) r kw.val =
                (decodeNK e raw a z bObs (y1,y2)).row r kw.val := by
              have hexp : (coinsAt e x).expansion i = d := rfl
              rw [hexp,hreal.2]
              have hcausal := realArithNK_body_causal e a tw actOf hv d hsh hloc_m ⟨hr4,hr31⟩
                hraw_open (fun _ => hcirc_raw) (fun _ => hscan_raw)
                kw.val hkw
              rw [hcausal]
              have hbound : r ≤ 30 → r ≠ 16 → ¬r < 27 → (kw.val / 5) / 30 < 87 := by
                intro hr30 _ hr27
                have hr_ne33 : r ≠ 33 := by omega
                rw [if_neg hr_ne33] at hkw
                have h2730 : r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by omega
                rcases h2730 with rfl | rfl | rfl | rfl
                · have ht2 : tn.2 = 2400 := by
                    have h := hsh; unfold Exchange.shape at h; simp at h; rw [← h]
                  omega
                · unfold Exchange.shape at hsh; simp at hsh
                · unfold Exchange.shape at hsh; simp at hsh
                · have ht2 : tn.2 = 1800 := by
                    have h := hsh; unfold Exchange.shape at h; simp at h; rw [← h]
                  omega
              exact realArithNK_body e a tw hreal.1 actOf d raw z hch_z r kw.val hbound
            rw [hc_eq]
          by_cases hr33 : r = 33
          · rw [if_pos hr33,if_pos hr33,hword_eq 60 (by rw [if_pos hr33])]
            apply congrArg (fun d => octets d ++ rowWords (decodeNK e raw a z bObs (y1,y2)) r 60)
            have hm_33 : m.val = 200 := by rw [hloc_m.1,hr33]; decide
            have lt2 : time (treeAt i 2 0) < time (readAt i m) := by
              rw [Joint.treeTime,readTime,hm_33]
              simp only [show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
                if_false,show ¬(200 < 13) by decide,show ¬(200 < 200) by decide]
              change 2 * 4194303 + 200 + (4194302 - 0) + 12583154 * i.val <
                3 * 4194303 + 200 + 12583154 * i.val
              omega
            change answer lpre (treeAt i 2 0) = answer (nodes (tape u z)) (treeAt i 2 0)
            rw [hpre_ans _ lt2,
              law (treeAt i 2 0) (Online.order _).isLt
                ⟨hneed 200,fun b => False.elim (Bool.false_ne_true b)⟩ (root_not_deepLeafNK e x i 2)]
            exact (tape_treeSlot x z (i,2) (.inr 0)).symm
          · rw [if_neg hr33,if_neg hr33,hword_eq (tn.2 / 4) (by rw [if_neg hr33])]

/-- Exact outcome equality: under `IsRealMasked`, `ValidPayment`, `Function.Injective x`,
`complete R`, and `deepClearNK e x h0`, running `runPayment` yields the exact same
`Outcome` (all 65,372 bytes and every disclosed `(key, digest)` pair) as `report8`. -/
theorem realArithNK_matches_report8NK (R : Finset Bytes) (e : Fin orderF ≃ F)
    (a : Online.Input) (D : Geometry M F G) (vt : V2.ZK5.Honest.ValidTrace (coeffRelationNK a.statement D))
    (actOf : ActiveFnNK) (arith : Online.Arithmetic)
    (hreal : IsRealArithNK e a vt.1 actOf arith)
    (hv : ValidPaymentRowsNK a.statement vt.1 actOf)
    (h0 : Store) (x : AllWords)
    (inj : Function.Injective x) (all : complete R) (dc : deepClearNK e x h0) :
    (runPaymentNK R e ⟨a.bytes,arith⟩ h0 x).1 =
      report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x := by
  let c : Request := ⟨a.bytes,arith⟩
  have hrep := replayDeepNK R e c h0 x inj all dc
  have hobs := observe8NK_cases e a D vt actOf x 8 le_rfl [] rfl (fun j hj => by omega)
  have hfn : (byQuery x).1 = (fun k : Fin 8 => (byQuery x).1 ⟨8 - 8 + k.val,by omega⟩) := by
    funext k; exact congrArg (byQuery x).1 (Fin.ext (Nat.zero_add k.val).symm)
  have hrhs : report8NK e (renderPaymentNK e a) D vt (realFamilyNK e a D actOf) x =
      observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x).2) vt
        (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed) 8
        (fun k : Fin 8 => (byQuery x).1 ⟨8 - 8 + k.val,by omega⟩) [] :=
    congrArg (fun f => observe8NK e a.statement D (realFamilyNK e a D actOf (byQuery x).2) vt
      (renderPaymentNK e a (byQuery x).2) Online.failed (fun _ => .failedSeed) 8 f []) hfn
  rw [hrhs]
  change finish12 e (coinsAt e x) (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) Online.order.symm (fun _ => none) h0 (x ∘ Online.reserve)).1 = _
  dsimp only at hrep
  generalize (replaySlotsNK R e c (coinsAt e x) (8 * widthAttempt) Online.order.symm (fun _ => none) h0 (x ∘ Online.reserve)).1 = l at hrep ⊢
  have law : nonDeepLabelsNK e (coinsAt e x) x l (8 * widthAttempt) := hrep.1
  have hrec : replayRecordNK e c (coinsAt e x) x h0 l (8 * widthAttempt) := hrep.2.2.2.2
  unfold finish12
  by_cases hwin : ∃ i, live12 e (coinsAt e x) l i ∧ verdict12 e l i = .inr (some (challenges (replies l i)))
  · rw [dif_pos hwin]
    set i := hwin.choose
    have hi_spec : live12 e (coinsAt e x) l i ∧ verdict12 e l i = .inr (some (challenges (replies l i))) :=
      hwin.choose_spec
    have hwon : wonAttemptNK e x i := (verdict12_some_iff e x l law i).mp hi_spec
    obtain ⟨rs',hrs',hres⟩ := hobs.1 i (Nat.zero_le _) hwon
    rw [hres]
    set u := (byQuery x).2
    set z := ((byQuery x).1 i).2.2
    set raw_tape := replies (nodes (tape u z)) i
    set d := ((byQuery x).1 i).2.1
    set p := pointsNK e z
    set act := actOf (X d) (copyCh e raw_tape)
    set fix := realFixedNK e vt.1 (X d) raw_tape act
    set uc := correctedNK p (takeNK (Ydraw e d))
    set bObs := V2.ZK5.Concrete.full p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d)) + V2.ZK5.Concrete.full p vt.1
    set y1 := openingsNK p uc + displacementNK p fix.batch fix.active
    set y2 := messageNK p a.statement fix (Honest.value e 21 z.2) uc
    set l_pub := publicLog (tape u z) (decodeNK e raw_tape a z bObs (y1,y2)) e a
    have hi_rs : Fin.ofNat 8 rs'.length = i := Fin.ext (by rw [hrs']; exact Nat.mod_eq_of_lt i.isLt)
    have hrender : renderPaymentNK e a u rs' z bObs (y1,y2) = conclude l_pub i := by
      unfold renderPaymentNK Wire.assemble
      rw [hi_rs]
    rw [hrender]
    have hal : aligned e (replies l i) raw_tape := by
      have hraw_eq : raw_tape = fun k => x (hashAt (i,k)) := funext (tape_hashAt_same x i)
      rw [hraw_eq]
      exact alignedWhenLive_nonDeepNK e x (coinsAt e x) l law i hi_spec.1
    have hneed : ∀ n, neededNK e (coinsAt e x) l i n := neededNK_of_wonNK e (coinsAt e x) l i hi_spec.1 hi_spec.2
    have hcirc_l : circles e (challenges (replies l i)).1.1 ≠ none := (hneed 131).2.2.1 (by decide)
    have hscan_raw : chooseSet (challenges raw_tape).1.2 = chooseSet (challenges (replies l i)).1.2 :=
      (fields e (replies l i) raw_tape hal hcirc_l).2.symm
    have hscan_pub : chooseSet (challenges (replies l_pub i)).1.2 = chooseSet (challenges raw_tape).1.2 :=
      assembledScan e (tape u z) (decodeNK e raw_tape a z bObs (y1,y2)) a i
    have hch_z : challenges raw_tape = z := challenged u z i
    unfold conclude
    rw [hscan_pub,hscan_raw]
    cases hq : chooseSet (challenges (replies l i)).1.2 with
    | none => rfl
    | some q =>
      have hq_z : chooseSet z.1.2 = some q := by rw [← hch_z,hscan_raw,hq]
      apply congrArg (Outcome.published i q)
      funext ev
      unfold release
      by_cases hdisc : disclose i q ev
      · rw [if_pos hdisc,if_pos hdisc]
        have hnd_ev : ¬ isDeepLeafNK e x ev := disclose_not_deepLeafNK e x i hwon q hq_z ev hdisc
        have hrec_ev := hrec.2 ev (order ev).isLt
        simp only [if_neg hnd_ev] at hrec_ev
        rw [hrec_ev]
        rcases ev with ⟨⟨i',t⟩,v⟩ | ⟨i',m⟩
        · have hi' : i' = i := hdisc.1
          subst i'
          have hneed_pre := pre_neededNK e x l i hi_spec (treeAt i t v) (whenTree t)
            (fun k hkt => priorRead i k (treeAt i t v) (Or.inr ⟨rfl,hkt⟩))
            (fun j hj k => priorRead j k (treeAt i t v) (Or.inl hj))
          have hnext : nextNK e c (coinsAt e x) (fun j' => if time j' < time (treeAt i t v) then l j' else none) (treeAt i t v) =
              some (treeKey c (coinsAt e x) (fun j' => if time j' < time (treeAt i t v) then l j' else none) (i,t) v) :=
            if_pos hneed_pre
          change (nextNK e c (coinsAt e x) (fun j' => if time j' < time (treeAt i t v) then l j' else none) (treeAt i t v)).map
              (fun k => (k,x (Online.slot (treeAt i t v)))) =
            some (tree (tape u z) (decodeNK e raw_tape a z bObs (y1,y2)) (i,t) v,tape u z (Online.slot (.inl ((i,t),v))))
          rw [hnext,Option.map_some,Option.some.injEq,Prod.mk.injEq]
          refine ⟨?_,(tape_treeSlot x z (i,t) (.inr v)).symm⟩
          obtain ⟨a_v,rfl⟩ := vertex.surjective v
          rcases a_v with ul | qp
          · exact disclosed_leaf_eqNK e a vt.1 actOf arith hreal x l i q t ul hdisc hcirc_l hq_z hal
          · exact disclosed_parent_eqNK e c x l i q t qp law hwon hneed hq_z hdisc _
        · have hi' : i' = i := hdisc
          subst i'
          have hneed_pre := pre_neededNK e x l i hi_spec (readAt i m) m.val
            (fun k hkm => priorRead i k (readAt i m) (Or.inr ⟨rfl,hkm⟩))
            (fun j hj k => priorRead j k (readAt i m) (Or.inl hj))
          have hnext : nextNK e c (coinsAt e x) (fun j' => if time j' < time (readAt i m) then l j' else none) (readAt i m) =
              Online.transcript e c (coinsAt e x) (fun j' => if time j' < time (readAt i m) then l j' else none) i m :=
            if_pos hneed_pre
          change (nextNK e c (coinsAt e x) (fun j' => if time j' < time (readAt i m) then l j' else none) (readAt i m)).map
              (fun k => (k,x (hashAt (i,m)))) =
            (absorb (tape u z) (decodeNK e raw_tape a z bObs (y1,y2)) e a i m).map
              (fun k => (k,tape u z (hashAt (i,m))))
          rw [hnext,tape_hashAt_same x i m]
          exact congrArg (Option.map (fun k => (k,x (hashAt (i,m)))))
            (disclosed_transcript_eqNK e a vt.1 actOf arith hreal hv x l i m law hneed hcirc_l
              (by rw [hscan_raw,hq]; exact nofun) hal)
      · rw [if_neg hdisc,if_neg hdisc]
  · rw [dif_neg hwin]
    have hnw : ¬ ∃ i : Fin 8, 8 - 8 ≤ i.val ∧ wonAttemptNK e x i := by
      rintro ⟨i,_,hw⟩
      exact hwin ⟨i,(verdict12_some_iff e x l law i).mpr hw⟩
    by_cases hscan : ∃ i, live12 e (coinsAt e x) l i ∧ verdict12 e l i = .inr none
    · rw [if_pos hscan]
      obtain ⟨i,hl,hn⟩ := hscan
      exact (hobs.2.1 ⟨i,Nat.zero_le _,(verdict12_none_iff e x l law i).mp ⟨hl,hn⟩⟩).symm
    · rw [if_neg hscan]
      have hns : ¬ ∃ i : Fin 8, 8 - 8 ≤ i.val ∧ attemptLiveNK e x i ∧
          check12NK e node5 ((byQuery x).1 i).2.2 = .inr none := by
        rintro ⟨i,_,ha,hn⟩
        exact hscan ⟨i,(verdict12_none_iff e x l law i).mpr ⟨ha,hn⟩⟩
      by_cases hall_ok : ∀ i, (coinsAt e x).ok i = true
      · rw [if_pos hall_ok]
        have hall_left : ∀ i : Fin 8, 8 - 8 ≤ i.val →
            (coinsAt e x).ok i = true ∧ (check12NK e node5 ((byQuery x).1 i).2.2).isLeft = true := by
          intro i _
          induction i using WellFoundedLT.induction with
          | ind i ih =>
            refine ⟨hall_ok i,?_⟩
            have hal_i : attemptLiveNK e x i := ⟨hall_ok i,fun j hj => ih j hj (Nat.zero_le _)⟩
            cases hc : check12NK e node5 ((byQuery x).1 i).2.2 with
            | inl _ => rfl
            | inr opt =>
              cases opt with
              | none => exact False.elim (hns ⟨i,Nat.zero_le _,hal_i,hc⟩)
              | some z =>
                have rflz := check12NK_inr_some_eq e _ _ hc
                subst rflz
                exact False.elim (hnw ⟨i,Nat.zero_le _,⟨hal_i,hc⟩⟩)
        exact (hobs.2.2.1 hall_left).symm
      · rw [if_neg hall_ok]
        exact (hobs.2.2.2 hnw hns hall_ok).symm


#print axioms realArithNK_folded_causal_open
#print axioms disclosed_leaf_eqNK
#print axioms disclosed_transcript_eqNK
#print axioms realArithNK_matches_report8NK
end V2.NKWallet.Join.MatchRealNK
