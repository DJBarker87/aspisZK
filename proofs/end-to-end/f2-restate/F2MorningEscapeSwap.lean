import F2MorningPublicOutsideEvent
import AspisRRFixCSwap

/-! Hybrid swap bound for the full-campaign raw-SHA escape event under
`SimSwapCloseBelowRP`, `ProviderPatchCapBelow`, and `SwapResampleBelow`. -/

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning.Probe

open Classical HonestCall HonestCall.Rev2
open AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealSimSplit
open AspisRR.RealCoupling AspisRR.RealAssemble AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.BlitzGlue AspisRR.FixB.Swap AspisRR.FixC.Swap
open AspisRR.Seam3.Generic

section RawReadOps
variable {Public Req Pub Q A Ctx : Type} [DecidableEq Q]

private theorem install_reads (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    (install owner p s).1.reads = s.reads := by
  induction p generalizing s with
  | nil => rfl
  | cons qa rest ih =>
    simp only [install]
    cases classify s qa.1 <;> exact ih _

private theorem mem_reads_runFrom {R : Type} (H : Q → A)
    (T : PTrace Public Req Pub Q A Ctx R) (s : OracleState Q A) {q : Q} {o : Origin}
    (hm : (q, o) ∈ s.reads) : (q, o) ∈ (T.runFrom H s).final.reads := by
  induction T generalizing s with
  | done r => exact hm
  | read o' q' next ih =>
    dsimp only [PTrace.runFrom]
    exact ih _ _ (List.mem_cons_of_mem _ hm)
  | mark e next ih => exact ih _ hm
  | program owner p next ih =>
    dsimp only [PTrace.runFrom]
    apply ih
    rw [install_reads]
    exact hm

theorem rawReadAddrs_bind {R S : Type} (H : Q → A)
    (T : PTrace Public Req Pub Q A Ctx R) (k : R → PTrace Public Req Pub Q A Ctx S)
    (s : OracleState Q A) :
    rawReadAddrs H (T.bind k) s =
      rawReadAddrs H T s ++ rawReadAddrs H (k (T.runFrom H s).result) (T.runFrom H s).final := by
  induction T generalizing s with
  | done r => rfl
  | mark e next ih => exact ih s
  | program owner p next ih => exact ih _
  | read o q next ih =>
    simp only [PTrace.bind, rawReadAddrs, PTrace.runFrom]
    cases hp : findPatch s.patches q with
    | some p =>
      exact ih _ _
    | none =>
      simp only [List.cons_append]
      exact congrArg (List.cons q) (ih _ _)

theorem escapes_bind {R S : Type} (dom : Finset Q) (H : Q → A)
    (T : PTrace Public Req Pub Q A Ctx R) (k : R → PTrace Public Req Pub Q A Ctx S)
    (s : OracleState Q A) :
    escapes dom H (T.bind k) s ↔
      escapes dom H T s ∨ escapes dom H (k (T.runFrom H s).result) (T.runFrom H s).final := by
  unfold escapes
  rw [rawReadAddrs_bind]
  simp only [List.mem_append]
  constructor
  · rintro ⟨q, h1 | h2, hq⟩
    · exact Or.inl ⟨q, h1, hq⟩
    · exact Or.inr ⟨q, h2, hq⟩
  · rintro (⟨q, h1, hq⟩ | ⟨q, h2, hq⟩)
    · exact ⟨q, Or.inl h1, hq⟩
    · exact ⟨q, Or.inr h2, hq⟩

theorem rawReadAddrs_agree {R : Type} (H1 H2 : Q → A)
    (T : PTrace Public Req Pub Q A Ctx R) (s : OracleState Q A)
    (h : ∀ q o, (q, o) ∈ (T.runFrom H1 s).final.reads → H1 q = H2 q) :
    rawReadAddrs H1 T s = rawReadAddrs H2 T s := by
  induction T generalizing s with
  | done r => rfl
  | mark e next ih => exact ih s h
  | program owner p next ih => exact ih _ h
  | read o q next ih =>
    have hq : H1 q = H2 q :=
      h q o (mem_reads_runFrom H1 (next (effective s.patches H1 q)) _ (List.mem_cons_self ..))
    have heff : effective s.patches H1 q = effective s.patches H2 q := by
      unfold effective
      cases findPatch s.patches q <;> simp [hq]
    simp only [rawReadAddrs, heff]
    cases findPatch s.patches q with
    | some p => exact ih _ _ (by simpa [PTrace.runFrom, heff] using h)
    | none => exact congrArg (List.cons q) (ih _ _ (by simpa [PTrace.runFrom, heff] using h))

def ViewEqOffDom (dom : Finset Q) (H1 : Q → A) (s1 : OracleState Q A)
    (H2 : Q → A) (s2 : OracleState Q A) : Prop :=
  ViewEq H1 s1 H2 s2 ∧
    ∀ q, q ∉ dom → (findPatch s1.patches q = none ↔ findPatch s2.patches q = none)

private theorem viewOffDom_read (dom : Finset Q) (H1 H2 : Q → A) (s1 s2 : OracleState Q A)
    (q : Q) (o1 o2 : Origin) (h : ViewEqOffDom dom H1 s1 H2 s2) :
    ViewEqOffDom dom H1 { s1 with reads := (q, o1) :: s1.reads }
      H2 { s2 with reads := (q, o2) :: s2.reads } :=
  ⟨view_read H1 H2 s1 s2 q o1 o2 h.1, h.2⟩

private theorem viewOffDom_install (dom : Finset Q) (owner : Nat) (p : Patch Q A) :
    ∀ (H1 H2 : Q → A) (s1 s2 : OracleState Q A), ViewEqOffDom dom H1 s1 H2 s2 →
      ViewEqOffDom dom H1 (install owner p s1).1 H2 (install owner p s2).1 := by
  induction p with
  | nil => intro H1 H2 s1 s2 h; exact h
  | cons qa rest ih =>
    intro H1 H2 s1 s2 h
    obtain ⟨hv, hp⟩ := h
    have hfree : Free s1 qa.1 ↔ Free s2 qa.1 := (hv qa.1).2
    simp only [install]
    by_cases hf1 : Free s1 qa.1
    · have hf2 : Free s2 qa.1 := hfree.mp hf1
      have hc1 : classify s1 qa.1 = .installed := (AspisRR.RealSwap.classify_installed s1 qa.1).mpr hf1
      have hc2 : classify s2 qa.1 = .installed := (AspisRR.RealSwap.classify_installed s2 qa.1).mpr hf2
      rw [hc1, hc2]
      apply ih
      refine ⟨view_patch H1 H2 s1 s2 qa.1 qa.2 owner hv, fun q hq => ?_⟩
      by_cases he : qa.1 = q
      · subst he; simp [findPatch]
      · rw [findPatch_cons_ne qa.1 q qa.2 owner _ he, findPatch_cons_ne qa.1 q qa.2 owner _ he]
        exact hp q hq
    · have hf2 : ¬ Free s2 qa.1 := fun hh => hf1 (hfree.mpr hh)
      have hc1 : classify s1 qa.1 ≠ .installed := fun hc => hf1 ((AspisRR.RealSwap.classify_installed s1 qa.1).mp hc)
      have hc2 : classify s2 qa.1 ≠ .installed := fun hc => hf2 ((AspisRR.RealSwap.classify_installed s2 qa.1).mp hc)
      cases h1 : classify s1 qa.1 <;> cases h2 : classify s2 qa.1 <;>
        simp_all only [ne_eq, not_true_eq_false]
      all_goals exact ih H1 H2 s1 s2 ⟨hv, hp⟩

theorem escapes_of_viewEqOffDom {R : Type} (dom : Finset Q)
    (T : PTrace Public Req Pub Q A Ctx R) :
    ∀ (H1 H2 : Q → A) (s1 s2 : OracleState Q A), ViewEqOffDom dom H1 s1 H2 s2 →
      (escapes dom H1 T s1 ↔ escapes dom H2 T s2) := by
  induction T with
  | done r => intro _ _ _ _ _; rfl
  | mark e next ih => intro H1 H2 s1 s2 h; exact ih H1 H2 s1 s2 h
  | program owner p next ih =>
    intro H1 H2 s1 s2 h
    exact ih H1 H2 _ _ (viewOffDom_install dom owner p H1 H2 s1 s2 h)
  | read o q next ih =>
    intro H1 H2 s1 s2 h
    have heff : effective s1.patches H1 q = effective s2.patches H2 q := (h.1 q).1
    have hrec := ih (effective s1.patches H1 q) H1 H2
      { s1 with reads := (q, o) :: s1.reads } { s2 with reads := (q, o) :: s2.reads }
      (viewOffDom_read dom H1 H2 s1 s2 q o o h)
    by_cases hq : q ∈ dom
    · unfold escapes at hrec ⊢
      simp only [rawReadAddrs, heff] at hrec ⊢
      cases hp1 : findPatch s1.patches q <;> cases hp2 : findPatch s2.patches q
      · simp only [List.mem_cons]
        constructor
        · rintro ⟨r, rfl | hm, hr⟩
          · exact (hr hq).elim
          · rcases hrec.mp ⟨r, hm, hr⟩ with ⟨y, hy, hyd⟩
            exact ⟨y, Or.inr hy, hyd⟩
        · rintro ⟨r, rfl | hm, hr⟩
          · exact (hr hq).elim
          · rcases hrec.mpr ⟨r, hm, hr⟩ with ⟨y, hy, hyd⟩
            exact ⟨y, Or.inr hy, hyd⟩
      · simp only [List.mem_cons]
        constructor
        · rintro ⟨r, rfl | hm, hr⟩
          · exact (hr hq).elim
          · exact hrec.mp ⟨r, hm, hr⟩
        · intro hr
          rcases hrec.mpr hr with ⟨y, hy, hyd⟩
          exact ⟨y, Or.inr hy, hyd⟩
      · simp only [List.mem_cons]
        constructor
        · intro hr
          rcases hrec.mp hr with ⟨y, hy, hyd⟩
          exact ⟨y, Or.inr hy, hyd⟩
        · rintro ⟨r, rfl | hm, hr⟩
          · exact (hr hq).elim
          · exact hrec.mpr ⟨r, hm, hr⟩
      · exact hrec
    · have hp := h.2 q hq
      unfold escapes at hrec ⊢
      simp only [rawReadAddrs, heff] at hrec ⊢
      cases hp1 : findPatch s1.patches q with
      | none =>
        have hp2 : findPatch s2.patches q = none := hp.mp hp1
        simp only [hp2, List.mem_cons]
        exact ⟨fun _ => ⟨q, Or.inl rfl, hq⟩, fun _ => ⟨q, Or.inl rfl, hq⟩⟩
      | some p1 =>
        cases hp2 : findPatch s2.patches q with
        | none => exact absurd (hp.mpr hp2) (by rw [hp1]; simp)
        | some p2 => exact hrec

end RawReadOps

section EscapeSwap
variable {Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- One-call off-domain read parity: on every call ordinal `i < n`, both
providers have the same off-domain escape behavior during the call, and for
every off-domain address `q`, either neither reads `q` or neither alters the
patch state at `q`. -/
def CallReadsOffDomSame
    (RP RPL : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
    (dom : Finset Q) (n : Nat) : Prop :=
  ∀ i, i < n → ∀ (c : Ctx) (r : Req) (x : Public) (ss : SimStore) (s : OracleState Q A)
    (u v : CallDraw Q A Seed),
    (escapes dom u.1 (simPhaseCall RP i c r x ss u.2.1 u.2.2) s ↔
     escapes dom v.1 (simPhaseCall RPL i c r x ss v.2.1 v.2.2) s) ∧
    ∀ q, q ∉ dom →
      (findReader ((simPhaseCall RP i c r x ss u.2.1 u.2.2).runFrom u.1 s).final.reads q = none ∧
       findReader ((simPhaseCall RPL i c r x ss v.2.1 v.2.2).runFrom v.1 s).final.reads q = none) ∨
      (findPatch ((simPhaseCall RP i c r x ss u.2.1 u.2.2).runFrom u.1 s).final.patches q = findPatch s.patches q ∧
       findPatch ((simPhaseCall RPL i c r x ss v.2.1 v.2.2).runFrom v.1 s).final.patches q = findPatch s.patches q)

private theorem viewOffDom_of_swapClose
    (RP RPL : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
    (dom : Finset Q) (n : Nat) (hOff : CallReadsOffDomSame RP RPL dom n)
    (i : Nat) (hi : i < n) (c : Ctx) (r : Req) (x : Public) (ss : SimStore) (s : OracleState Q A)
    (u v : CallDraw Q A Seed)
    (hSC : SwapClose RP RPL i c r x ss s u v) :
    ViewEqOffDom dom
      u.1 ((simPhaseCall RP i c r x ss u.2.1 u.2.2).runFrom u.1 s).final
      v.1 ((simPhaseCall RPL i c r x ss v.2.1 v.2.2).runFrom v.1 s).final := by
  refine ⟨hSC.2, fun q hq => ?_⟩
  rcases (hOff i hi c r x ss s u v).2 q hq with ⟨hr1, hr2⟩ | ⟨hp1, hp2⟩
  · have hfree := (hSC.2 q).2
    unfold Free at hfree
    simpa only [hr1, hr2, true_and] using hfree
  · rw [hp1, hp2]

variable (RP RPL : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Pub Q A Ctx Seed) (ctx : Ctx)

private theorem campaignEscapes_split
    (P : ProgProvider Secrets Public Witness Req Pub Q A Ctx Store SimStore Seed Sample SimSample)
    (dom : Finset Q) (k : Nat) (z : Draw Secrets Q A Seed) (u : CallDraw Q A Seed)
    (C : Campaign Public Witness Req Pub Q A Ctx)
    (hpre : pre P E (setOC z k u) k C ctx P.base.initial P.base.simInitial 0 0 0 =
      pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0) :
    campaignEscapes P E ctx C dom (setOC z k u) ↔
      escapes dom u.1 (pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty ∨
      escapes dom u.1
        (cont P E (setOC z k u) k
          ((pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom u.1 OracleState.empty).result)
        ((pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom u.1 OracleState.empty).final := by
  unfold campaignEscapes
  have h1 : (setOC z k u).oracle = u.1 := rfl
  rw [h1, psched_pre P E (setOC z k u) k C ctx P.base.initial P.base.simInitial 0 0 0 (Nat.zero_le k), hpre]
  exact escapes_bind dom u.1 _ (cont P E (setOC z k u) k) OracleState.empty

theorem campaignEscapes_mix_zero (dom : Finset Q)
    (C : Campaign Public Witness Req Pub Q A Ctx) (d : Draw Secrets Q A Seed) :
    campaignEscapes (mixP RP RPL 0) E ctx C dom d = campaignEscapes RP E ctx C dom d := by
  unfold campaignEscapes
  rw [psched_congr (mixP RP RPL 0) RP rfl E d d rfl rfl (fun _ => True)
    (fun m _ => ⟨(mix_ge RP RPL 0 m (Nat.not_lt_zero m)).1, (mix_ge RP RPL 0 m (Nat.not_lt_zero m)).2, rfl, rfl⟩)
    C _ _ _ 0 0 0 (callsOK_all _ C 0 (fun _ _ => trivial))]
  all_goals rfl

theorem campaignEscapes_mix_n (hb : RPL.base = RP.base) (dom : Finset Q)
    (n : Nat) (C : Campaign Public Witness Req Pub Q A Ctx) (hC : CallsBelow n C)
    (d : Draw Secrets Q A Seed) :
    campaignEscapes (mixP RP RPL n) E ctx C dom d = campaignEscapes RPL E ctx C dom d := by
  unfold campaignEscapes
  rw [psched_congr (mixP RP RPL n) RPL hb.symm E d d rfl rfl (fun m => m < n)
    (fun m hm => ⟨(mix_lt RP RPL n m hm).1, (mix_lt RP RPL n m hm).2, rfl, rfl⟩) C _ _ _ 0 0 0 hC, hb]
  all_goals rfl

theorem campaignEscapes_hybrid_step_RP (dom : Finset Q) (n Qmax P : Nat)
    (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowRP RP RPL n jlaw epsRead delta0)
    (hOff : CallReadsOffDomSame RP RPL dom n)
    (hcap : ProviderPatchCapBelow RPL n P)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Req Pub Q A Ctx)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (k : Nat) (hk : k < n) :
    distributionDistance
      (law.mass (campaignEscapes (mixP RP RPL k) E ctx C dom))
      (law.mass (campaignEscapes (mixP RP RPL (k + 1)) E ctx C dom)) ≤
      ((Qmax + n * P : Nat) : ℚ) * epsRead + delta0 := by
  classical
  let delta : ℚ := ((Qmax + n * P : Nat) : ℚ) * epsRead + delta0
  have hd : 0 ≤ delta := add_nonneg (mul_nonneg (Nat.cast_nonneg _) heps) hd0
  rw [hR k hk, hR k hk]
  apply wsum_dist law.weights law.nonnegative law.normalized
    (fun d => (jlaw k).mass (fun u => campaignEscapes (mixP RP RPL k) E ctx C dom (setOC d k u)))
    (fun d => (jlaw k).mass (fun u => campaignEscapes (mixP RP RPL (k + 1)) E ctx C dom (setOC d k u)))
    delta
  intro zw hzw
  have hz : zw.1 ∈ law.weights.map Prod.fst := List.mem_map.mpr ⟨zw, hzw, rfl⟩
  set z := zw.1
  let T1 : CallDraw Q A Seed → Prop := fun u =>
    campaignEscapes (mixP RP RPL k) E ctx C dom (setOC z k u)
  let T2 : CallDraw Q A Seed → Prop := fun u =>
    campaignEscapes (mixP RP RPL (k + 1)) E ctx C dom (setOC z k u)
  let Tp := pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0
  let F := fun u : CallDraw Q A Seed => Tp.runFrom u.1 OracleState.empty
  let K := fun u : CallDraw Q A Seed => ((F u).result, (F u).final)
  have hpk : ∀ u, pre (mixP RP RPL k) E (setOC z k u) k C ctx (mixP RP RPL k).base.initial
      (mixP RP RPL k).base.simInitial 0 0 0 = Tp := fun u => pre_mix RP RPL E k k (Or.inl rfl) z u C _ _ _
  have hpk1 : ∀ u, pre (mixP RP RPL (k + 1)) E (setOC z k u) k C ctx (mixP RP RPL (k + 1)).base.initial
      (mixP RP RPL (k + 1)).base.simInitial 0 0 0 = Tp := fun u => pre_mix RP RPL E k (k + 1) (Or.inr rfl) z u C _ _ _
  have e1 := fun u => campaignEscapes_split RP RPL E ctx (mixP RP RPL k) dom k z u C (hpk u)
  have e2 := fun u => campaignEscapes_split RP RPL E ctx (mixP RP RPL (k + 1)) dom k z u C (hpk1 u)
  have Fagree : ∀ u v : CallDraw Q A Seed, (∀ q o, (q, o) ∈ (F u).final.reads → u.1 q = v.1 q) → F v = F u := by
    intro u v h
    exact runFrom_agree Tp u.1 v.1 OracleState.empty (fun q o hm => (h q o hm).symm)
  have fiber : ∀ w, (jlaw k).mass (fun u => T1 u ∧ K u = w) - (jlaw k).mass (fun u => T2 u ∧ K u = w) ≤
        delta * (jlaw k).mass (fun u => True ∧ K u = w) ∧
      (jlaw k).mass (fun u => T2 u ∧ K u = w) - (jlaw k).mass (fun u => T1 u ∧ K u = w) ≤
        delta * (jlaw k).mass (fun u => True ∧ K u = w) := by
    intro w
    obtain ⟨res, sF⟩ := w
    have h0 : 0 ≤ delta * (jlaw k).mass (fun u => True ∧ K u = (res, sF)) := mul_nonneg hd (mass_nonneg _ _)
    have same : (∀ u, K u = (res, sF) → (T1 u ↔ T2 u)) →
        (jlaw k).mass (fun u => T1 u ∧ K u = (res, sF)) - (jlaw k).mass (fun u => T2 u ∧ K u = (res, sF)) ≤
          delta * (jlaw k).mass (fun u => True ∧ K u = (res, sF)) ∧
        (jlaw k).mass (fun u => T2 u ∧ K u = (res, sF)) - (jlaw k).mass (fun u => T1 u ∧ K u = (res, sF)) ≤
          delta * (jlaw k).mass (fun u => True ∧ K u = (res, sF)) := by
      intro hs
      have e : (jlaw k).mass (fun u => T1 u ∧ K u = (res, sF)) = (jlaw k).mass (fun u => T2 u ∧ K u = (res, sF)) :=
        mass_congr _ _ _ (fun u => ⟨fun h => ⟨(hs u h.2).mp h.1, h.2⟩, fun h => ⟨(hs u h.2).mpr h.1, h.2⟩⟩)
      rw [e, sub_self]
      exact ⟨h0, h0⟩
    have hK : ∀ u, K u = (res, sF) → (F u).result = res ∧ (F u).final = sF := by
      intro u h
      simp only [K, Prod.mk.injEq] at h
      exact h
    cases res with
    | inl b =>
      apply same
      intro u hu
      obtain ⟨h1, _⟩ := hK u hu
      simp only [F, Tp] at h1
      change campaignEscapes (mixP RP RPL k) E ctx C dom (setOC z k u) ↔
        campaignEscapes (mixP RP RPL (k + 1)) E ctx C dom (setOC z k u)
      rw [e1 u, e2 u, h1]
      all_goals rfl
    | inr h =>
      by_cases hal : @decide (RP.base.allowed h.c h.r) (RP.base.allowedDecidable h.c h.r) = true
      · by_cases hex : ∃ u0 : CallDraw Q A Seed, K u0 = (Sum.inr h, sF)
        · obtain ⟨u0, hu0⟩ := hex
          have hsF_reads : sF.reads.length ≤ Qmax := by
            have hf0 := (hK u0 hu0).2
            rw [← hf0]
            exact le_trans (prefix_reads_le_simJournal RP RPL hS.1 E ctx C z u0.1 k) (hQ z hz u0.1)
          have hsF_patches : sF.patches.length ≤ n * P := by
            have hf0 := (hK u0 hu0).2
            rw [← hf0]
            exact le_trans (prefix_patches_le RP RPL hS.1 E ctx C z u0.1 n k P (Nat.le_of_lt hk) hcap)
              (Nat.mul_le_mul_right P (Nat.le_of_lt hk))
          have hdelta_le : ((sF.reads.length + sF.patches.length : Nat) : ℚ) * epsRead + delta0 ≤ delta := by
            have h1 : ((sF.reads.length + sF.patches.length : Nat) : ℚ) ≤ ((Qmax + n * P : Nat) : ℚ) :=
              Nat.cast_le.mpr (Nat.add_le_add hsF_reads hsF_patches)
            have h2 := mul_le_mul_of_nonneg_right h1 heps
            linarith
          obtain ⟨φ, hfix, hpres, hbad⟩ := hS.2 k hk h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF
          have Kinv : ∀ u v : CallDraw Q A Seed, (∀ q o, (q, o) ∈ sF.reads → u.1 q = v.1 q) →
              (K u = (Sum.inr h, sF) ↔ K v = (Sum.inr h, sF)) := by
            intro u v huv
            constructor
            · intro hu
              have e := Fagree u v (by rw [(hK u hu).2]; exact huv)
              show ((F v).result, (F v).final) = _
              rw [e]; exact hu
            · intro hv
              have e := Fagree v u (by rw [(hK v hv).2]; exact fun q o hm => (huv q o hm).symm)
              show ((F u).result, (F u).final) = _
              rw [e]; exact hv
          have Kφ : ∀ u, K (φ u) = (Sum.inr h, sF) ↔ K u = (Sum.inr h, sF) :=
            fun u => (Kinv u (φ u) (fun q o hm => (hfix u q o hm).symm)).symm
          have m2 : (jlaw k).mass (fun u => T2 u ∧ K u = (Sum.inr h, sF)) =
              (jlaw k).mass (fun u => T2 (φ u) ∧ K u = (Sum.inr h, sF)) := by
            rw [← hpres (fun u => T2 u ∧ K u = (Sum.inr h, sF))]
            exact mass_congr _ _ _ (fun u => ⟨fun hh => ⟨hh.1, (Kφ u).mp hh.2⟩, fun hh => ⟨hh.1, (Kφ u).mpr hh.2⟩⟩)
          have hb := hbad (fun u => True ∧ K u = (Sum.inr h, sF)) (fun u v huv => by
            simp only [true_and]; exact Kinv u v huv)
          have hb' : (jlaw k).mass (fun u => K u = (Sum.inr h, sF) ∧
              ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u)) ≤
                delta * (jlaw k).mass (fun u => True ∧ K u = (Sum.inr h, sF)) := by
            refine le_trans (le_of_eq (mass_congr _ _ _ (fun u => by simp only [true_and])))
              (le_trans hb (mul_le_mul_of_nonneg_right hdelta_le (mass_nonneg _ _)))
          have core : ∀ u, K u = (Sum.inr h, sF) →
              ¬ ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u) →
                (T1 u ↔ T2 (φ u)) := by
            intro u hu hc
            have hc' := Classical.not_not.mp hc
            obtain ⟨hr1, hf1⟩ := hK u hu
            have hFφ : F (φ u) = F u := Fagree u (φ u) (by rw [hf1]; exact fun q o hm => (hfix u q o hm).symm)
            have hPreEsc : escapes dom u.1 Tp OracleState.empty ↔ escapes dom (φ u).1 Tp OracleState.empty := by
              unfold escapes
              rw [rawReadAddrs_agree u.1 (φ u).1 Tp OracleState.empty
                (fun q o hm => (hfix u q o (by simpa [F, hf1] using hm)).symm)]
            simp only [F, Tp] at hFφ hr1 hf1
            change campaignEscapes (mixP RP RPL k) E ctx C dom (setOC z k u) ↔
              campaignEscapes (mixP RP RPL (k + 1)) E ctx C dom (setOC z k (φ u))
            rw [e1 u, e2 (φ u), hFφ, hr1, hf1]
            apply or_congr hPreEsc
            simp only [cont]
            rw [call_shape (mixP RP RPL k) E (setOC z k u) k h.r h.deliver h.next h.c h.st h.ss h.j h.o hal,
                call_shape (mixP RP RPL (k + 1)) E (setOC z k (φ u)) k h.r h.deliver h.next h.c h.st h.ss h.j h.o hal]
            have ew1 : simPhaseCall (mixP RP RPL k) k h.c h.r ((mixP RP RPL k).base.publicOf (setOC z k u).family h.c h.r)
                h.ss ((setOC z k u).simSamplerCoins k) ((setOC z k u).simCodeCoins k) =
                simPhaseCall RP k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss u.2.1 u.2.2 := by
              obtain ⟨a1, a2⟩ := mix_ge RP RPL k k (Nat.lt_irrefl k)
              rw [simPhase_congr _ _ k a1 a2, (setOC_coins z k u).1, (setOC_coins z k u).2]
              all_goals rfl
            have ew2 : simPhaseCall (mixP RP RPL (k + 1)) k h.c h.r ((mixP RP RPL (k + 1)).base.publicOf
                (setOC z k (φ u)).family h.c h.r) h.ss ((setOC z k (φ u)).simSamplerCoins k)
                ((setOC z k (φ u)).simCodeCoins k) =
                simPhaseCall RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss (φ u).2.1 (φ u).2.2 := by
              obtain ⟨a1, a2⟩ := mix_lt RP RPL (k + 1) k (Nat.lt_succ_self k)
              rw [simPhase_congr _ _ k a1 a2, (setOC_coins z k (φ u)).1, (setOC_coins z k (φ u)).2]
              all_goals rfl
            rw [ew1, ew2]
            change escapes dom u.1 ((simPhaseCall RP k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss u.2.1 u.2.2).bind _) sF ↔
              escapes dom (φ u).1 ((simPhaseCall RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss (φ u).2.1 (φ u).2.2).bind _) sF
            rw [escapes_bind, escapes_bind]
            apply or_congr (hOff k hk h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u)).1
            have hvo := viewOffDom_of_swapClose RP RPL dom n hOff k hk h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u) hc'
            rw [← hc'.1]
            change escapes dom u.1 (pscheduled (mixP RP RPL k) E (fun _ => .simulated) (setOC z k u) _ _ _ _ (k + 1) h.j h.o) _ ↔
              escapes dom (φ u).1 (pscheduled (mixP RP RPL (k + 1)) E (fun _ => .simulated) (setOC z k (φ u)) _ _ _ _ (k + 1) h.j h.o) _
            rw [suffix_mix RP RPL E k z u (φ u)]
            exact escapes_of_viewEqOffDom dom _ u.1 (φ u).1 _ _ hvo
          constructor
          · rw [m2]
            exact le_trans (mass_diff_le (jlaw k) (fun u => K u = (Sum.inr h, sF)) T1 (fun u => T2 (φ u))
              (fun u => ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u))
              (fun u hu hc => core u hu hc)) hb'
          · rw [m2]
            exact le_trans (mass_diff_le (jlaw k) (fun u => K u = (Sum.inr h, sF)) (fun u => T2 (φ u)) T1
              (fun u => ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u))
              (fun u hu hc => (core u hu hc).symm)) hb'
        · apply same
          intro u hu
          exact (hex ⟨u, hu⟩).elim
      · apply same
        intro u hu
        obtain ⟨h1, h2⟩ := hK u hu
        simp only [F, Tp] at h1 h2
        change campaignEscapes (mixP RP RPL k) E ctx C dom (setOC z k u) ↔
          campaignEscapes (mixP RP RPL (k + 1)) E ctx C dom (setOC z k u)
        rw [e1 u, e2 u, h1, h2]
        have hal1 : ¬ (@decide ((mixP RP RPL k).base.allowed h.c h.r)
            ((mixP RP RPL k).base.allowedDecidable h.c h.r) = true) := hal
        have hal2 : ¬ (@decide ((mixP RP RPL (k + 1)).base.allowed h.c h.r)
            ((mixP RP RPL (k + 1)).base.allowedDecidable h.c h.r) = true) := hal
        have e : cont (mixP RP RPL k) E (setOC z k u) k (.inr h) =
            cont (mixP RP RPL (k + 1)) E (setOC z k u) k (.inr h) := by
          simp only [cont, pscheduled, pcheckedCall, if_neg hal1, if_neg hal2, PTrace.bind]
          rw [suffix_mix RP RPL E k z u u]
          all_goals rfl
        rw [e]
  have hone : ∑ w ∈ ((jlaw k).weights.map fun y => K y.1).toFinset, (jlaw k).mass (fun u => True ∧ K u = w) = 1 := by
    have hp := mass_partition (jlaw k) K (fun _ => True)
    rw [mass_true] at hp
    exact hp.symm
  show (jlaw k).mass T1 - (jlaw k).mass T2 ≤ delta ∧ (jlaw k).mass T2 - (jlaw k).mass T1 ≤ delta
  rw [mass_partition (jlaw k) K T1, mass_partition (jlaw k) K T2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  constructor
  · calc _ ≤ ∑ w ∈ ((jlaw k).weights.map fun y => K y.1).toFinset, delta * (jlaw k).mass (fun u => True ∧ K u = w) :=
          Finset.sum_le_sum (fun w _ => (fiber w).1)
      _ = delta := by rw [← Finset.mul_sum, hone, mul_one]
  · calc _ ≤ ∑ w ∈ ((jlaw k).weights.map fun y => K y.1).toFinset, delta * (jlaw k).mass (fun u => True ∧ K u = w) :=
          Finset.sum_le_sum (fun w _ => (fiber w).2)
      _ = delta := by rw [← Finset.mul_sum, hone, mul_one]

theorem campaignEscapes_swap_dist_RP (dom : Finset Q) (n Qmax P : Nat)
    (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowRP RP RPL n jlaw epsRead delta0)
    (hOff : CallReadsOffDomSame RP RPL dom n)
    (hcap : ProviderPatchCapBelow RPL n P)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Req Pub Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax) :
    distributionDistance
      (law.mass (campaignEscapes RP E ctx C dom))
      (law.mass (campaignEscapes RPL E ctx C dom)) ≤
      n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0) := by
  have chain := distance_chain
    (fun i => law.mass (campaignEscapes (mixP RP RPL i) E ctx C dom))
    (fun _ => ((Qmax + n * P : Nat) : ℚ) * epsRead + delta0) n
    (fun i hi => campaignEscapes_hybrid_step_RP RP RPL E ctx dom n Qmax P jlaw epsRead delta0
      heps hd0 hS hOff hcap law hR C hQ i hi)
  rw [sumCalls_const] at chain
  have h0 : law.mass (campaignEscapes (mixP RP RPL 0) E ctx C dom) =
      law.mass (campaignEscapes RP E ctx C dom) := by
    apply congrArg law.mass; funext d; exact campaignEscapes_mix_zero RP RPL E ctx dom C d
  have hn : law.mass (campaignEscapes (mixP RP RPL n) E ctx C dom) =
      law.mass (campaignEscapes RPL E ctx C dom) := by
    apply congrArg law.mass; funext d; exact campaignEscapes_mix_n RP RPL E ctx hS.1 dom n C hC d
  rw [h0, hn] at chain
  exact chain

theorem campaignEscapes_swap_le (dom : Finset Q) (n Qmax P : Nat)
    (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowRP RP RPL n jlaw epsRead delta0)
    (hOff : CallReadsOffDomSame RP RPL dom n)
    (hcap : ProviderPatchCapBelow RPL n P)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Req Pub Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax) :
    law.mass (campaignEscapes RPL E ctx C dom) ≤
      law.mass (campaignEscapes RP E ctx C dom) +
        n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0) := by
  have hd := campaignEscapes_swap_dist_RP RP RPL E ctx dom n Qmax P jlaw epsRead delta0
    heps hd0 hS hOff hcap law hR C hC hQ
  have h1 : law.mass (campaignEscapes RPL E ctx C dom) -
      law.mass (campaignEscapes RP E ctx C dom) ≤
        n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0) :=
    le_trans (le_max_right _ _) hd
  linarith

end EscapeSwap

#print axioms escapes_of_viewEqOffDom
#print axioms campaignEscapes_swap_dist_RP
#print axioms campaignEscapes_swap_le
end AspisE2E.F2Morning.Probe
