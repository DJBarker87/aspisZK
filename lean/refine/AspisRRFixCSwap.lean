import AspisRRFixBSwap
import AspisRRBlitzGlueTargets

/-! FixC swap repair (counts both prior reads AND prior patches):
- `SimSwapCloseBelowRP`: one-call swap closeness for `i < n` with bad mass bounded by
  `((s.reads.length + s.patches.length : Nat) : ℚ) * epsRead + delta0` times `mass G`,
  closing the `s.patches ≠ []` residual left by `SimSwapCloseBelowR` (`fixB`).
- `ProviderPatchCapBelow`: `ProviderPatchCap` restricted to call ordinals `i < n`.
- `prefix_patches_le`: at the start of call `k ≤ n` in the simulated run,
  `sF.patches.length ≤ k * P ≤ n * P`.
- `family_hybrid_step_RP`, `family_swap_dist_RP`, `family_sim_swap_of_RP`,
  `family_transport_swap_RP`, `transport_swap_RP`: telescoping swap bound
  `n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0)`. -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixC.Swap
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealSimSplit
  AspisRR.RealCoupling AspisRR.RealAssemble AspisRR.RealHidden AspisRR.RealSwap
  AspisRR.BlitzGlue AspisRR.BlitzEvent AspisRR.FixB.Swap

section ReadPatchBoundedSwap
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- FixC repair: one-call swap closeness for `i < n` with bad mass bounded linearly in the
combined prior read + patch count: `((s.reads.length + s.patches.length : Nat) : ℚ) * epsRead + delta0`. -/
def SimSwapCloseBelowRP
    (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (n : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed)) (epsRead delta0 : ℚ) : Prop :=
  RPL.base = RP.base ∧
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (s : OracleState Q A),
    ∃ φ : CallDraw Q A Seed → CallDraw Q A Seed,
      (∀ u q o, (q, o) ∈ s.reads → (φ u).1 q = u.1 q) ∧
      (∀ ev : CallDraw Q A Seed → Prop, (jlaw i).mass (fun u => ev (φ u)) = (jlaw i).mass ev) ∧
      ∀ G : CallDraw Q A Seed → Prop, ReadDetermined s G →
        (jlaw i).mass (fun u => G u ∧ ¬ SwapClose RP RPL i c r x ss s u (φ u)) ≤
          (((s.reads.length + s.patches.length : Nat) : ℚ) * epsRead + delta0) * (jlaw i).mass G

/-- Provider owner: at most `P` attempted patch points in every call ordinal `i < n`
(`ProviderPatchCap` restricted to ordinals below `n`). -/
def ProviderPatchCapBelow
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (n P : Nat) : Prop :=
  ∀ i, i < n → ∀ a : CallStart Public Request Q A Ctx SimStore Seed,
    (callPatch RP i a).length ≤ P

private theorem install_patches_length_le (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    (install owner p s).1.patches.length ≤ s.patches.length + p.length := by
  induction p generalizing s with
  | nil => simp [install]
  | cons qa rest ih =>
    simp only [install]
    cases classify s qa.1 with
    | installed =>
      have h := ih { s with patches := (qa.1, qa.2, owner) :: s.patches }
      simp only [List.length_cons] at h ⊢
      omega
    | readBefore _ =>
      have h := ih s
      simp only [List.length_cons]
      omega
    | patchedBefore _ =>
      have h := ih s
      simp only [List.length_cons]
      omega

private theorem runFrom_embed_patches {R : Type} (H : Q → A)
    (T : Trace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    ((embed T).runFrom H s).final.patches = s.patches := by
  induction T generalizing s with
  | done r => rfl
  | read o q next ih =>
    dsimp only [embed, PTrace.runFrom]
    exact ih _ _
  | mark e next ih =>
    dsimp only [embed, PTrace.runFrom]
    exact ih _

private theorem runFrom_preTrace_patches
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed)
    (H : Q → A) (s : OracleState Q A) :
    ((preTrace RP i c r x ss sc cc).runFrom H s).final.patches = s.patches := by
  simp only [preTrace, PTrace.runFrom, runFrom_bind, plift, runFrom_embed_patches]

private theorem runFrom_simPhaseCall_patches_le
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (n P : Nat) (hcap : ProviderPatchCapBelow RP n P)
    (i : Nat) (hi : i < n) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed)
    (H : Q → A) (s : OracleState Q A) :
    ((simPhaseCall RP i c r x ss sc cc).runFrom H s).final.patches.length ≤ s.patches.length + P := by
  rw [simPhaseCall_eq, runFrom_bind]
  dsimp only [PTrace.runFrom]
  have hpre := runFrom_preTrace_patches RP i c r x ss sc cc H s
  have hlen : ((preTrace RP i c r x ss sc cc).runFrom H s).result.1.2.length ≤ P :=
    hcap i hi ⟨c, r, x, ss, sc, cc, H, s⟩
  have hins := install_patches_length_le i ((preTrace RP i c r x ss sc cc).runFrom H s).result.1.2
    ((preTrace RP i c r x ss sc cc).runFrom H s).final
  rw [hpre] at hins
  omega

private theorem runFrom_pcheckedCall_patches_le
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Q A Seed) (n P : Nat) (hcap : ProviderPatchCapBelow RP n P)
    (i : Nat) (hi : i < n) (c : Ctx) (r : Request) (st : Store) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) :
    ((pcheckedCall RP .simulated d i c r st ss).runFrom H s).final.patches.length ≤ s.patches.length + P := by
  dsimp only [pcheckedCall]
  split_ifs
  · simp only [PTrace.runFrom, runFrom_bind]
    exact runFrom_simPhaseCall_patches_le RP n P hcap i hi c r (RP.base.publicOf d.family c r)
      ss (d.simSamplerCoins i) (d.simCodeCoins i) H s
  · simp only [PTrace.runFrom]
    exact Nat.le_add_right _ _

/-- Running the prefix before call `k ≤ n` installs at most `(k - i) * P` patches under
`ProviderPatchCapBelow RPL n P`. -/
theorem pre_patches_le_aux
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (n k P : Nat) (hk : k ≤ n)
    (hcap : ProviderPatchCapBelow RPL n P)
    (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A), i ≤ k →
      ((pre RPL E d k C c st ss i j o).runFrom H s).final.patches.length ≤
        s.patches.length + (k - i) * P := by
  induction C with
  | stop b =>
    intro c st ss i j o s _
    simp only [pre, PTrace.runFrom]
    exact Nat.le_add_right _ _
  | ask q next ih =>
    intro c st ss i j o s hi
    dsimp only [pre, PTrace.runFrom]
    exact ih (effective s.patches H q) c (RPL.base.observeRead q _ st) (RPL.base.simObserveRead q _ ss)
      i j o { s with reads := (q, .requester) :: s.reads } hi
  | call r deliver next ih =>
    intro c st ss i j o s hi
    dsimp only [pre]
    by_cases hik : i = k
    · simp only [hik, ↓reduceIte, PTrace.runFrom, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      exact le_rfl
    · simp only [hik, ↓reduceIte, runFrom_bind, PTrace.runFrom]
      have hilt : i < k := Nat.lt_of_le_of_ne hi hik
      set z := (pcheckedCall RPL .simulated d i c r st ss).runFrom H s
      have h1 : z.final.patches.length ≤ s.patches.length + P :=
        runFrom_pcheckedCall_patches_le RPL d n P hcap i (Nat.lt_of_lt_of_le hilt hk) c r st ss H s
      have h2 := ih (if deliver then some z.result.1 else none) c z.result.2.1 z.result.2.2 (i + 1) j o z.final hilt
      have hsub : k - i = (k - (i + 1)) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul]
      omega
  | prove x w next ih =>
    intro c st ss i j o s hi
    dsimp only [pre]
    rw [runFrom_bind]
    dsimp only [PTrace.runFrom]
    set z := (embed (external RPL.base (.ownProver o) (if @decide (RPL.base.relation x w) (RPL.base.relationDecidable x w)
      then E.ownProve c x w (d.ownCoins o) else .done none) st ss)).runFrom H s
    have hemb : z.final.patches = s.patches := runFrom_embed_patches H _ s
    have h2 := ih z.result.1 c z.result.2.1 z.result.2.2 i j (o + 1) z.final hi
    rw [hemb] at h2
    exact h2
  | submit code next ih =>
    intro c st ss i j o s hi
    dsimp only [pre]
    rw [runFrom_bind]
    dsimp only []
    rw [runFrom_bind]
    dsimp only [PTrace.runFrom]
    set z := (embed (external RPL.base .requester code st ss)).runFrom H s
    set v := (embed (external RPL.base (.verifier j) (E.verify z.result.1) z.result.2.1 z.result.2.2)).runFrom H z.final
    have hemb1 : z.final.patches = s.patches := runFrom_embed_patches H _ s
    have hemb2 : v.final.patches = z.final.patches := runFrom_embed_patches H _ z.final
    have h2 := ih v.result.1 c v.result.2.1 v.result.2.2 i (j + 1) o v.final hi
    rw [hemb2, hemb1] at h2
    exact h2
  | advance proposed next ih =>
    intro c st ss i j o s hi
    dsimp only [pre, PTrace.runFrom]
    exact ih (E.contextStep c proposed) st ss i j o s hi

/-- At the start of call `k ≤ n` in the hybrid prefix of `mixP RP RPL k`, the installed patch
count is at most `k * P` (and hence at most `n * P`). -/
theorem prefix_patches_le
    (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hb : RPL.base = RP.base)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (z : Draw Secrets Q A Seed) (H : Q → A) (n k P : Nat) (hk : k ≤ n)
    (hcap : ProviderPatchCapBelow RPL n P) :
    ((pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom H
      OracleState.empty).final.patches.length ≤ k * P := by
  have hpre :
      pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0 =
        pre RPL E { z with oracle := H } k C ctx RPL.base.initial RPL.base.simInitial 0 0 0 := by
    rw [hb]
    exact pre_mix_eq_RPL RP RPL hb E z H k C ctx RP.base.initial RP.base.simInitial 0 0 0 (Nat.zero_le k)
  rw [hpre]
  have h := pre_patches_le_aux RPL E { z with oracle := H } n k P hk hcap C H
    ctx RPL.base.initial RPL.base.simInitial 0 0 0 OracleState.empty (Nat.zero_le k)
  simpa [OracleState.empty] using h

variable (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

/-- Family-parameterized hybrid step under `SimSwapCloseBelowRP`, `SwapResampleBelow`, and
`ProviderPatchCapBelow`, discharging `sF.reads.length ≤ Qmax` from `hQ` and
`sF.patches.length ≤ n * P` from `hcap`. -/
theorem family_hybrid_step_RP (n Qmax P : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowRP RP RPL n jlaw epsRead delta0)
    (hcap : ProviderPatchCapBelow RPL n P)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (test : Secrets → Bool × List (Seen Public Request Publication Q A Ctx) → Prop)
    (k : Nat) (hk : k < n) :
    distributionDistance
      (law.mass (fun d => test d.family (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C d))))
      (law.mass (fun d => test d.family (pobservation (pexecution (mixP RP RPL (k + 1)) E .simulated ctx C d)))) ≤
      ((Qmax + n * P : Nat) : ℚ) * epsRead + delta0 := by
  classical
  let delta : ℚ := ((Qmax + n * P : Nat) : ℚ) * epsRead + delta0
  have hd : 0 ≤ delta := add_nonneg (mul_nonneg (Nat.cast_nonneg _) heps) hd0
  rw [hR k hk, hR k hk]
  apply wsum_dist law.weights law.nonnegative law.normalized
    (fun d => (jlaw k).mass (fun u =>
      test (setOC d k u).family (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C (setOC d k u)))))
    (fun d => (jlaw k).mass (fun u =>
      test (setOC d k u).family (pobservation (pexecution (mixP RP RPL (k + 1)) E .simulated ctx C (setOC d k u)))))
    delta
  intro zw hzw
  have hz : zw.1 ∈ law.weights.map Prod.fst := List.mem_map.mpr ⟨zw, hzw, rfl⟩
  set z := zw.1
  let testZ : Bool × List (Seen Public Request Publication Q A Ctx) → Prop := test z.family
  let T1 : CallDraw Q A Seed → Prop := fun u =>
    testZ (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C (setOC z k u)))
  let T2 : CallDraw Q A Seed → Prop := fun u =>
    testZ (pobservation (pexecution (mixP RP RPL (k + 1)) E .simulated ctx C (setOC z k u)))
  let Tp := pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0
  let F := fun u : CallDraw Q A Seed => Tp.runFrom u.1 OracleState.empty
  let K := fun u : CallDraw Q A Seed => ((F u).result, (F u).final)
  have hpk : ∀ u, pre (mixP RP RPL k) E (setOC z k u) k C ctx (mixP RP RPL k).base.initial
      (mixP RP RPL k).base.simInitial 0 0 0 = Tp := fun u => pre_mix RP RPL E k k (Or.inl rfl) z u C _ _ _
  have hpk1 : ∀ u, pre (mixP RP RPL (k + 1)) E (setOC z k u) k C ctx (mixP RP RPL (k + 1)).base.initial
      (mixP RP RPL (k + 1)).base.simInitial 0 0 0 = Tp := fun u => pre_mix RP RPL E k (k + 1) (Or.inr rfl) z u C _ _ _
  have o1 := fun u => obs_split RP RPL E ctx (mixP RP RPL k) k z u C (hpk u)
  have o2 := fun u => obs_split RP RPL E ctx (mixP RP RPL (k + 1)) k z u C (hpk1 u)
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
      show testZ _ ↔ testZ _
      rw [o1 u, o2 u, h1]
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
            simp only [F, Tp] at hFφ hr1 hf1
            show testZ _ ↔ testZ _
            rw [o1 u, o2 (φ u), hFφ, hr1, hf1]
            simp only [cont]
            obtain ⟨c1, c2⟩ := call_obs (mixP RP RPL k) E (setOC z k u) k h.r h.deliver h.next h.c h.st h.ss h.j h.o
              u.1 sF hal
            obtain ⟨d1, d2⟩ := call_obs (mixP RP RPL (k + 1)) E (setOC z k (φ u)) k h.r h.deliver h.next h.c h.st h.ss
              h.j h.o (φ u).1 sF hal
            rw [c1, c2, d1, d2]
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
            obtain ⟨er, ev⟩ := hc'
            rw [← er, suffix_mix RP RPL E k z u (φ u)]
            exact view_tail _ u.1 (φ u).1 _ _ ev _ _ testZ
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
        show testZ _ ↔ testZ _
        rw [o1 u, o2 u, h1, h2]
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

/-- Telescoping family-parameterized swap bound: `n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0)`. -/
theorem family_swap_dist_RP (n Qmax P : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowRP RP RPL n jlaw epsRead delta0)
    (hcap : ProviderPatchCapBelow RPL n P)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (test : Secrets → Bool × List (Seen Public Request Publication Q A Ctx) → Prop) :
    distributionDistance
      (law.mass (fun d => test d.family (pobservation (pexecution RP E .simulated ctx C d))))
      (law.mass (fun d => test d.family (pobservation (pexecution RPL E .simulated ctx C d)))) ≤
      n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0) := by
  have chain := distance_chain
    (fun i => law.mass (fun d => test d.family (pobservation (pexecution (mixP RP RPL i) E .simulated ctx C d))))
    (fun _ => ((Qmax + n * P : Nat) : ℚ) * epsRead + delta0) n
    (fun i hi => family_hybrid_step_RP RP RPL E ctx n Qmax P jlaw epsRead delta0 heps hd0 hS hcap law hR C hQ test i hi)
  rw [sumCalls_const] at chain
  simp only [exec_mix_zero RP RPL E ctx C, exec_mix_n RP RPL E ctx hS.1 n C hC] at chain
  exact chain

/-- Derives `FamilySimSwapFor` directly from `SimSwapCloseBelowRP` and `ProviderPatchCapBelow`. -/
theorem family_sim_swap_of_RP (n Qmax P : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowRP RP RPL n jlaw epsRead delta0)
    (hcap : ProviderPatchCapBelow RPL n P)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax) :
    FamilySimSwapFor RP RPL E ctx law C (n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0)) := by
  intro test
  have hd := family_swap_dist_RP RP RPL E ctx n Qmax P jlaw epsRead delta0 heps hd0 hS hcap law hR C hC hQ test
  have h1 : law.mass (fun d => test d.family (pobservation (pexecution RP E .simulated ctx C d))) -
      law.mass (fun d => test d.family (pobservation (pexecution RPL E .simulated ctx C d))) ≤
        n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0) := le_trans (le_max_left _ _) hd
  linarith

/-- Family visible transport through `SimSwapCloseBelowRP` and `ProviderPatchCapBelow`. -/
theorem family_transport_swap_RP (n Qmax P : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowRP RP RPL n jlaw epsRead delta0)
    (hcap : ProviderPatchCapBelow RPL n P)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (eps0 : ℚ) (hT : FamilyVisibleTransportFor RP E ctx law C eps0) :
    FamilyVisibleTransportFor RPL E ctx law C (eps0 + n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0)) :=
  family_transport_swap RP RPL E ctx law C eps0 (n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0))
    hS.1 hT (family_sim_swap_of_RP RP RPL E ctx n Qmax P jlaw epsRead delta0 heps hd0 hS hcap law hR C hC hQ)

/-- Plain (non-family) visible transport through `SimSwapCloseBelowRP` and `ProviderPatchCapBelow`. -/
theorem transport_swap_RP (n Qmax P : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowRP RP RPL n jlaw epsRead delta0)
    (hcap : ProviderPatchCapBelow RPL n P)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (eps0 : ℚ) (hT : VisibleTransportFor RP E ctx law C eps0) :
    VisibleTransportFor RPL E ctx law C (eps0 + n * (((Qmax + n * P : Nat) : ℚ) * epsRead + delta0)) := by
  intro test
  have h1 := hT test
  have h2 := family_swap_dist_RP RP RPL E ctx n Qmax P jlaw epsRead delta0 heps hd0 hS hcap law hR C hC hQ
    (fun _ obs => test obs)
  rw [hS.1]
  exact le_trans (distance_triangle _ _ _) (add_le_add h1 h2)

end ReadPatchBoundedSwap

#check @SimSwapCloseBelowRP
#check @ProviderPatchCapBelow
#check @prefix_patches_le
#check @family_hybrid_step_RP
#check @family_sim_swap_of_RP
#check @family_transport_swap_RP
#check @transport_swap_RP
#print axioms prefix_patches_le
#print axioms family_hybrid_step_RP
#print axioms family_sim_swap_of_RP
#print axioms family_transport_swap_RP
#print axioms transport_swap_RP
end AspisRR.FixC.Swap
end
