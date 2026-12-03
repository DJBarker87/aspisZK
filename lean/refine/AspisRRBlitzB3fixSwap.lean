import AspisRRRealSwap
set_option autoImplicit false
namespace AspisRR.BlitzB3fix.Swap
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealSimSplit
  AspisRR.RealCoupling AspisRR.RealAssemble AspisRR.RealHidden AspisRR.RealSwap
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
noncomputable def SimSwapCloseBelow
    (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (n : Nat) (jlaw : Nat → Law (CallDraw Q A Seed)) (delta : ℚ) : Prop :=
  RPL.base = RP.base ∧
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (s : OracleState Q A),
    ∃ φ : CallDraw Q A Seed → CallDraw Q A Seed,
      (∀ u q o, (q, o) ∈ s.reads → (φ u).1 q = u.1 q) ∧
      (∀ ev : CallDraw Q A Seed → Prop, (jlaw i).mass (fun u => ev (φ u)) = (jlaw i).mass ev) ∧
      ∀ G : CallDraw Q A Seed → Prop, ReadDetermined s G →
        (jlaw i).mass (fun u => G u ∧ ¬ SwapClose RP RPL i c r x ss s u (φ u)) ≤ delta * (jlaw i).mass G

variable (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
theorem hybrid_step (n : Nat) (jlaw : Nat → Law (CallDraw Q A Seed)) (delta : ℚ) (hd : 0 ≤ delta)
    (hS : SimSwapCloseBelow RP RPL n jlaw delta) (law : Law (Draw Secrets Q A Seed)) (hR : SwapResample law jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop) (k : Nat) (hk : k < n) :
    distributionDistance (law.mass (fun d => test (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C d))))
      (law.mass (fun d => test (pobservation (pexecution (mixP RP RPL (k+1)) E .simulated ctx C d)))) ≤ delta := by
  classical
  rw [hR k, hR k]
  apply wsum_dist law.weights law.nonnegative law.normalized
    (fun d => (jlaw k).mass (fun u => test (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C (setOC d k u)))))
    (fun d => (jlaw k).mass (fun u =>
      test (pobservation (pexecution (mixP RP RPL (k+1)) E .simulated ctx C (setOC d k u))))) delta
  intro zw _
  generalize zw.1 = z
  -- `z`: one value of everything except the oracle and call `k`'s coins
  let T1 : CallDraw Q A Seed → Prop := fun u =>
    test (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C (setOC z k u)))
  let T2 : CallDraw Q A Seed → Prop := fun u =>
    test (pobservation (pexecution (mixP RP RPL (k+1)) E .simulated ctx C (setOC z k u)))
  let Tp := pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0
  let F := fun u : CallDraw Q A Seed => Tp.runFrom u.1 OracleState.empty
  let K := fun u : CallDraw Q A Seed => ((F u).result, (F u).final)
  have hpk : ∀ u, pre (mixP RP RPL k) E (setOC z k u) k C ctx (mixP RP RPL k).base.initial
      (mixP RP RPL k).base.simInitial 0 0 0 = Tp := fun u => pre_mix RP RPL E k k (Or.inl rfl) z u C _ _ _
  have hpk1 : ∀ u, pre (mixP RP RPL (k+1)) E (setOC z k u) k C ctx (mixP RP RPL (k+1)).base.initial
      (mixP RP RPL (k+1)).base.simInitial 0 0 0 = Tp := fun u => pre_mix RP RPL E k (k+1) (Or.inr rfl) z u C _ _ _
  have o1 := fun u => obs_split RP RPL E ctx (mixP RP RPL k) k z u C (hpk u)
  have o2 := fun u => obs_split RP RPL E ctx (mixP RP RPL (k+1)) k z u C (hpk1 u)
  -- the prefix depends on the oracle only at the addresses it read
  have Fagree : ∀ u v : CallDraw Q A Seed, (∀ q o, (q, o) ∈ (F u).final.reads → u.1 q = v.1 q) → F v = F u := by
    intro u v h
    exact runFrom_agree Tp u.1 v.1 OracleState.empty (fun q o hm => (h q o hm).symm)
  -- the fibre bound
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
      show test _ ↔ test _
      rw [o1 u, o2 u, h1]
      all_goals rfl
    | inr h =>
      by_cases hal : @decide (RP.base.allowed h.c h.r) (RP.base.allowedDecidable h.c h.r) = true
      · -- allowed: the swap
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
          refine le_trans (le_of_eq (mass_congr _ _ _ (fun u => ?_))) hb
          simp only [true_and]
        -- the core: off the bad event the two observations agree
        have core : ∀ u, K u = (Sum.inr h, sF) →
            ¬ ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u) →
              (T1 u ↔ T2 (φ u)) := by
          intro u hu hc
          have hc' := Classical.not_not.mp hc
          obtain ⟨hr1, hf1⟩ := hK u hu
          have hFφ : F (φ u) = F u := Fagree u (φ u) (by rw [hf1]; exact fun q o hm => (hfix u q o hm).symm)
          simp only [F, Tp] at hFφ hr1 hf1
          show test _ ↔ test _
          rw [o1 u, o2 (φ u), hFφ, hr1, hf1]
          simp only [cont]
          obtain ⟨c1, c2⟩ := call_obs (mixP RP RPL k) E (setOC z k u) k h.r h.deliver h.next h.c h.st h.ss h.j h.o
            u.1 sF hal
          obtain ⟨d1, d2⟩ := call_obs (mixP RP RPL (k+1)) E (setOC z k (φ u)) k h.r h.deliver h.next h.c h.st h.ss
            h.j h.o (φ u).1 sF hal
          rw [c1, c2, d1, d2]
          have ew1 : simPhaseCall (mixP RP RPL k) k h.c h.r ((mixP RP RPL k).base.publicOf (setOC z k u).family h.c h.r)
              h.ss ((setOC z k u).simSamplerCoins k) ((setOC z k u).simCodeCoins k) =
              simPhaseCall RP k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss u.2.1 u.2.2 := by
            obtain ⟨a1, a2⟩ := mix_ge RP RPL k k (Nat.lt_irrefl k)
            rw [simPhase_congr _ _ k a1 a2, (setOC_coins z k u).1, (setOC_coins z k u).2]
            all_goals rfl
          have ew2 : simPhaseCall (mixP RP RPL (k+1)) k h.c h.r ((mixP RP RPL (k+1)).base.publicOf
              (setOC z k (φ u)).family h.c h.r) h.ss ((setOC z k (φ u)).simSamplerCoins k)
              ((setOC z k (φ u)).simCodeCoins k) =
              simPhaseCall RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss (φ u).2.1 (φ u).2.2 := by
            obtain ⟨a1, a2⟩ := mix_lt RP RPL (k+1) k (Nat.lt_succ_self k)
            rw [simPhase_congr _ _ k a1 a2, (setOC_coins z k (φ u)).1, (setOC_coins z k (φ u)).2]
            all_goals rfl
          rw [ew1, ew2]
          obtain ⟨er, ev⟩ := hc'
          rw [← er, suffix_mix RP RPL E k z u (φ u)]
          exact view_tail _ u.1 (φ u).1 _ _ ev _ _ test
        constructor
        · rw [m2]
          exact le_trans (mass_diff_le (jlaw k) (fun u => K u = (Sum.inr h, sF)) T1 (fun u => T2 (φ u))
            (fun u => ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u))
            (fun u hu hc => core u hu hc)) hb'
        · rw [m2]
          exact le_trans (mass_diff_le (jlaw k) (fun u => K u = (Sum.inr h, sF)) (fun u => T2 (φ u)) T1
            (fun u => ¬ SwapClose RP RPL k h.c h.r (RP.base.publicOf z.family h.c h.r) h.ss sF u (φ u))
            (fun u hu hc => (core u hu hc).symm)) hb'
      · -- refused: both hybrids run the same trace
        apply same
        intro u hu
        obtain ⟨h1, h2⟩ := hK u hu
        simp only [F, Tp] at h1 h2
        show test _ ↔ test _
        rw [o1 u, o2 u, h1, h2]
        have hal1 : ¬ (@decide ((mixP RP RPL k).base.allowed h.c h.r)
            ((mixP RP RPL k).base.allowedDecidable h.c h.r) = true) := hal
        have hal2 : ¬ (@decide ((mixP RP RPL (k+1)).base.allowed h.c h.r)
            ((mixP RP RPL (k+1)).base.allowedDecidable h.c h.r) = true) := hal
        have e : cont (mixP RP RPL k) E (setOC z k u) k (.inr h) =
            cont (mixP RP RPL (k+1)) E (setOC z k u) k (.inr h) := by
          simp only [cont, pscheduled, pcheckedCall, if_neg hal1, if_neg hal2, PTrace.bind]
          rw [suffix_mix RP RPL E k z u u]
          all_goals rfl
        rw [e]
  -- sum the fibres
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
theorem swap_transport (n : Nat) (jlaw : Nat → Law (CallDraw Q A Seed)) (delta : ℚ) (hd : 0 ≤ delta)
    (hS : SimSwapCloseBelow RP RPL n jlaw delta) (law : Law (Draw Secrets Q A Seed)) (hR : SwapResample law jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (test : Bool × List (Seen Public Request Publication Q A Ctx) → Prop) :
    distributionDistance (law.mass (fun d => test (pobservation (pexecution RP E .simulated ctx C d))))
      (law.mass (fun d => test (pobservation (pexecution RPL E .simulated ctx C d)))) ≤ n * delta := by
  have chain := distance_chain
    (fun i => law.mass (fun d => test (pobservation (pexecution (mixP RP RPL i) E .simulated ctx C d))))
    (fun _ => delta) n (fun i hi => hybrid_step RP RPL E ctx n jlaw delta hd hS law hR C test i hi)
  rw [sumCalls_const] at chain
  simp only [exec_mix_zero RP RPL E ctx C, exec_mix_n RP RPL E ctx hS.1 n C hC] at chain
  exact chain

/-- T2 corollary: the privacy lane's transport for `RP` gives the transport for
`RPL`, with `n * delta` added. -/
theorem transport_swap (n : Nat) (jlaw : Nat → Law (CallDraw Q A Seed)) (delta : ℚ) (hd : 0 ≤ delta)
    (hS : SimSwapCloseBelow RP RPL n jlaw delta) (law : Law (Draw Secrets Q A Seed)) (hR : SwapResample law jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C) (eps0 : ℚ)
    (hT : VisibleTransportFor RP E ctx law C eps0) :
    VisibleTransportFor RPL E ctx law C (eps0 + n * delta) := by
  intro test
  have h1 := hT test
  have h2 := swap_transport RP RPL E ctx n jlaw delta hd hS law hR C hC test
  rw [hS.1]
  exact le_trans (distance_triangle _ _ _) (add_le_add h1 h2)

#check @SimSwapCloseBelow
#check @hybrid_step
#check @swap_transport
#check @transport_swap
#print axioms hybrid_step
#print axioms swap_transport
#print axioms transport_swap
end AspisRR.BlitzB3fix.Swap
