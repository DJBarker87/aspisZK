import AspisRRBlitzB3fixSwap
import AspisRRBlitzGlueLaw
import AspisRRBlitzEventFamilyCoverage

/-! F2 + F4 swap repair:
- `SimSwapCloseBelowR`: one-call swap closeness with loss `(s.reads.length * epsRead + delta0) * mass G`,
  linear in the prior read-history length (eliminating the unbounded-read obstruction F2).
- `CoinResampleBelow` / `SwapResampleBelow`: resampling restricted to call ordinals `< n` (F4).
- `family_swap_transport_R`: derives `FamilySimSwapFor` directly from `SimSwapCloseBelowR`,
  eliminating the redundant `hFamilySwap` premise in contract forms (F4). -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixB.Swap
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealSimSplit
  AspisRR.RealCoupling AspisRR.RealAssemble AspisRR.RealHidden AspisRR.RealSwap
  AspisRR.BlitzGlue AspisRR.BlitzEvent

section Resampling
variable {Secrets Q A Seed : Type}

/-- F4 repair: coin resampling restricted to call ordinals `< n`. -/
def CoinResampleBelow (law : HonestCall.Law (Draw Secrets Q A Seed)) (n : Nat)
    (slaw : Nat → HonestCall.Law (Seed × Seed)) : Prop :=
  ∀ (k : Nat), k < n → ∀ (ev : Draw Secrets Q A Seed → Prop),
    law.mass ev = (law.weights.map fun z => z.2 * (slaw k).mass (fun σ => ev (setCoins z.1 k σ))).sum

/-- Joint (oracle, call-k coins) resampling restricted to call ordinals `< n`. -/
def SwapResampleBelow (law : HonestCall.Law (Draw Secrets Q A Seed)) (n : Nat)
    (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed)) : Prop :=
  ∀ (k : Nat), k < n → ∀ (ev : Draw Secrets Q A Seed → Prop),
    law.mass ev = (law.weights.map fun z => z.2 * (jlaw k).mass (fun u => ev (setOC z.1 k u))).sum

theorem coinResampleBelow_of_coinResample (law : HonestCall.Law (Draw Secrets Q A Seed)) (n : Nat)
    (slaw : Nat → HonestCall.Law (Seed × Seed)) (hC : CoinResample law slaw) :
    CoinResampleBelow law n slaw :=
  fun k _ ev => hC k ev

theorem swapResampleBelow_of (law : HonestCall.Law (Draw Secrets Q A Seed)) (olaw : HonestCall.Law (Q → A))
    (n : Nat) (slaw : Nat → HonestCall.Law (Seed × Seed))
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law n slaw) :
    SwapResampleBelow law n (fun k => pairLaw olaw (slaw k)) := by
  intro k hk ev
  have hc (H : Q → A) :
      ws law.weights (fun d => ind (ev { d with oracle := H })) =
        ws law.weights (fun d => ws (slaw k).weights (fun σ => ind (ev (setOC d k (H, σ))))) := by
    simpa only [mass_ws, ws, setCoins, setOC] using hC k hk (fun d => ev { d with oracle := H })
  change law.mass ev = ws law.weights (fun d => (pairLaw olaw (slaw k)).mass (fun u => ev (setOC d k u)))
  rw [hI ev]
  change ws law.weights (fun d => olaw.mass (fun H => ev { d with oracle := H })) = _
  simp only [mass_ws, pairLaw, ws_pair]
  rw [ws_swap law.weights olaw.weights]
  calc
    _ = ws olaw.weights (fun H => ws law.weights (fun d => ws (slaw k).weights
          (fun σ => ind (ev (setOC d k (H, σ)))))) := congrArg (ws olaw.weights) (funext hc)
    _ = _ := (ws_swap law.weights olaw.weights _).symm

end Resampling

section ReadBoundedSwap
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- F2 repair: one-call swap closeness for `i < n` with bad mass bounded linearly in the
prior read-history length `s.reads.length`: at most `(s.reads.length * epsRead + delta0) * mass G`. -/
def SimSwapCloseBelowR
    (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (n : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed)) (epsRead delta0 : ℚ) : Prop :=
  RPL.base = RP.base ∧
  ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (s : OracleState Q A),
    ∃ φ : CallDraw Q A Seed → CallDraw Q A Seed,
      (∀ u q o, (q, o) ∈ s.reads → (φ u).1 q = u.1 q) ∧
      (∀ ev : CallDraw Q A Seed → Prop, (jlaw i).mass (fun u => ev (φ u)) = (jlaw i).mass ev) ∧
      ∀ G : CallDraw Q A Seed → Prop, ReadDetermined s G →
        (jlaw i).mass (fun u => G u ∧ ¬ SwapClose RP RPL i c r x ss s u (φ u)) ≤
          ((s.reads.length : ℚ) * epsRead + delta0) * (jlaw i).mass G

private theorem entries_append_local
    (j1 j2 : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    entries (j1 ++ j2) = entries j1 ++ entries j2 := by
  induction j1 with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl e => simp [entries, ih]
    | inr a => simp [entries, ih]

private theorem entries_map_inr_local (xs : List (Aux Q A)) :
    entries (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (xs.map Sum.inr) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [entries, ih]

private theorem install_reads_eq (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    (install owner p s).1.reads = s.reads := by
  induction p generalizing s with
  | nil => rfl
  | cons qa rest ih =>
    simp only [install]
    cases classify s qa.1 <;> exact ih _

private theorem readsFrom_append_local
    (l1 l2 : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) (p : Origin → Bool) :
    readsFrom (l1 ++ l2) p = readsFrom l1 p + readsFrom l2 p := by
  simp [readsFrom, List.filter_append, List.length_append]

/-- Every `.read` step of `PTrace.runFrom` appends one entry to `s.reads` and one
`.read` entry to `entries journal`; `.mark` and `.program` preserve `s.reads`. -/
theorem runFrom_reads_length {R : Type} (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s : OracleState Q A,
      (T.runFrom H s).final.reads.length =
        s.reads.length + readsFrom (entries (T.runFrom H s).journal) (fun _ => true) := by
  induction T with
  | done r =>
    intro s
    simp [PTrace.runFrom, entries, readsFrom]
  | read o q next ih =>
    intro s
    have hih := ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
    dsimp only [PTrace.runFrom]
    cases hfp : findPatch s.patches q with
    | none =>
      simp only [entries, List.nil_append, readsFrom, List.filter_cons, ite_true, List.length_cons] at hih ⊢
      omega
    | some p =>
      simp only [entries, List.cons_append, List.nil_append, readsFrom, List.filter_cons, ite_true, List.length_cons] at hih ⊢
      omega
  | mark e next ih =>
    intro s
    have hih := ih s
    simp only [PTrace.runFrom, entries, readsFrom, List.filter_cons]
    exact hih
  | program owner p next ih =>
    intro s
    have hih := ih (install owner p s).1
    rw [install_reads_eq] at hih
    simp only [PTrace.runFrom, entries_append_local, entries_map_inr_local, List.nil_append]
    exact hih

/-- Every `Origin` falls in caller (`requester`/`ownProver`), simulator side, or verifier. -/
theorem readsFrom_all_le_split
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) :
    readsFrom log (fun _ => true) ≤
      readsFrom log (fun | .requester | .ownProver _ => true | _ => false) +
      readsFrom log simSide +
      readsFrom log verOrigin := by
  induction log with
  | nil => simp [readsFrom]
  | cons e rest ih =>
    cases e with
    | event ev =>
      simp only [readsFrom, List.filter_cons] at ih ⊢
      exact ih
    | read o q a =>
      cases o with
      | requester => simp [readsFrom, simSide, verOrigin] at ih ⊢; omega
      | sampler _ => simp [readsFrom, simSide, verOrigin] at ih ⊢; omega
      | code _ => simp [readsFrom, simSide, verOrigin] at ih ⊢; omega
      | simulator _ _ => simp [readsFrom, simSide, verOrigin] at ih ⊢; omega
      | ownProver _ => simp [readsFrom, simSide, verOrigin] at ih ⊢; omega
      | verifier _ => simp [readsFrom, simSide, verOrigin] at ih ⊢; omega

/-- The prefix before call `k` of `mixP RP RPL k` only invokes calls `< k`, where `mixP`
runs `RPL`, and does not depend on `d.oracle`. -/
theorem pre_mix_eq_RPL
    (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hb : RPL.base = RP.base)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (z : Draw Secrets Q A Seed) (H : Q → A) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, i ≤ k →
      pre (mixP RP RPL k) E z k C c st ss i j o =
        pre RPL E { z with oracle := H } k C c st ss i j o := by
  obtain ⟨b1, sp1, e1⟩ := RP
  obtain ⟨b2, sp2, e2⟩ := RPL
  simp only at hb
  subst hb
  induction C with
  | stop b => intro c st ss i j o _; rfl
  | ask q next ih =>
    intro c st ss i j o hi
    simp only [pre]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _ hi
  | call r deliver next ih =>
    intro c st ss i j o hi
    by_cases hik : i = k
    · simp only [pre, if_pos hik]
    · have hilt : i < k := Nat.lt_of_le_of_ne hi hik
      simp only [pre, if_neg hik, pcheckedCall, simPhaseCall, mixP, if_pos hilt]
      congr 1
      funext w
      congr 1
      exact ih (if deliver then some w.1 else none) c w.2.1 w.2.2 (i + 1) j o (by omega)
  | prove x w next ih =>
    intro c st ss i j o hi
    simp only [pre]
    congr 1
    funext w'
    rw [ih w'.1 c w'.2.1 w'.2.2 i j (o + 1) hi]
  | submit code next ih =>
    intro c st ss i j o hi
    simp only [pre]
    congr 1
    funext w'
    congr 1
    funext v
    rw [ih v.1 c v.2.1 v.2.2 i (j + 1) o hi]
  | advance proposed next ih =>
    intro c st ss i j o hi
    simp only [pre]
    rw [ih (E.contextStep c proposed) st ss i j o hi]

/-- At any call boundary `k`, the read-history length of `pre (mixP RP RPL k)` on oracle `u.1`
is bounded by the total reads of `simJournal RPL` on `{ z with oracle := u.1 }`. -/
theorem prefix_reads_le_simJournal
    (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (hb : RPL.base = RP.base)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (z : Draw Secrets Q A Seed) (H : Q → A) (k : Nat) :
    ((pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0).runFrom H
      OracleState.empty).final.reads.length ≤
      readsFrom (entries (simJournal RPL E ctx C { z with oracle := H })) (fun _ => true) := by
  have hpre :
      pre (mixP RP RPL k) E z k C ctx RP.base.initial RP.base.simInitial 0 0 0 =
        pre RPL E { z with oracle := H } k C ctx RPL.base.initial RPL.base.simInitial 0 0 0 := by
    rw [hb]
    exact pre_mix_eq_RPL RP RPL hb E z H k C ctx RP.base.initial RP.base.simInitial 0 0 0 (Nat.zero_le k)
  rw [hpre]
  have hlen := runFrom_reads_length H
    (pre RPL E { z with oracle := H } k C ctx RPL.base.initial RPL.base.simInitial 0 0 0)
    OracleState.empty
  rw [hlen]
  change 0 + _ ≤ _
  rw [Nat.zero_add]
  have hsplit := exec_split RPL E ctx C { z with oracle := H } k
  have hj : simJournal RPL E ctx C { z with oracle := H } =
      ((pre RPL E { z with oracle := H } k C ctx RPL.base.initial RPL.base.simInitial 0 0 0).runFrom H
        OracleState.empty).journal ++
      ((cont RPL E { z with oracle := H } k
        ((pre RPL E { z with oracle := H } k C ctx RPL.base.initial RPL.base.simInitial 0 0 0).runFrom H
          OracleState.empty).result).runFrom H
        ((pre RPL E { z with oracle := H } k C ctx RPL.base.initial RPL.base.simInitial 0 0 0).runFrom H
          OracleState.empty).final).journal := by
    unfold simJournal
    exact congrArg PRun.journal hsplit
  rw [hj, entries_append_local, readsFrom_append_local]
  exact Nat.le_add_right _ _

variable (RP RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)

/-- Family-parameterized hybrid step under `SimSwapCloseBelowR` and `SwapResampleBelow`,
discharging `sF.reads.length ≤ Qmax` from the `RPL` total-read bound `hQ`. -/
theorem family_hybrid_step_R (n Qmax : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowR RP RPL n jlaw epsRead delta0)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (test : Secrets → Bool × List (Seen Public Request Publication Q A Ctx) → Prop)
    (k : Nat) (hk : k < n) :
    distributionDistance
      (law.mass (fun d => test d.family (pobservation (pexecution (mixP RP RPL k) E .simulated ctx C d))))
      (law.mass (fun d => test d.family (pobservation (pexecution (mixP RP RPL (k + 1)) E .simulated ctx C d)))) ≤
      (Qmax : ℚ) * epsRead + delta0 := by
  classical
  let delta : ℚ := (Qmax : ℚ) * epsRead + delta0
  have hd : 0 ≤ delta := add_nonneg (mul_nonneg (Nat.cast_nonneg Qmax) heps) hd0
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
          have hsF_le : sF.reads.length ≤ Qmax := by
            have hf0 := (hK u0 hu0).2
            rw [← hf0]
            exact le_trans (prefix_reads_le_simJournal RP RPL hS.1 E ctx C z u0.1 k) (hQ z hz u0.1)
          have hdelta_le : (sF.reads.length : ℚ) * epsRead + delta0 ≤ delta := by
            have h1 : (sF.reads.length : ℚ) ≤ (Qmax : ℚ) := Nat.cast_le.mpr hsF_le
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

/-- Telescoping family-parameterized swap bound: `n * (Qmax * epsRead + delta0)`. -/
theorem family_swap_dist_R (n Qmax : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowR RP RPL n jlaw epsRead delta0)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (test : Secrets → Bool × List (Seen Public Request Publication Q A Ctx) → Prop) :
    distributionDistance
      (law.mass (fun d => test d.family (pobservation (pexecution RP E .simulated ctx C d))))
      (law.mass (fun d => test d.family (pobservation (pexecution RPL E .simulated ctx C d)))) ≤
      n * ((Qmax : ℚ) * epsRead + delta0) := by
  have chain := distance_chain
    (fun i => law.mass (fun d => test d.family (pobservation (pexecution (mixP RP RPL i) E .simulated ctx C d))))
    (fun _ => (Qmax : ℚ) * epsRead + delta0) n
    (fun i hi => family_hybrid_step_R RP RPL E ctx n Qmax jlaw epsRead delta0 heps hd0 hS law hR C hQ test i hi)
  rw [sumCalls_const] at chain
  simp only [exec_mix_zero RP RPL E ctx C, exec_mix_n RP RPL E ctx hS.1 n C hC] at chain
  exact chain

/-- F4 repair: derives `FamilySimSwapFor` directly from `SimSwapCloseBelowR` (no separate
`hFamilySwap` assumption needed in contract forms). -/
theorem family_sim_swap_of_R (n Qmax : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowR RP RPL n jlaw epsRead delta0)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax) :
    FamilySimSwapFor RP RPL E ctx law C (n * ((Qmax : ℚ) * epsRead + delta0)) := by
  intro test
  have hd := family_swap_dist_R RP RPL E ctx n Qmax jlaw epsRead delta0 heps hd0 hS law hR C hC hQ test
  have h1 : law.mass (fun d => test d.family (pobservation (pexecution RP E .simulated ctx C d))) -
      law.mass (fun d => test d.family (pobservation (pexecution RPL E .simulated ctx C d))) ≤
        n * ((Qmax : ℚ) * epsRead + delta0) := le_trans (le_max_left _ _) hd
  linarith

/-- Family visible transport through `SimSwapCloseBelowR`. -/
theorem family_transport_swap_R (n Qmax : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowR RP RPL n jlaw epsRead delta0)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (eps0 : ℚ) (hT : FamilyVisibleTransportFor RP E ctx law C eps0) :
    FamilyVisibleTransportFor RPL E ctx law C (eps0 + n * ((Qmax : ℚ) * epsRead + delta0)) :=
  family_transport_swap RP RPL E ctx law C eps0 (n * ((Qmax : ℚ) * epsRead + delta0))
    hS.1 hT (family_sim_swap_of_R RP RPL E ctx n Qmax jlaw epsRead delta0 heps hd0 hS law hR C hC hQ)

/-- Plain (non-family) visible transport through `SimSwapCloseBelowR`. -/
theorem transport_swap_R (n Qmax : Nat) (jlaw : Nat → HonestCall.Law (CallDraw Q A Seed))
    (epsRead delta0 : ℚ) (heps : 0 ≤ epsRead) (hd0 : 0 ≤ delta0)
    (hS : SimSwapCloseBelowR RP RPL n jlaw epsRead delta0)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (hR : SwapResampleBelow law n jlaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (hC : CallsBelow n C)
    (hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Q → A,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Qmax)
    (eps0 : ℚ) (hT : VisibleTransportFor RP E ctx law C eps0) :
    VisibleTransportFor RPL E ctx law C (eps0 + n * ((Qmax : ℚ) * epsRead + delta0)) := by
  intro test
  have h1 := hT test
  have h2 := family_swap_dist_R RP RPL E ctx n Qmax jlaw epsRead delta0 heps hd0 hS law hR C hC hQ
    (fun _ obs => test obs)
  rw [hS.1]
  exact le_trans (distance_triangle _ _ _) (add_le_add h1 h2)

end ReadBoundedSwap

#check @SimSwapCloseBelowR
#check @CoinResampleBelow
#check @SwapResampleBelow
#check @family_hybrid_step_R
#check @family_sim_swap_of_R
#check @family_transport_swap_R
#check @transport_swap_R
#print axioms family_hybrid_step_R
#print axioms family_sim_swap_of_R
#print axioms family_transport_swap_R
#print axioms transport_swap_R
end AspisRR.FixB.Swap
end
