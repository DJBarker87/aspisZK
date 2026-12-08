import Fix31LivePerCall
import PvFinalBridge

/-!
# Fix31LiveCampaign — Adaptive Availability-Tracking Campaign Masking & Non-Zero Tape Conditioning

Lifts `Fix31LivePerCall.oneCall_live_step_general` to full adaptive campaigns WITHOUT needing
static call-index permutations (`livePerm` / `permDraw`):

1. `maskCampaign allowedB rngCap aC ioOk ioNext C i u`:
   Transforms an adaptive campaign `C` into a wrapped campaign of identical `CBounded` budget
   (`maskCampaign_cbounded`) that issues every `.call r del next` with `deliver = true`,
   truncates the reply via `truncateReply (min rC sC)`, updates the secret-independent
   availability state `u ↦ nextAvailState ioNext rC sC rep u` (leaving `u` unchanged on
   disallowed requests), and delivers `(if del then some visRep else none)` to `next`.
2. `maskObs allowedB rngCap aC ioOk ioNext C i u obs`:
   Pure, witness-independent observation transformer matching `maskCampaign` in lockstep.
3. `campaignLoopGen_eq_maskObs_of_inv`:
   Generic lockstep simulation equating `campaignLoopGen ... callS ... C` with
   `maskObs ... C (campaignLoopGen ... callM ... (maskCampaign ... C))`.
4. `NonZeroTape0Aux` & `randAuxLaw_not_nonZeroTape0Aux_le`:
   Proves that under `randAuxLaw P n p ownLaw`, the probability that any of the `8 * n`
   attempts has a zero first private tape slot is at most `16 * n / 2^256`.
5. `emittedQuickCampaignObsStore_eq_maskObs_of_fresh_nonzero`:
   Equates `emittedQuickCampaignObsStore` (arbitrary `WalletStoreContractLive`, arbitrary
   per-call mid-retry `rngCap`, MED-2 `dupAbort`) with `maskObs ... (pobservation (pexecution RPq env .real () C_mask d))`
   on every draw satisfying `KeysFresh (insert zeroState (seen s0)) K ∧ NonZeroTape0Aux n p aux`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

noncomputable section
namespace PTOP.R2L.Fix31Live

open scoped BigOperators
open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PTOP.T1AssemblyPivot (indicator)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall HonestCall.Rev2 V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3
open PTOP.R2L.FixStore PTOP.R2L.FixKeys
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open AnyPayList PvFinal

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic Compile.publicTemplate CompileB.sourceTerminal
  compactProofVecOfPublication PVSim.Prelude.reserve PTOP.R2L.Repair.modelNonceStore
  PTOP.R2L.FixStore.honestCallStore21 PTOP.R2L.FixStore.emittedRetryReplyAndStoreGen
  PVSim.Causal.honestCallGuarded21

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. `maskCampaign` and `maskObs` -/

/-- Pure, witness-independent campaign wrapper that tracks the store's secret-independent
availability state `u : U` across calls, truncates each allowed call's reply to attempts
`< min (min (rngCap i) aC) (storeCapFrom ioOk ioNext 8 u)`, and feeds the truncated reply
back to `C`. Preserves call indices (no `permDraw`) and preserves `CBounded`. -/
def maskCampaign {Public Witness Request Q A Ctx U : Type}
    (allowedB : Request → Bool)
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : U → Bool) (ioNext : U → U) :
    Campaign Public Witness Request Wire Q A Ctx → Nat → U →
    Campaign Public Witness Request Wire Q A Ctx
  | .stop b, _, _ => .stop b
  | .ask q next, i, u => .ask q (fun a => maskCampaign allowedB rngCap aC ioOk ioNext (next a) i u)
  | .advance proposed next, i, u =>
      .advance proposed (maskCampaign allowedB rngCap aC ioOk ioNext next i u)
  | .prove x w next, i, u =>
      .prove x w (fun y => maskCampaign allowedB rngCap aC ioOk ioNext (next y) i u)
  | .submit cprog next, i, u =>
      .submit cprog (fun v => maskCampaign allowedB rngCap aC ioOk ioNext (next v) i u)
  | .call r deliver next, i, u =>
      .call r true (fun optRep =>
        let rep : Reply Wire := match optRep with | some rep => rep | none => none
        let rC := min (rngCap i) aC
        let sC := storeCapFrom ioOk ioNext 8 u
        let visRep : Reply Wire := if allowedB r then truncateReply (min rC sC) rep else none
        let u' : U := if allowedB r then nextAvailState ioNext rC sC rep u else u
        maskCampaign allowedB rngCap aC ioOk ioNext
          (next (if deliver then some visRep else none)) (i + 1) u')

/-- `maskCampaign` preserves `ManySpend.CampaignBound.CBounded` with identical budgets `(r, s, c, p)`. -/
theorem maskCampaign_cbounded {Public Witness Request Q A Ctx U : Type}
    (allowedB : Request → Bool)
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : U → Bool) (ioNext : U → U)
    (C : Campaign Public Witness Request Wire Q A Ctx) :
    ∀ i u r s c p, ManySpend.CampaignBound.CBounded C r s c p →
      ManySpend.CampaignBound.CBounded (maskCampaign allowedB rngCap aC ioOk ioNext C i u) r s c p := by
  induction C with
  | stop b => intros; simp only [maskCampaign, ManySpend.CampaignBound.CBounded]
  | ask q next ih =>
    intro i u r s c p h
    simp only [maskCampaign, ManySpend.CampaignBound.CBounded] at h ⊢
    exact ⟨h.1, fun a => ih a i u (r - 1) s c p (h.2 a)⟩
  | advance x next ih =>
    intro i u r s c p h
    simp only [maskCampaign, ManySpend.CampaignBound.CBounded] at h ⊢
    exact ih i u r s c p h
  | prove x w next ih =>
    intro i u r s c p h
    simp only [maskCampaign, ManySpend.CampaignBound.CBounded] at h ⊢
    exact ⟨h.1, fun y => ih y i u r s c (p - 1) (h.2 y)⟩
  | submit code next ih =>
    intro i u r s c p h
    simp only [maskCampaign, ManySpend.CampaignBound.CBounded] at h ⊢
    obtain ⟨hs1, k, hk, hq, hn⟩ := h
    exact ⟨hs1, k, hk, hq, fun v => ih v i u (r - k) (s - 1) c p (hn v)⟩
  | call req del next ih =>
    intro i u r s c p h
    simp only [maskCampaign, ManySpend.CampaignBound.CBounded] at h ⊢
    refine ⟨h.1, fun optRep => ?_⟩
    exact ih _ (i + 1) _ r s (c - 1) p (h.2 _)

/-- Pure, witness-independent observation post-processor paired with `maskCampaign`:
walks `C`, call index `i`, and availability state `u` in lockstep with `maskCampaign`,
replaces each allowed call's `.reply rep` by `.reply (truncateReply cap rep)` (or removes
the `.reply` event when `deliver = false`), and advances `u`. -/
def maskObs {Public Witness Request Q A Ctx U : Type}
    (allowedB : Request → Bool)
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : U → Bool) (ioNext : U → U) :
    Campaign Public Witness Request Wire Q A Ctx → Nat → U →
    Bool × List (Seen Public Request Wire Q A Ctx) →
    Bool × List (Seen Public Request Wire Q A Ctx)
  | .stop b, _, _, _ => (b, [])
  | .ask q next, i, u, (b, .answer _ a :: rest) =>
      let tail := maskObs allowedB rngCap aC ioOk ioNext (next a) i u (b, rest)
      (tail.1, .answer q a :: tail.2)
  | .ask _ _, _, _, obs => obs
  | .call r deliver next, i, u, (b, .called _ :: .reply rep :: rest) =>
      let rC := min (rngCap i) aC
      let sC := storeCapFrom ioOk ioNext 8 u
      let visRep : Reply Wire := if allowedB r then truncateReply (min rC sC) rep else none
      let u' : U := if allowedB r then nextAvailState ioNext rC sC rep u else u
      let tail := maskObs allowedB rngCap aC ioOk ioNext
        (next (if deliver then some visRep else none)) (i + 1) u' (b, rest)
      (tail.1, .called r :: (if deliver then [.reply visRep] else []) ++ tail.2)
  | .call _ _ _, _, _, obs => obs
  | .prove x _ next, i, u, (b, evs) =>
      match splitAtProved evs with
      | (ans, some (_, y, rest)) =>
          let tail := maskObs allowedB rngCap aC ioOk ioNext (next y) i u (b, rest)
          (tail.1, ans ++ .proved x y :: tail.2)
      | _ => (b, evs)
  | .submit _ next, i, u, (b, evs) =>
      match splitAtVerdict evs with
      | (ans, some (pub, v, rest)) =>
          let tail := maskObs allowedB rngCap aC ioOk ioNext (next v) i u (b, rest)
          (tail.1, ans ++ .verdict pub v :: tail.2)
      | _ => (b, evs)
  | .advance _ next, i, u, (b, .context c' :: rest) =>
      let tail := maskObs allowedB rngCap aC ioOk ioNext next i u (b, rest)
      (tail.1, .context c' :: tail.2)
  | .advance _ _, _, _, obs => obs

/-! ## 2. Generic Lockstep Campaign Simulation (`campaignLoopGen_eq_maskObs_of_inv`) -/

private theorem runProgObsGen_true_answers {Public Request Publication Q A Ctx R : Type}
    (H : Q → A) :
    ∀ (p : HonestCall.Program Q A R),
      ∀ e ∈ (runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) H true p).2, ∃ q a, e = .answer q a
  | .done _, _, he => nomatch he
  | .ask q next, e, he => by
    simp only [runProgObsGen, ↓reduceIte, List.mem_cons] at he
    rcases he with rfl | hrest
    · exact ⟨q, H q, rfl⟩
    · exact runProgObsGen_true_answers H (next (H q)) e hrest

private theorem runProgObsGen_false_nil {Public Request Publication Q A Ctx R : Type}
    (H : Q → A) :
    ∀ (p : HonestCall.Program Q A R),
      (runProgObsGen (Public := Public) (Request := Request) (Publication := Publication)
        (Ctx := Ctx) H false p).2 = []
  | .done _ => rfl
  | .ask q next => by
    simp only [runProgObsGen, Bool.false_eq_true, ↓reduceIte]
    exact runProgObsGen_false_nil H (next (H q))

/-- Generic lockstep simulation equating `campaignLoopGen ... callS ... C` with
`maskObs ... (campaignLoopGen ... callM ... (maskCampaign ... C))` (NO `permDraw`). -/
theorem campaignLoopGen_eq_maskObs_of_inv
    {Secrets Public Witness Request Q A Ctx S M U Seed : Type}
    (publicOf : Secrets → Ctx → Request → Public)
    (allowed : Ctx → Request → Prop)
    (allowedB : Request → Bool)
    (hallowed : ∀ c r, allowed c r ↔ allowedB r = true)
    (relation : Public → Witness → Prop)
    (callS : Nat → Ctx → Request → Public → (Q → A) → Seed → S → Reply Wire × S)
    (callM : Nat → Ctx → Request → Public → (Q → A) → Seed → M → Reply Wire × M)
    (availState : S → U)
    (rngCap : Nat → Nat) (aC : Nat)
    (ioOk : U → Bool) (ioNext : U → U) (n : Nat)
    (Inv : Nat → S → M → Prop)
    (env : Environment Public Witness Wire Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (hstep : ∀ (i : Nat), i < n → ∀ (c : Ctx) (r : Request) (st : S) (ms : M),
      allowed c r → Inv i st ms →
      let x := publicOf d.family c r
      let sc := d.samplerCoins i
      let zS := callS i c r x d.oracle sc st
      let zM := callM i c r x d.oracle sc ms
      let rC := min (rngCap i) aC
      let sC := storeCapFrom ioOk ioNext 8 (availState st)
      zS.1 = truncateReply (min rC sC) zM.1 ∧
      availState zS.2 = nextAvailState ioNext rC sC zM.1 (availState st) ∧
      Inv (i + 1) zS.2 zM.2)
    (hdisallowed : ∀ (i : Nat) (st : S) (ms : M), Inv i st ms → Inv (i + 1) st ms)
    (C : Campaign Public Witness Request Wire Q A Ctx) :
    ∀ (c : Ctx) (st : S) (ms : M) (i j o r s cRem p : Nat),
      i + cRem ≤ n →
      ManySpend.CampaignBound.CBounded C r s cRem p →
      Inv i st ms →
      campaignLoopGen publicOf allowed relation callS env d C c st i j o =
        maskObs allowedB rngCap aC ioOk ioNext C i (availState st)
          (campaignLoopGen publicOf allowed relation callM env d
            (maskCampaign allowedB rngCap aC ioOk ioNext C i (availState st)) c ms i j o) := by
  induction C with
  | stop b =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl
  | ask q next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    have hih := ih (d.oracle q) c st ms i j o (r - 1) s cRem p hic (hB.2 (d.oracle q)) hInv
    simp only [campaignLoopGen, maskCampaign, maskObs]
    rw [Prod.mk.eta, hih]
  | advance proposed next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    have hih := ih (env.contextStep c proposed) st ms i j o r s cRem p hic hB hInv
    simp only [campaignLoopGen, maskCampaign, maskObs]
    rw [Prod.mk.eta, hih]
  | prove x w next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    simp only [campaignLoopGen, maskCampaign]
    set prog := if @decide (relation x w) (Classical.propDecidable _) then
      env.ownProve c x w (d.ownCoins o) else .done none
    set z := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
      (Ctx := Ctx) d.oracle true prog
    have hih := ih z.1 c st ms i j (o + 1) r s cRem (p - 1) hic (hB.2 z.1) hInv
    simp only [maskObs]
    rw [splitAtProved_append_answers z.2 _ (runProgObsGen_true_answers d.oracle prog) x z.1]
    dsimp only
    rw [Prod.mk.eta, hih]
  | submit code next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    obtain ⟨_, k, _, _, hnext⟩ := hB
    simp only [campaignLoopGen, maskCampaign]
    set z := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
      (Ctx := Ctx) d.oracle true code
    set v := runProgObsGen (Public := Public) (Request := Request) (Publication := Wire)
      (Ctx := Ctx) d.oracle false (env.verify z.1)
    have hv_nil : v.2 = [] := runProgObsGen_false_nil d.oracle (env.verify z.1)
    have hih := ih v.1 c st ms i (j + 1) o (r - k) (s - 1) cRem p hic (hnext v.1) hInv
    simp only [hv_nil, List.append_nil, maskObs]
    rw [splitAtVerdict_append_answers z.2 _ (runProgObsGen_true_answers d.oracle code) z.1 v.1]
    dsimp only
    rw [Prod.mk.eta, hih]
  | call req del next ih =>
    intro c st ms i j o r s cRem p hic hB hInv
    simp only [ManySpend.CampaignBound.CBounded] at hB
    have hi : i < n := by omega
    have hic' : (i + 1) + (cRem - 1) ≤ n := by omega
    simp only [campaignLoopGen, maskCampaign]
    by_cases hall : allowed c req
    · have hdec : @decide (allowed c req) (Classical.propDecidable _) = true := decide_eq_true hall
      have hallB : allowedB req = true := (hallowed c req).mp hall
      simp only [hdec, ↓reduceIte, hallB]
      obtain ⟨hrep, hav', hInv'⟩ := hstep i hi c req st ms hall hInv
      have hih := ih
        (if del then some (truncateReply (min (min (rngCap i) aC) (storeCapFrom ioOk ioNext 8 (availState st)))
            (callM i c req (publicOf d.family c req) d.oracle (d.samplerCoins i) ms).1)
          else none)
        c (callS i c req (publicOf d.family c req) d.oracle (d.samplerCoins i) st).2
        (callM i c req (publicOf d.family c req) d.oracle (d.samplerCoins i) ms).2
        (i + 1) j o r s (cRem - 1) p hic' (hB.2 _) hInv'
      rw [hav'] at hih
      rw [hrep]
      simp only [List.cons_append, List.nil_append, maskObs, hallB, ↓reduceIte]
      rw [Prod.mk.eta, hih]
    · have hdec : @decide (allowed c req) (Classical.propDecidable _) = false := decide_eq_false hall
      have hallB : allowedB req = false := Bool.eq_false_iff.mpr (mt (hallowed c req).mpr hall)
      simp only [hdec, Bool.false_eq_true, ↓reduceIte, hallB]
      have hih := ih (if del then some none else none) c st ms
        (i + 1) j o r s (cRem - 1) p hic' (hB.2 _) (hdisallowed i st ms hInv)
      simp only [List.cons_append, List.nil_append, maskObs, hallB, Bool.false_eq_true, ↓reduceIte]
      rw [Prod.mk.eta, hih]

/-! ## 3. `NonZeroTape0Aux` Mass Bound Under `randAuxLaw` (`≤ 16 * n / 2^256`) -/

/-- Auxiliary private-tape good event: for all `i < n` and all `k < 8`, slot `0` of both
private entropy words (`root 0` and `saltSeed 0`) is nonzero. -/
def NonZeroTape0Aux {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} {P : Fin m → PublicProtocol pivot F E}
    (n p : Nat) (aux : (Fin p → PC50) × (Fin n → Multi.TableSeed P)) : Prop :=
  ∀ (i : Fin n) (k : Fin 8),
    nonzero ((coinsOf50 (aux.2 i).realCoins k).2 0).1 ∧
    nonzero ((coinsOf50 (aux.2 i).realCoins k).2 0).2

private theorem walletU_coord_zero_eq (cn : CoinCoord50) :
    (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      PTOP.Satisfier.wallet_product).mass (fun pc => pc cn = zeroState) =
      1 / (2 : ℚ) ^ 256 := by
  rw [mass_expectation]
  have hexp : expectation (PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      PTOP.Satisfier.wallet_product) (fun pc => indicator (pc cn = zeroState)) =
      ∑ pc : PC50, PTOP.Satisfier.walletMu pc * indicator (pc cn = zeroState) := by
    unfold PublicCampaign.walletLaw ofWeights expectation listExpect
    simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
  rw [hexp]
  have hmass : (∑ pc : PC50, PTOP.Satisfier.walletMu pc * indicator (pc cn = zeroState)) =
      PTOP.PrivacyGame.mass PTOP.Satisfier.walletMu
        (fun pc => (_root_.Equiv.refl PC50) pc cn = zeroState) := by
    unfold PTOP.PrivacyGame.mass indicator
    refine Finset.sum_congr rfl fun pc _ => ?_
    by_cases h : pc cn = zeroState <;> simp [h]
  rw [hmass, keysProduct_marginal55 (_root_.Equiv.refl PC50) nonceKey63
    PTOP.Satisfier.walletMu 190 PTOP.Satisfier.walletNu PTOP.Satisfier.wallet_product cn zeroState]
  simp only [PTOP.Satisfier.walletNu, PTOP.PrivacyGame.uniform,
    AspisV8R19.UniformStateFirstHit.state_card, Nat.cast_pow, Nat.cast_ofNat]
  norm_num

private theorem ind_mono' {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  unfold indicator; by_cases hp : P
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split <;> norm_num

private theorem ind_or_le' (P Q : Prop) : indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  unfold indicator; by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem ind_exists_fin_le' {m : Nat} (P : Fin m → Prop) :
    indicator (∃ i : Fin m, P i) ≤ ∑ i : Fin m, indicator (P i) := by
  by_cases h : ∃ i : Fin m, P i
  · obtain ⟨i0, hi0⟩ := h
    have h1 : indicator (∃ i : Fin m, P i) = 1 := if_pos ⟨i0, hi0⟩
    have h2 : indicator (P i0) = 1 := if_pos hi0
    rw [h1, ← h2]
    exact Finset.single_le_sum (f := fun i => indicator (P i))
      (fun i _ => by unfold indicator; split <;> norm_num) (Finset.mem_univ i0)
  · rw [show indicator (∃ i : Fin m, P i) = 0 from if_neg h]
    exact Finset.sum_nonneg (fun i _ => by unfold indicator; split <;> norm_num)

private theorem exp_mono' {T : Type} (L : Law T) {f g : T → ℚ} (h : ∀ t, f t ≤ g t) :
    expectation L f ≤ expectation L g := by
  unfold expectation listExpect
  have hcore : ∀ xs : List (T × ℚ), (∀ p ∈ xs, 0 ≤ p.2) →
      (xs.map fun z => z.2 * f z.1).sum ≤ (xs.map fun z => z.2 * g z.1).sum := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hnn
      simp only [List.map_cons, List.sum_cons]
      have hhd : hd.2 * f hd.1 ≤ hd.2 * g hd.1 :=
        mul_le_mul_of_nonneg_left (h hd.1) (hnn hd List.mem_cons_self)
      have htl := ih (fun p hp => hnn p (List.mem_cons_of_mem _ hp))
      linarith
  exact hcore L.weights L.nonnegative

private theorem exp_add' {T : Type} (L : Law T) (f g : T → ℚ) :
    expectation L (fun t => f t + g t) = expectation L f + expectation L g := by
  unfold expectation listExpect
  induction L.weights with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]
    ring

private theorem exp_sum' {T ι : Type} (L : Law T) (s : Finset ι) (f : ι → T → ℚ) :
    expectation L (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, expectation L (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold expectation listExpect
    induction L.weights with
    | nil => rfl
    | cons hd tl ih => simp [ih]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons ha]
    rw [exp_add', ih]

private theorem exp_const' {T : Type} (L : Law T) (c : ℚ) :
    expectation L (fun _ => c) = c := expectation_const L c

private theorem walletU_not_batchNonZero_le :
    let walletU := PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
      PTOP.Satisfier.wallet_product
    walletU.mass (fun pc => ¬ ∀ k : Fin 8,
      nonzero ((coinsOf50 pc k).2 0).1 ∧ nonzero ((coinsOf50 pc k).2 0).2) ≤
      16 / (2 : ℚ) ^ 256 := by
  intro walletU
  rw [mass_expectation]
  have hle : ∀ pc : PC50,
      indicator (¬ ∀ k : Fin 8, nonzero ((coinsOf50 pc k).2 0).1 ∧ nonzero ((coinsOf50 pc k).2 0).2) ≤
      ∑ k : Fin 8, (indicator (pc (k, .root 0) = zeroState) + indicator (pc (k, .saltSeed 0) = zeroState)) := by
    intro pc
    have h1 : indicator (¬ ∀ k : Fin 8, nonzero ((coinsOf50 pc k).2 0).1 ∧ nonzero ((coinsOf50 pc k).2 0).2) ≤
        indicator (∃ k : Fin 8, pc (k, .root 0) = zeroState ∨ pc (k, .saltSeed 0) = zeroState) := by
      apply ind_mono'
      intro hnot
      by_contra hno
      apply hnot
      intro k
      constructor
      · rw [nonzero_iff_ne_zeroState]
        intro hz
        exact hno ⟨k, Or.inl hz⟩
      · rw [nonzero_iff_ne_zeroState]
        intro hz
        exact hno ⟨k, Or.inr hz⟩
    exact h1.trans ((ind_exists_fin_le' _).trans (Finset.sum_le_sum fun k _ => ind_or_le' _ _))
  calc expectation walletU _
      ≤ expectation walletU (fun pc => ∑ k : Fin 8,
          (indicator (pc (k, .root 0) = zeroState) + indicator (pc (k, .saltSeed 0) = zeroState))) :=
        exp_mono' walletU hle
    _ = ∑ k : Fin 8, (expectation walletU (fun pc => indicator (pc (k, .root 0) = zeroState)) +
          expectation walletU (fun pc => indicator (pc (k, .saltSeed 0) = zeroState))) := by
        rw [exp_sum']
        refine Finset.sum_congr rfl fun k _ => exp_add' walletU _ _
    _ = ∑ _k : Fin 8, (1 / (2 : ℚ) ^ 256 + 1 / (2 : ℚ) ^ 256) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mass_expectation, ← mass_expectation, walletU_coord_zero_eq, walletU_coord_zero_eq]
    _ = 16 / (2 : ℚ) ^ 256 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

private theorem tableSeedLaw_realCoins_expect {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (wallet : Law PC50) (f : PC50 → ℚ) :
    expectation (Multi.tableSeedLaw P wallet) (fun sd => f sd.realCoins) = expectation wallet f :=
  expectation_tableSeedLaw_realCoins P wallet f

private theorem tapeLaw_exists_le {S : Type} (draw : Law S) (bad : S → Prop) :
    ∀ n : Nat,
      (tapeLaw draw n).mass (fun f : Fin n → S => ∃ i : Fin n, bad (f i)) ≤
        (n : ℚ) * draw.mass bad
  | 0 => by
    rw [mass_expectation, tapeLaw, expectation_point]
    simp only [IsEmpty.exists_iff, Nat.cast_zero, zero_mul]
    unfold indicator
    simp
  | n + 1 => by
    rw [mass_expectation, tapeLaw, expectation_bind]
    have hsplit : ∀ (hd : S) (tl : Fin n → S),
        indicator (∃ i : Fin (n + 1), bad (@Fin.cons n (fun _ => S) hd tl i)) ≤
        indicator (bad hd) + indicator (∃ j : Fin n, bad (tl j)) := by
      intro hd tl
      refine (ind_mono' ?_).trans (ind_or_le' _ _)
      rintro ⟨i, hi⟩
      refine Fin.cases ?_ ?_ i hi
      · intro h0; exact Or.inl h0
      · intro j hj; exact Or.inr ⟨j, hj⟩
    have hstep : ∀ hd : S,
        expectation (push (tapeLaw draw n) (fun tl => @Fin.cons n (fun _ => S) hd tl))
          (fun f => indicator (∃ i : Fin (n + 1), bad (f i))) ≤
        indicator (bad hd) + (tapeLaw draw n).mass (fun tl => ∃ j : Fin n, bad (tl j)) := by
      intro hd
      rw [expectation_push]
      refine (exp_mono' (tapeLaw draw n) (hsplit hd)).trans ?_
      rw [exp_add', exp_const', ← mass_expectation]
    calc expectation draw _
        ≤ expectation draw (fun hd => indicator (bad hd) +
            (tapeLaw draw n).mass (fun tl => ∃ j : Fin n, bad (tl j))) :=
          exp_mono' draw hstep
      _ = draw.mass bad + (tapeLaw draw n).mass (fun tl => ∃ j : Fin n, bad (tl j)) := by
          rw [exp_add', ← mass_expectation, exp_const']
      _ ≤ draw.mass bad + (n : ℚ) * draw.mass bad := by
          linarith [tapeLaw_exists_le draw bad n]
      _ = ((n + 1 : Nat) : ℚ) * draw.mass bad := by push_cast; ring

/-- Under `randAuxLaw P n p ownLaw`, the probability that `NonZeroTape0Aux n p aux` fails is
at most `16 * n / 2^256`. -/
theorem randAuxLaw_not_nonZeroTape0Aux_le {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (n p : Nat) (ownLaw : Law (Fin p → PC50)) :
    (randAuxLaw P n p ownLaw).mass (fun aux => ¬ NonZeroTape0Aux n p aux) ≤
      16 * (n : ℚ) / (2 : ℚ) ^ 256 := by
  let walletU := PublicCampaign.walletLaw PTOP.Satisfier.walletMu PTOP.Satisfier.walletNu
    PTOP.Satisfier.wallet_product
  let bad : Multi.TableSeed P → Prop := fun sd =>
    ¬ ∀ k : Fin 8, nonzero ((coinsOf50 sd.realCoins k).2 0).1 ∧
      nonzero ((coinsOf50 sd.realCoins k).2 0).2
  rw [mass_expectation, randAuxLaw, expectation_bind]
  have hinner : ∀ ownCoins : Fin p → PC50,
      expectation (push (tapeLaw (Multi.tableSeedLaw P walletU) n) (fun seeds => (ownCoins, seeds)))
        (fun aux => indicator (¬ NonZeroTape0Aux n p aux)) ≤
      (tapeLaw (Multi.tableSeedLaw P walletU) n).mass (fun seeds => ∃ i : Fin n, bad (seeds i)) := by
    intro ownCoins
    rw [expectation_push, mass_expectation]
    refine exp_mono' _ fun seeds => ind_mono' fun hnot => ?_
    by_contra hno
    apply hnot
    intro i k
    have hi : ¬ bad (seeds i) := fun hb => hno ⟨i, hb⟩
    exact Classical.byContradiction (fun hnk => hi (fun hall => hnk (hall k)))
  calc expectation ownLaw _
      ≤ expectation ownLaw (fun _ =>
          (tapeLaw (Multi.tableSeedLaw P walletU) n).mass (fun seeds => ∃ i : Fin n, bad (seeds i))) :=
        exp_mono' ownLaw hinner
    _ = (tapeLaw (Multi.tableSeedLaw P walletU) n).mass (fun seeds => ∃ i : Fin n, bad (seeds i)) :=
        exp_const' ownLaw _
    _ ≤ (n : ℚ) * (Multi.tableSeedLaw P walletU).mass bad :=
        tapeLaw_exists_le (Multi.tableSeedLaw P walletU) bad n
    _ = (n : ℚ) * walletU.mass (fun pc => ¬ ∀ k : Fin 8,
          nonzero ((coinsOf50 pc k).2 0).1 ∧ nonzero ((coinsOf50 pc k).2 0).2) := by
        rw [mass_expectation, mass_expectation]
        dsimp only [bad]
        congr 1
        exact tableSeedLaw_realCoins_expect P walletU
          (fun pc => indicator (¬ ∀ k : Fin 8, nonzero ((coinsOf50 pc k).2 0).1 ∧ nonzero ((coinsOf50 pc k).2 0).2))
    _ ≤ (n : ℚ) * (16 / (2 : ℚ) ^ 256) :=
        mul_le_mul_of_nonneg_left walletU_not_batchNonZero_le (Nat.cast_nonneg n)
    _ = 16 * (n : ℚ) / (2 : ℚ) ^ 256 := by ring

/-! ## 4. Main Emitted Campaign Equivalence Under `WalletStoreContractLive` + Mid-Retry `rngCap` -/

/-- From `KeysFresh (insert zeroState (seen s0)) K` and `NonZeroTape0Aux n p aux`, every call
`i < n` of `drawWithUpload` has `BatchNonZeroTape0` and the full draw has `CampaignFresh (seen s0)`. -/
theorem keysFresh_and_aux_imp_batchNonZero {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m n p : Nat} (P : Fin m → PublicProtocol pivot F E)
    (B : Finset State) (H : Bytes → State) (K : Fin n → Fin 8 → State)
    (aux : (Fin p → PC50) × (Fin n → Multi.TableSeed P))
    (outside : Bytes → State) (tailSeed : Multi.TableSeed P)
    (hkf : KeysFresh (insert zeroState B) K)
    (hnzAux : NonZeroTape0Aux n p aux) :
    let d := drawWithUpload P H K aux.2 (Own3.restOf P outside tailSeed aux.1)
    CampaignFresh B n d ∧
    ∀ i : Fin n, BatchNonZeroTape0 (d.samplerCoins i.val).realCoins := by
  intro d
  have hkfB : KeysFresh B K :=
    ⟨fun c k hm => hkf.1 c k (Finset.mem_insert_of_mem hm), hkf.2⟩
  refine ⟨keysFresh_imp_campaignFresh P B H K aux.2 (Own3.restOf P outside tailSeed aux.1) hkfB, ?_⟩
  intro i k
  have hsc : d.samplerCoins i.val = setSeedRealNonces (aux.2 i) (K i) := by
    simp only [d, drawWithUpload, MultiCampaign.seedAt, i.isLt, ↓reduceDIte]
  rw [hsc]
  have hpub : (publicCoins (setSeedRealNonces (aux.2 i) (K i)).realCoins k.val).1 = K i k := by
    simp [publicCoins, coinsOf50, setSeedRealNonces, setNonces, Nat.mod_eq_of_lt k.isLt]
  have hne0 : K i k ≠ zeroState := fun hz => hkf.1 i k (hz ▸ Finset.mem_insert_self _ _)
  have h1 : ((coinsOf50 (setSeedRealNonces (aux.2 i) (K i)).realCoins k).2 0).1 =
      ((coinsOf50 (aux.2 i).realCoins k).2 0).1 := rfl
  have h2 : ((coinsOf50 (setSeedRealNonces (aux.2 i) (K i)).realCoins k).2 0).2 =
      ((coinsOf50 (aux.2 i).realCoins k).2 0).2 := rfl
  rw [hpub, h1, h2]
  exact ⟨(nonzero_iff_ne_zeroState _).mpr hne0, (hnzAux i k).1, (hnzAux i k).2⟩

/-- **Main Campaign-Level Equivalence (`WalletStoreContractLive` + Mid-Retry `rngCap`)**:
Equates `emittedQuickCampaignObsStore` with `maskObs ... (pobservation (pexecution RPq env .real () C_mask d))`
on every fresh, non-zero-first-slot draw — with ZERO `hres_agree`, ZERO global `ioOk`,
ZERO `permDraw`, supporting BOTH arbitrary per-reservation store availability AND arbitrary
per-call mid-retry RNG failure `rngCap : Nat → Nat`. -/
theorem emittedQuickCampaignObsStore_eq_maskObs_of_fresh_nonzero
    {S U : Type}
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (entry : Nat → Fin (anyTable U').length)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide (compiledRows (anyTable U')) fallback entry mu nu epsChk)
    (rel : RelSpec (compiledRows (anyTable U')) entry)
    (A : Nat → Fin 16 → Bool)
    (hA' : ∀ c ∈ U', ∀ t, (c.effects.data t).available = A t)
    (tg : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : Wire → List Bytes)
    -- General per-reservation nonce store contract
    (s0 : S) (stStore : StateOnlyMaskNonceStore S)
    (seen : S → Finset State) (availState : S → U)
    (ioOk : U → Bool) (ioNext : U → U)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    -- Per-call mid-retry RNG availability schedule & MED-2 dupAbort
    (rngCap : Nat → Nat)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ i (k : Fin 8), k.val < rngCap i → avail i k = A k.val)
    (havFail : ∀ i (h : rngCap i < 8), avail i ⟨rngCap i, h⟩ 0 = false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    -- Platform & Rust stdlib / `zeroize` rows
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (guard2 : GuardLibraryRows2)
    (hmapQ : ArrayMapQueryWords8)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (returned : ∀ c ∈ U', I3.CompileReturn32 c.payment c.compiled)
    (htg : ∀ c ∈ U', c.effects.traceGuard = realModelTraceGuard)
    (haw : ∀ c ∈ U', ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ c ∈ U', ∀ q, c.effects.allocateEvaluation q = true)
    -- Campaign & fresh + non-zero draw
    (env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable U'))))
    (q k n p : Nat)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U'))))
    (hfresh : CampaignFresh (seen s0) n d)
    (hnz : ∀ i : Fin n, BatchNonZeroTape0 (d.samplerCoins i.val).realCoins) :
    let rows := compiledRows (anyTable U')
    let allowedB : ManySpend.Request → Bool :=
      fun r => @decide (Allowed (Multi.schedulePolicy rows entry) r) (Classical.propDecidable _)
    let C_mask := maskCampaign allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel blankStore blankStore A
      tg realModelGuard4 realModelNonDegenerateCheck cost charges
      (payloadSerializer compactProofVecOfPublication) exposed
    emittedQuickCampaignObsStore U' fallback entry rel s0 stStore avail failure dupAbort env C d =
      maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)
        (pobservation (pexecution RPq env .real () C_mask d)) := by
  intro rows allowedB C_mask RPq
  let callS : Nat → Unit → ManySpend.Request → AspisRR.Public → Hash →
      WireMulti.Seed rows → S → Reply Wire × S :=
    fun i _ _ x H sc store =>
      if dupAbort && decide (∃ a b : Fin 8, a ≠ b ∧
          (publicCoins sc.realCoins a.val).1 = (publicCoins sc.realCoins b.val).1) then
        (none, store)
      else
        let idx := Multi.lookup rows fallback x
        emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
          (compiledPubOf U' idx) (compiledOfTable U' idx)
          (avail i) (failure i) x H sc.realCoins store
  let callM : Nat → Unit → ManySpend.Request → AspisRR.Public → Hash →
      WireMulti.Seed rows → Store → Reply Wire × Store :=
    fun _ _ _ x H sc store =>
      let idx := Multi.lookup rows fallback x
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows realModelGuard4 idx)
            realModelNonDegenerateCheck) sc.realCoins) store)
      (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x sc.realCoins z.2,
        z.2.store)
  let priorNonces : Nat → Finset State := fun i =>
    (Finset.range i).biUnion (fun t => batchNonces (d.samplerCoins t).realCoins)
  let Inv : Nat → S → Store → Prop := fun i st ms =>
    seen st ⊆ seen s0 ∪ priorNonces i ∧
    pairStoreSeen ms ⊆ priorNonces i
  have hInv0 : Inv 0 s0 ([] : Store) := by
    refine ⟨?_, ?_⟩
    · intro x hx; exact Finset.mem_union_left _ hx
    · intro x hx; simp [pairStoreSeen] at hx
  have hbatchFresh : ∀ (i : Nat) (hi : i < n) (st : S) (ms : Store),
      Inv i st ms → BatchFresh (seen st ∪ pairStoreSeen ms) (d.samplerCoins i).realCoins := by
    intro i hi st ms ⟨hS, hM⟩
    refine ⟨?_, ?_⟩
    · intro kf hmem
      rcases Finset.mem_union.mp hmem with hmemS | hmemM
      · have hsub := hS hmemS
        rcases Finset.mem_union.mp hsub with h0 | hpr
        · exact hfresh.1 ⟨i, hi⟩ kf h0
        · rcases Finset.mem_biUnion.mp hpr with ⟨t, ht, htb⟩
          have ht_lt : t < i := Finset.mem_range.mp ht
          rcases Finset.mem_image.mp htb with ⟨kt, _, hteq⟩
          exact hfresh.2 ⟨t, by omega⟩ ⟨i, hi⟩ kt kf
            (fun h => by have := congrArg (fun p => p.1.val) h; dsimp at this; omega) hteq
      · have hpr := hM hmemM
        rcases Finset.mem_biUnion.mp hpr with ⟨t, ht, htb⟩
        have ht_lt : t < i := Finset.mem_range.mp ht
        rcases Finset.mem_image.mp htb with ⟨kt, _, hteq⟩
        exact hfresh.2 ⟨t, by omega⟩ ⟨i, hi⟩ kt kf
          (fun h => by have := congrArg (fun p => p.1.val) h; dsimp at this; omega) hteq
    · intro k1 k2 hne
      exact hfresh.2 ⟨i, hi⟩ ⟨i, hi⟩ k1 k2 (fun h => hne (congrArg Prod.snd h))
  have hnodup : ∀ (i : Nat) (hi : i < n),
      decide (∃ a b : Fin 8, a ≠ b ∧
        (publicCoins (d.samplerCoins i).realCoins a.val).1 =
        (publicCoins (d.samplerCoins i).realCoins b.val).1) = false := by
    intro i hi
    refine decide_eq_false ?_
    rintro ⟨a, b, hab, heq⟩
    exact hfresh.2 ⟨i, hi⟩ ⟨i, hi⟩ a b (fun h => hab (congrArg Prod.snd h)) heq
  have hprior_succ : ∀ i, priorNonces i ∪ batchNonces (d.samplerCoins i).realCoins = priorNonces (i + 1) := by
    intro i
    ext x
    simp [priorNonces, Finset.range_add_one, Finset.mem_biUnion, Finset.mem_union, or_comm]
  have hprior_sub : ∀ i, priorNonces i ⊆ priorNonces (i + 1) := by
    intro i x hx
    rw [← hprior_succ i]
    exact Finset.mem_union_left _ hx
  have hloop_eq := campaignLoopGen_eq_maskObs_of_inv
    (fun (_ : Unit) (_ : Unit) (r : ManySpend.Request) => r.publicInput)
    (fun (_ : Unit) (r : ManySpend.Request) => Allowed (Multi.schedulePolicy rows entry) r)
    allowedB
    (fun _ r => by simp [allowedB])
    rel.relation callS callM availState rngCap (aCap A) ioOk ioNext n Inv env d
    (by
      intro i hi c req st ms hall hInv
      let idx := Multi.lookup rows fallback req.publicInput
      let cp := (anyTable U')[idx]
      have hcp : cp ∈ U' := anyTable_mem U' idx
      have hidx : idx = entry req.note := Multi.allowed_lookup rows fallback entry (anyTable_distinct U') req hall
      have hx : req.publicInput = (rows idx).publicInput := by rw [hall.2, hidx]
      have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 cp.payment cp.compiled)) = true := by
        have h1 : sourcePublicCheck (rows idx).publicInput = true := hx ▸ hall.1
        exact h1
      have hvalid : WitnessValid Compile.maskPivot (rows idx).protocol.g (rows idx).protocol.base
          (protocolLayout (rows idx).protocol) (rows idx).protocol.words (rows idx).protocol.tower
          (rows idx).protocol.terminal (rows idx).publicInput (rows idx).witness := by
        have hv := side.familyValid req hall
        dsimp only [Multi.scheduleFamily] at hv
        rw [← hidx] at hv
        change WitnessValid Compile.maskPivot (rows idx).protocol.g (rows idx).protocol.base
          (protocolLayout (rows idx).protocol) (rows idx).protocol.words (rows idx).protocol.tower
          (rows idx).protocol.terminal req.publicInput (rows idx).witness at hv
        rw [hx] at hv
        exact hv
      have hstep := oneCall_live_step_general cp stStore seen availState ioOk ioNext wc
        platform mapRow contents_exact reserve72
        hco htz hrange hpair sortTotal sortAdopted
        dedupTotal dedupAdopted intoIter mt1 mt2 mt3 zRow hrev htry_arr
        hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec
        wrap32 wrap64 row32 row64 hasref32 hAlloc57 halloc havail8
        A (haw cp hcp) (hae cp hcp) (returned cp hcp) (htg cp hcp)
        (fun kf => hA' cp hcp kf.val) hwf hvalid
        (rngCap i) (avail i) (havBelow i) (havFail i) (failure i)
        req.publicInput d.oracle (d.samplerCoins i).realCoins st ms
        (hbatchFresh i hi st ms hInv) (hnz ⟨i, hi⟩)
      have hcallS_eq : callS i c req req.publicInput d.oracle (d.samplerCoins i) st =
          emittedRetryReplyAndStoreGen stStore PTOP.R2L.Asm3.nonDegenerateCheckInst
            (I3.publicOf32 cp.payment cp.compiled) cp.compiled
            (avail i) (failure i) req.publicInput d.oracle (d.samplerCoins i).realCoins st := by
        dsimp only [callS]
        rw [hnodup i hi, Bool.and_false]
        rfl
      have hcallM_eq : callM i c req req.publicInput d.oracle (d.samplerCoins i) ms =
          (let z := AspisV8R19.MemoizedProgramLaw.eval d.oracle
            (honestCallGuarded21
              (withCoins50 { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
                (d.samplerCoins i).realCoins) ms)
          (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication)
            req.publicInput (d.samplerCoins i).realCoins z.2, z.2.store)) := by
        have hrow_eq : rowQuickInputAllSlots rows realModelGuard4 idx = rowOf cp realModelGuard4 := rfl
        have hqnd_eq : quickNDModel (rowOf cp realModelGuard4) realModelNonDegenerateCheck =
            { rowOf cp realModelGuard4 with publicCheck := realModelNonDegenerateCheck } := rfl
        dsimp only [callM]
        rw [hrow_eq, hqnd_eq]
      dsimp only
      rw [hcallS_eq, hcallM_eq]
      refine ⟨hstep.1, hstep.2.1, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_union.mp (hstep.2.2.1 hy) with hst | hbn
        · rcases Finset.mem_union.mp (hInv.1 hst) with h0 | hpr
          · exact Finset.mem_union_left _ h0
          · exact Finset.mem_union_right _ (hprior_sub i hpr)
        · exact Finset.mem_union_right _ (by rw [← hprior_succ i]; exact Finset.mem_union_right _ hbn)
      · intro y hy
        rcases Finset.mem_union.mp (hstep.2.2.2 hy) with hms | hbn
        · exact hprior_sub i (hInv.2 hms)
        · rw [← hprior_succ i]; exact Finset.mem_union_right _ hbn)
    (by
      intro i st ms hInv
      exact ⟨hInv.1.trans (Finset.union_subset_union_right (hprior_sub i)),
        hInv.2.trans (hprior_sub i)⟩)
    C () s0 ([] : Store) 0 0 0 q k n p (by omega) hclass hInv0
  have hreal_rhs := ManySpend.Quick.AllSlots.real_quickProviderAllSlots_obs_eq_with_call rows fallback entry
    (anyTable_distinct U') side rel blankStore blankStore A tg realModelGuard4
    realModelNonDegenerateCheck cost charges (payloadSerializer compactProofVecOfPublication)
    exposed
    (fun idx x H pc store =>
      let z := AspisV8R19.MemoizedProgramLaw.eval H
        (honestCallGuarded21
          (withCoins50 (quickNDModel (rowQuickInputAllSlots rows realModelGuard4 idx)
            realModelNonDegenerateCheck) pc) store)
      (AttProvider.nativeReply (payloadSerializer compactProofVecOfPublication) x pc z.2, z.2.store))
    (fun _ _ _ _ _ => rfl)
    env C_mask d
  change campaignLoopGen _ _ _ callS env d C () s0 0 0 0 = _
  rw [hloop_eq]
  exact congrArg (maskObs allowedB rngCap (aCap A) ioOk ioNext C 0 (availState s0)) hreal_rhs

#print axioms maskCampaign_cbounded
#print axioms campaignLoopGen_eq_maskObs_of_inv
#print axioms randAuxLaw_not_nonZeroTape0Aux_le
#print axioms emittedQuickCampaignObsStore_eq_maskObs_of_fresh_nonzero

end PTOP.R2L.Fix31Live
end
