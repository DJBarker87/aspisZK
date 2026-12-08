import FixQuickCheckBridge
import FixStoreCampaign
import FixClosureDomainNew
import FixKeysGameHop
import AspisRREmitCallEq
import AspisRRIdxLawCampaign

/-!
# AspisRRPageCore — Page-Level Emitted Prover Call, Dead-Call Withholding, Upload Key Law,
and Fresh-Batch Equivalence

Provides the four core definitions and local bridges for the rebased redirect theorem
(`AspisRRPage.redirect_resistance_page_{table,compiled,averaged_public_aux}`):
1. `Fpage`: the `client-quick` emitted prover call over an arbitrary store `(S, stStore)`
   paired with the allowed-call counter `Nat × S`, using the actual emitted
   `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`, per-call
   availability `avail idx`, per-call RNG failures `failure idx`, and `upload.rs:66`
   intra-call duplicate-key abort (`dupAbort`).
2. `withholdDeadOwn`: transforms an `OwnCampaign` so that dead allowed calls
   (`effLive idx = false`) keep their `.call` / `.checked` log entry (preserving
   `honestBook`) while withholding the reply (`deliver := false`) and feeding
   `if deliver then some none else none` to the continuation, preserving `OwnInClass`.
3. `drawWithUploadKeys` & `uploadLawInd`: pushes `FixKeys.uploadRealLaw` (real
   `upload.rs:46-77` `create_with_seed` keys in the shared ROM) onto `MultiRpl.Seed`,
   and proves `uploadIdealLaw_mass_eq_lawInd` equating the ideal uniform-key side to
   `MultiRpl.lawInd` with `walletMu / walletNu`.
4. `Fpage_fresh_live`, `Fpage_fresh_dead`, and `FmodelAllSlots_seen_mono`: per-call
   fresh-batch equivalence between `Fpage` (under `WalletStoreContract`, `FixClosure.Stage4AllocSuccess`,
   and `client-quick` `NonDegenerateCheck`) and `FmodelAllSlots` on `modelNonceStore`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPage

open Classical
open scoped BigOperators
open V1Close
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Prelude PVSim.Causal
open PTOP PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Asm PTOP.R2L.Asm3 PTOP.R2L.Asm2
open PTOP.R2L.FixQuick PTOP.R2L.FixStore PTOP.R2L.FixKeys PTOP.R2L.FixClosure
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.Quick PTOP.QuickObligations
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PTOP.PrivacyGame (average)
open ManySpend ManySpend.Multi ManySpend.MultiTable ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign
open HonestCall HonestCall.Rev2
open AspisRROwnFree AspisRRIdxGame AspisRRIdxLaw AspisRREmit

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  honestCallGuarded21 attemptCode21 compactProofVecOfPublication

/-! ## 1. Emitted `client-quick` Prover Call over Arbitrary Store (`Fpage`) -/

/-- Overwrite the 8 nonce coordinates of `pc : PC50` with `ks : Fin 8 → State`, leaving all
OS-RNG root and saltSeed coordinates untouched. -/
def setNonces (pc : PC50) (ks : Fin 8 → State) : PC50 := fun cn =>
  match cn.2 with
  | .nonce => ks cn.1
  | _ => pc cn

/-- Intra-call distinct-keys predicate matching `upload.rs:64`: `keys[..i].contains(&keys[i])` is
false for all `i < 8`. -/
def keysDistinct (pc : PC50) : Prop :=
  Function.Injective (fun i : Fin 8 => pc (i, .nonce))

theorem setNonces_keysDistinct (pc : PC50) (ks : Fin 8 → State) :
    keysDistinct (setNonces pc ks) ↔ Function.Injective ks := Iff.rfl

/-- Page-level emitted `client-quick` Rust prover call over an arbitrary store type `S`
paired with the allowed-call ordinal `idx : Nat`, using the actual emitted
`prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck`, per-call
availability `avail idx`, per-call RNG failures `failure idx`, and `upload.rs:66`
duplicate-key abort (`dupAbort = true`). -/
def Fpage {S : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (stStore : StateOnlyMaskNonceStore S)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool) :
    ManySpend.Request → (Bytes → State) → PC50 → (Nat × S) → Reply WireI × (Nat × S) :=
  fun r H pc st =>
    let idx := st.1
    let s := st.2
    if dupAbort && decide (¬ keysDistinct pc) then
      (none, (idx + 1, s))
    else
      let j := Multi.lookup (compiledRows schedule) fallback r.publicInput
      let c := schedule[j]
      let res := emittedRetryReplyAndStoreGen stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (I3.publicOf32 c.payment c.compiled) c.compiled
        (avail idx) (failure idx) r.publicInput H pc s
      (res.1, (idx + 1, res.2))

/-! ## 2. Dead-Call Reply Withholding (`withholdDeadOwn`) -/

/-- Transforms an `OwnCampaign` so that dead allowed calls (`effLive idx = false`) keep their
`.call` / `.checked` log entry (preserving `honestBook`) while withholding the reply
(`deliver := false`) and passing `if deliver then some none else none` to the continuation. -/
def withholdDeadOwn {Public W Request Publication Sub Q A : Type}
    (allowed : Unit → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (effLive : Nat → Bool) :
    OwnCampaign Public W Request Publication Sub Q A Unit → Nat →
    OwnCampaign Public W Request Publication Sub Q A Unit
  | .stop b, _ => .stop b
  | .ask q next, idx =>
      .ask q (fun a => withholdDeadOwn allowed allowedDec effLive (next a) idx)
  | .call r deliver next, idx =>
      if @decide (allowed () r) (allowedDec () r) then
        if effLive idx then
          .call r deliver (fun rep =>
            withholdDeadOwn allowed allowedDec effLive (next rep) (idx + 1))
        else
          .call r false (fun _ =>
            withholdDeadOwn allowed allowedDec effLive
              (next (if deliver then some none else none)) (idx + 1))
      else
        .call r deliver (fun rep =>
          withholdDeadOwn allowed allowedDec effLive (next rep) idx)
  | .prove x w next, idx =>
      .prove x w (fun rep => withholdDeadOwn allowed allowedDec effLive (next rep) idx)
  | .submit code next, idx =>
      .submit code (fun v => withholdDeadOwn allowed allowedDec effLive (next v) idx)
  | .advance p next, idx =>
      .advance p (withholdDeadOwn allowed allowedDec effLive next idx)

theorem withholdDeadOwn_bounded {Public W Request Publication Sub Q A : Type}
    (allowed : Unit → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (effLive : Nat → Bool)
    (own : Nat → Unit → Public → W → HonestCall.Program Q A (Reply Publication)) :
    ∀ (C : OwnCampaign Public W Request Publication Sub Q A Unit)
      (q k n idx : Nat),
      OwnCampBounded own q k n C →
      OwnCampBounded own q k n (withholdDeadOwn allowed allowedDec effLive C idx)
  | .stop _, _, _, _, _, h => h
  | .ask _ next, 0, _, _, _, h => h
  | .ask _ next, q + 1, k, n, idx, h => fun a =>
      withholdDeadOwn_bounded allowed allowedDec effLive own (next a) q k n idx (h a)
  | .call r deliver next, q, k, 0, idx, h => by
      dsimp only [withholdDeadOwn]
      by_cases h1 : decide (allowed () r) = true
      · simp only [h1, ↓reduceIte]
        by_cases h2 : effLive idx = true
        · simp only [h2, ↓reduceIte]; exact h
        · simp only [h2, ↓reduceIte]; exact h
      · simp only [h1, ↓reduceIte]; exact h
  | .call r deliver next, q, k, n + 1, idx, h => by
      dsimp only [withholdDeadOwn]
      by_cases h1 : decide (allowed () r) = true
      · simp only [h1, ↓reduceIte]
        by_cases h2 : effLive idx = true
        · simp only [h2, ↓reduceIte]
          intro y
          exact withholdDeadOwn_bounded allowed allowedDec effLive own (next y) q k n (idx + 1) (h y)
        · simp only [h2, ↓reduceIte]
          intro _
          exact withholdDeadOwn_bounded allowed allowedDec effLive own
            (next (if deliver then some none else none)) q k n (idx + 1)
            (h (if deliver then some none else none))
      · simp only [h1, ↓reduceIte]
        intro y
        exact withholdDeadOwn_bounded allowed allowedDec effLive own (next y) q k n idx (h y)
  | .prove _ _ next, q, k, n, idx, ⟨q1, q2, hle, hprog, hnext⟩ =>
      ⟨q1, q2, hle, hprog, fun y =>
        withholdDeadOwn_bounded allowed allowedDec effLive own (next y) q2 k n idx (hnext y)⟩
  | .submit _ _, _, 0, _, _, h => h
  | .submit _ next, q, k + 1, n, idx, ⟨q1, q2, hle, hprog, hnext⟩ =>
      ⟨q1, q2, hle, hprog, fun v =>
        withholdDeadOwn_bounded allowed allowedDec effLive own (next v) q2 k n idx (hnext v)⟩
  | .advance _ next, q, k, n, idx, h =>
      withholdDeadOwn_bounded allowed allowedDec effLive own next q k n idx h

theorem withholdDeadOwn_inClass {Public W Request Publication Sub Q A : Type}
    (allowed : Unit → Request → Prop)
    (allowedDec : ∀ c r, Decidable (allowed c r))
    (effLive : Nat → Bool)
    (own : Nat → Unit → Public → W → HonestCall.Program Q A (Reply Publication))
    (b : HonestCall.Budget)
    (C : OwnCampaign Public W Request Publication Sub Q A Unit)
    (hC : OwnInClass own b C) :
    OwnInClass own b (withholdDeadOwn allowed allowedDec effLive C 0) :=
  withholdDeadOwn_bounded allowed allowedDec effLive own C b.work b.submissions b.calls 0 hC

/-! ## 3. Real Upload-Key Campaign Law (`uploadLawInd`) & Ideal Equivalence -/

section UploadLaw

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

/-- Canonical draw with arbitrary oracle `H` and nonce keys `K` overwritten into `rc`. -/
def drawWithUploadKeys
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (H : Bytes → State) (K : Fin n → Fin 8 → State) (rc : Fin n → PC50) :
    HonestCall.Draw Unit Bytes State (MultiRpl.Seed P) :=
  { canonDraw P D n rest (fun _ => 0) (fun i => setNonces (rc i) (K i)) with oracle := H }

/-- Real `upload.rs:46-77` key-derivation campaign law on `MultiRpl.Seed`: draws
`8 * n` uniform 192-bit URL-safe seeds, evaluates `H(base_c || seed_{c,i} || program_c)`
in the shared ROM `uploadOracleLaw D rest.outside base program seeds`, and pairs them
with the remaining uniform wallet coordinates from `tapeLaw wallet n`. -/
def uploadLawInd
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (base program : Fin n → State) :
    HonestCall.Law (HonestCall.Draw Unit Bytes State (MultiRpl.Seed P)) :=
  let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
  FiniteLaw.push
    (FixKeys.uploadRealLaw D rest.outside base program (tapeLaw wallet n))
    (fun x => drawWithUploadKeys P D n rest x.1 x.2.1 x.2.2)

theorem drawWithUploadKeys_extendTable
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (table : ↥D → State) (K : Fin n → Fin 8 → State) (rc : Fin n → PC50) :
    drawWithUploadKeys P D n rest (extendTable D rest.outside table) K rc =
      canonDraw P D n rest table (fun i => setNonces (rc i) (K i)) := by
  rfl

private theorem poly_setNonces_invariance {B : Type} [Fintype B] [Nonempty B]
    (f : (CoinCoord50 → B) → ℚ) :
    average (fun pc : CoinCoord50 → B =>
      average (fun ks : Fin 8 → B =>
        f (fun cn => match cn.2 with | .nonce => ks cn.1 | _ => pc cn))) =
    average f := by
  let NonNonce := { cn : CoinCoord50 // cn.2 ≠ .nonce }
  let e : _root_.Equiv (CoinCoord50 → B) ((Fin 8 → B) × (NonNonce → B)) :=
    { toFun := fun pc => (fun i => pc (i, .nonce), fun cn => pc cn.val)
      invFun := fun p cn =>
        match h : cn.2 with
        | .nonce => p.1 cn.1
        | .root r => p.2 ⟨cn, by simp [h]⟩
        | .saltSeed s => p.2 ⟨cn, by simp [h]⟩
      left_inv := fun pc => by
        funext ⟨a, fld⟩
        cases fld <;> rfl
      right_inv := fun ⟨ks, rest⟩ =>
        Prod.ext
          (funext fun i => rfl)
          (funext fun ⟨⟨a, fld⟩, hne⟩ => by
            cases fld
            · exact (hne rfl).elim
            · rfl
            · rfl) }
  have hpt : ∀ (old : Fin 8 → B) (rest : NonNonce → B) (ks : Fin 8 → B),
      (fun cn : CoinCoord50 =>
        match cn.2 with
        | .nonce => ks cn.1
        | _ => e.symm (old, rest) cn) = e.symm (ks, rest) := by
    intro old rest ks
    funext ⟨a, fld⟩
    cases fld <;> rfl
  rw [← PTOP.PrivacyGame.average_equiv e.symm (fun pc =>
    average (fun ks : Fin 8 → B =>
      f (fun cn => match cn.2 with | .nonce => ks cn.1 | _ => pc cn)))]
  rw [PTOP.PrivacyGame.average_prod]
  simp_rw [hpt]
  rw [PTOP.PrivacyGame.average_const, PTOP.PrivacyGame.average_comm,
    ← PTOP.PrivacyGame.average_prod (fun p => f (e.symm p))]
  exact PTOP.PrivacyGame.average_equiv e.symm f

private theorem poly_prod_uniform_eq {Cn B : Type} [Fintype Cn] [DecidableEq Cn] [Fintype B]
    (_pc : Cn → B) :
    (∏ _cn : Cn, (1 : ℚ) / (Fintype.card B : ℚ)) = (1 : ℚ) / (Fintype.card (Cn → B) : ℚ) := by
  rw [Finset.prod_const, Finset.card_univ, one_div_pow, Fintype.card_fun]
  push_cast
  rfl

private theorem wallet_expectation_eq_average (f : PC50 → ℚ) :
    expectation (PublicCampaign.walletLaw walletMu walletNu wallet_product) f = average f := by
  have hmu : ∀ pc : PC50, walletMu pc = PTOP.PrivacyGame.uniform pc := fun pc => by
    unfold walletMu walletNu PTOP.PrivacyGame.uniform
    exact poly_prod_uniform_eq pc
  unfold PublicCampaign.walletLaw ofWeights expectation listExpect
  simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
  have hsum : (∑ pc : PC50, walletMu pc * f pc) =
      ∑ pc : PC50, PTOP.PrivacyGame.uniform pc * f pc :=
    Finset.sum_congr rfl (fun pc _ => by rw [hmu pc])
  rw [hsum]
  unfold PTOP.PrivacyGame.uniform PTOP.PrivacyGame.average
  rw [← Finset.mul_sum, one_div, div_eq_inv_mul]

private theorem wallet_setNonces_invariance (f : PC50 → ℚ) :
    expectation (PublicCampaign.walletLaw walletMu walletNu wallet_product) (fun pc =>
      average (fun ks : Fin 8 → State => f (setNonces pc ks))) =
    expectation (PublicCampaign.walletLaw walletMu walletNu wallet_product) f := by
  rw [wallet_expectation_eq_average, wallet_expectation_eq_average]
  exact poly_setNonces_invariance f

private theorem tapeLaw_wallet_setNonces_invariance :
    ∀ (n : Nat) (f : (Fin n → PC50) → ℚ),
      let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
      expectation (tapeLaw wallet n) (fun rc =>
        average (fun K : Fin n → Fin 8 → State =>
          f (fun i => setNonces (rc i) (K i)))) =
      expectation (tapeLaw wallet n) f := by
  intro n
  induction n with
  | zero =>
    intro f wallet
    simp only [tapeLaw, expectation_point]
    have hconst : ∀ K : Fin 0 → Fin 8 → State,
        (fun i : Fin 0 => setNonces (Fin.elim0 i) (K i)) = Fin.elim0 := by
      intro K; funext i; exact Fin.elim0 i
    simp_rw [hconst]
    exact PTOP.PrivacyGame.average_const _
  | succ n ih =>
    intro f wallet
    simp only [tapeLaw, expectation_bind, expectation_push]
    have hsplit : ∀ (head : PC50) (tail : Fin n → PC50),
        average (fun K : Fin (n + 1) → Fin 8 → State =>
          f (fun i => setNonces (@Fin.cons n (fun _ => PC50) head tail i) (K i))) =
        average (fun k0 : Fin 8 → State =>
          average (fun ktail : Fin n → Fin 8 → State =>
            f (@Fin.cons n (fun _ => PC50) (setNonces head k0) (fun i => setNonces (tail i) (ktail i))))) := by
      intro head tail
      have heq := PTOP.PrivacyGame.average_equiv
        (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 8 → State))
        (fun K : Fin (n + 1) → Fin 8 → State =>
          f (fun i => setNonces (@Fin.cons n (fun _ => PC50) head tail i) (K i)))
      rw [← heq, PTOP.PrivacyGame.average_prod]
      refine congrArg average (funext fun k0 => congrArg average (funext fun ktail => ?_))
      congr 1; funext i
      refine Fin.cases rfl (fun _ => rfl) i
    simp_rw [hsplit]
    have hswap : ∀ head : PC50,
        expectation (tapeLaw wallet n) (fun tail =>
          average (fun k0 : Fin 8 → State =>
            average (fun ktail : Fin n → Fin 8 → State =>
              f (@Fin.cons n (fun _ => PC50) (setNonces head k0) (fun i => setNonces (tail i) (ktail i)))))) =
        average (fun k0 : Fin 8 → State =>
          expectation (tapeLaw wallet n) (fun tail =>
            average (fun ktail : Fin n → Fin 8 → State =>
              f (@Fin.cons n (fun _ => PC50) (setNonces head k0) (fun i => setNonces (tail i) (ktail i)))))) := by
      intro head
      have h1 : ∀ tail : Fin n → PC50,
          average (fun k0 : Fin 8 → State =>
            average (fun ktail : Fin n → Fin 8 → State =>
              f (@Fin.cons n (fun _ => PC50) (setNonces head k0) (fun i => setNonces (tail i) (ktail i))))) =
          expectation (uniformLaw (Fin 8 → State)) (fun k0 =>
            average (fun ktail : Fin n → Fin 8 → State =>
              f (@Fin.cons n (fun _ => PC50) (setNonces head k0) (fun i => setNonces (tail i) (ktail i))))) := by
        intro tail; exact (expectation_uniform _).symm
      simp_rw [h1]
      rw [FixStore.expectation_comm (tapeLaw wallet n) (uniformLaw (Fin 8 → State))]
      exact expectation_uniform _
    simp_rw [hswap]
    have hinner : ∀ (head : PC50) (k0 : Fin 8 → State),
        expectation (tapeLaw wallet n) (fun tail =>
          average (fun ktail : Fin n → Fin 8 → State =>
            f (@Fin.cons n (fun _ => PC50) (setNonces head k0) (fun i => setNonces (tail i) (ktail i))))) =
        expectation (tapeLaw wallet n) (fun tail => f (@Fin.cons n (fun _ => PC50) (setNonces head k0) tail)) := by
      intro head k0
      exact ih (fun tail => f (@Fin.cons n (fun _ => PC50) (setNonces head k0) tail))
    simp_rw [hinner]
    exact wallet_setNonces_invariance (fun head =>
      expectation (tapeLaw wallet n) (fun tail => f (@Fin.cons n (fun _ => PC50) head tail)))

/-- Under `uploadIdealLaw`, overwriting the 8 nonce coordinates of `tapeLaw wallet n` with
independent uniform 256-bit keys `K` gives the exact same event mass as `MultiRpl.lawInd`
with `walletMu / walletNu`. -/
theorem uploadIdealLaw_mass_eq_lawInd
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (Ev : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P) → Prop)
    (hEv : ∀ d1 d2 : HonestCall.Draw Unit Bytes State (MultiRpl.Seed P),
      d1.oracle = d2.oracle →
      d1.ownCoins = d2.ownCoins →
      (∀ i : Fin n, (d1.samplerCoins i.val).realCoins = (d2.samplerCoins i.val).realCoins) →
      (∀ i : Fin n, (d1.codeCoins i.val).realCoins = (d2.codeCoins i.val).realCoins) →
      (Ev d1 ↔ Ev d2)) :
    let wallet := PublicCampaign.walletLaw walletMu walletNu wallet_product
    (FixKeys.uploadIdealLaw D rest.outside (tapeLaw wallet n)).mass
      (fun x => Ev (drawWithUploadKeys P D n rest x.1 x.2.1 x.2.2)) =
    (MultiRpl.lawInd P D n rest wallet).mass Ev := by
  intro wallet
  rw [lawInd_mass_eq_table_realCoins P D n rest wallet Ev hEv]
  rw [mass_expectation, uploadIdealLaw, expectation_bind]
  refine congrArg (expectation (uniformLaw (↥D → State))) (funext fun table => ?_)
  rw [expectation_bind]
  simp_rw [expectation_push, drawWithUploadKeys_extendTable]
  rw [expectation_uniform]
  have hcomm :
      average (fun K : Fin n → Fin 8 → State =>
        expectation (tapeLaw wallet n) (fun rc =>
          PTOP.T1AssemblyPivot.indicator
            (Ev (canonDraw P D n rest table (fun i => setNonces (rc i) (K i)))))) =
      expectation (tapeLaw wallet n) (fun rc =>
        average (fun K : Fin n → Fin 8 → State =>
          PTOP.T1AssemblyPivot.indicator
            (Ev (canonDraw P D n rest table (fun i => setNonces (rc i) (K i)))))) := by
    rw [← expectation_uniform]
    rw [FixStore.expectation_comm (uniformLaw (Fin n → Fin 8 → State)) (tapeLaw wallet n)]
    refine congrArg (expectation (tapeLaw wallet n)) (funext fun rc => ?_)
    exact expectation_uniform _
  rw [hcomm]
  exact tapeLaw_wallet_setNonces_invariance n (fun rc =>
    PTOP.T1AssemblyPivot.indicator (Ev (canonDraw P D n rest table rc)))

end UploadLaw

/-! ## 4. Per-Call Fresh-Batch Equivalence (`Fpage` vs `FmodelAllSlots`) -/

private theorem emittedRetryReplyAndStoreGen_eq_old
    (stStore : StateOnlyMaskNonceStore NonceStore)
    (chk : prover.AttemptCheck Unit)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : NonceStore) :
    emittedRetryReplyAndStoreGen stStore chk pub compiled available failure x H pc store =
    emittedRetryReplyAndStore stStore chk pub compiled available failure x H pc store := rfl

attribute [local irreducible] PTOP.R2L.FixStore.emittedRetryReplyAndStoreGen
  PTOP.R2L.Asm3.emittedRetryReplyAndStore PTOP.R2L.FixStore.honestCallStore21
  PTOP.R2L.FixStore.outcomeWireReply
  PVSim.Causal.materialCode PVSim.Causal.afterPrelude614m

/-- `BatchFresh B pc` implies `keysDistinct pc` (`upload.rs:66` does not abort). -/
theorem keysDistinct_of_batchFresh {B : Finset State} {pc : PC50}
    (h : BatchFresh B pc) : keysDistinct pc := by
  intro i j hij
  by_contra hne
  exact h.2 i j hne (by
    simp [publicCoins, coinsOf50, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, hij])

/-- `FmodelAllSlots` grows `pairStoreSeen` by at most `batchNonces pc` on any fresh batch. -/
theorem FmodelAllSlots_seen_mono_of_fresh
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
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
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, schedule[i].effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, schedule[i].effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (htg : ∀ i : Fin schedule.length, schedule[i].effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      schedule[i].effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (failure : Fin schedule.length → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (r : ManySpend.Request)
    (hallow : Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r)
    (H : Bytes → State) (pc : PC50) (stM : NonceStore)
    (hfresh : BatchFresh (pairStoreSeen stM) pc) :
    pairStoreSeen (FmodelAllSlots (compiledRows schedule) fallback entry
      (payloadSerializer compactProofVecOfPublication) r H pc stM).2 ⊆
      pairStoreSeen stM ∪ batchNonces pc := by
  let rows := compiledRows schedule
  let j := Multi.lookup rows fallback r.publicInput
  let c := schedule[j]
  have hGlueAlloc : PTOP.R2L.Glue.Stage4AllocSuccess :=
    halloc.toGlue platform hrev (weakReserve_of_i2 contents_exact)
  have hfem := Femitted_eq_FmodelAllSlots schedule fallback entry distinct modelNonceStore
    platform   mapRow  contents_exact reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
     hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 hGlueAlloc havail8 haw hae returned htg hg4 failure r hallow H pc stM
  have hj : j = entry r.note :=
    Multi.allowed_lookup rows fallback entry distinct r hallow
  have hx : r.publicInput = (rows j).publicInput := by rw [hallow.2, hj]
  have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) = true := by
    have h1 : sourcePublicCheck (rows j).publicInput = true := hx ▸ hallow.1
    exact h1
  have hemit := emittedRetryReplyAndStoreGen_eq_modelStore c modelNonceStore modelNonceStore_total
    platform   mapRow  (weakReserve_of_i2 contents_exact) reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
     hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 hGlueAlloc havail8
    (haw j) (hae j) (returned j) (htg j) hwf
    (fun k : Fin 8 => (c.effects.data k.val).available) (fun _ => rfl) (failure j)
    r.publicInput H pc stM
  have hstEq : (FmodelAllSlots rows fallback entry
      (payloadSerializer compactProofVecOfPublication) r H pc stM).2 =
    (honestCallStore21 { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
      modelNonceStore_total.step (fun k : Fin 8 => (c.effects.data k.val).available) H pc stM).2 := by
    rw [← hfem]
    dsimp only [Femitted]
    rw [← emittedRetryReplyAndStoreGen_eq_old]
    rw [hemit]
  rw [hstEq]
  have hf2 : BatchFresh (pairStoreSeen stM ∪ pairStoreSeen stM) pc := by
    simpa [Finset.union_idempotent] using hfresh
  exact (honestCallStore21_eq_of_fresh_true
    { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    modelNonceStore pairStoreSeen modelNonceStore_contract
    modelNonceStore pairStoreSeen modelNonceStore_contract
    (fun k : Fin 8 => (c.effects.data k.val).available) H pc stM stM hf2).2.1

/-- On an allowed live call (`callLive idx = true`, `ioOk = true`) with a fresh nonce batch
against `seen s ∪ pairStoreSeen stM`, `Fpage` returns the exact same reply as `FmodelAllSlots`
and both stores' seen sets grow by at most `batchNonces pc`. -/
theorem Fpage_fresh_live {S : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (wc : WalletStoreContract stStore seen true)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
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
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, schedule[i].effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, schedule[i].effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (htg : ∀ i : Fin schedule.length, schedule[i].effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ i : Fin schedule.length,
      schedule[i].effects.guard4 = fun ch => realModelGuard4 ch && realModelNonDegenerateCheck ch)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (idx : Nat)
    (havIdx : ∀ (i : Fin schedule.length) (k : Fin 8),
      (schedule[i].effects.data k.val).available = avail idx k)
    (r : ManySpend.Request)
    (hallow : Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r)
    (H : Bytes → State) (pc : PC50) (s : S) (stM : NonceStore)
    (hfresh : BatchFresh (seen s ∪ pairStoreSeen stM) pc) :
    let resP := Fpage schedule fallback stStore avail failure dupAbort r H pc (idx, s)
    let resM := FmodelAllSlots (compiledRows schedule) fallback entry
      (payloadSerializer compactProofVecOfPublication) r H pc stM
    resP.1 = resM.1 ∧
    resP.2.1 = idx + 1 ∧
    seen resP.2.2 ⊆ seen s ∪ batchNonces pc ∧
    pairStoreSeen resM.2 ⊆ pairStoreSeen stM ∪ batchNonces pc := by
  have hkd : keysDistinct pc := keysDistinct_of_batchFresh hfresh
  have hdupF : (dupAbort && decide (¬ keysDistinct pc)) = false := by
    simp [hkd]
  let rows := compiledRows schedule
  let j := Multi.lookup rows fallback r.publicInput
  let c := schedule[j]
  have hj : j = entry r.note :=
    Multi.allowed_lookup rows fallback entry distinct r hallow
  have hx : r.publicInput = (rows j).publicInput := by rw [hallow.2, hj]
  have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) = true := by
    have h1 : sourcePublicCheck (rows j).publicInput = true := hx ▸ hallow.1
    exact h1
  have hGlueAlloc : PTOP.R2L.Glue.Stage4AllocSuccess :=
    halloc.toGlue platform hrev (weakReserve_of_i2 contents_exact)
  have hemit := emittedRetryReplyAndStoreGen_eq_modelStore c stStore wc.total
    platform   mapRow  (weakReserve_of_i2 contents_exact) reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
     hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 hGlueAlloc havail8
    (haw j) (hae j) (returned j) (htg j) hwf (avail idx) (havIdx j) (failure idx)
    r.publicInput H pc s
  rw [← emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst] at hemit
  have hemitM := emittedRetryReplyAndStoreGen_eq_modelStore c modelNonceStore modelNonceStore_total
    platform   mapRow  (weakReserve_of_i2 contents_exact) reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
     hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 hAlloc57 hGlueAlloc havail8
    (haw j) (hae j) (returned j) (htg j) hwf (avail idx) (havIdx j) (failure idx)
    r.publicInput H pc stM
  have hfem := Femitted_eq_FmodelAllSlots schedule fallback entry distinct modelNonceStore
    platform   mapRow  contents_exact reserve72 
    hco htz    hrange hpair  sortTotal sortAdopted
    dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
     hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
    wrap32 wrap64 row32 row64 hasref32 modelNonceStore_res_agree
    hAlloc57 hGlueAlloc havail8 haw hae returned htg hg4 (fun _ => failure idx) r hallow H pc stM
  have havFun : (fun k : Fin 8 => (c.effects.data k.val).available) = avail idx := funext (havIdx j)
  have hM_eq : FmodelAllSlots rows fallback entry
      (payloadSerializer compactProofVecOfPublication) r H pc stM =
      let sModel := { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
      let z := honestCallStore21 sModel modelNonceStore_total.step (avail idx) H pc stM
      (outcomeWireReply (payloadSerializer compactProofVecOfPublication) r.publicInput pc z.1, z.2) := by
    rw [← hfem]
    dsimp only [Femitted]
    rw [← emittedRetryReplyAndStoreGen_eq_old, havFun]
    exact hemitM
  have heqM := honestCallStore21_eq_of_fresh_true
    { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
    stStore seen wc modelNonceStore pairStoreSeen modelNonceStore_contract
    (avail idx) H pc s stM hfresh
  have hresP : Fpage schedule fallback stStore avail failure dupAbort r H pc (idx, s) =
      let sModel := { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
      let z := honestCallStore21 sModel wc.total.step (avail idx) H pc s
      (outcomeWireReply (payloadSerializer compactProofVecOfPublication) r.publicInput pc z.1,
       (idx + 1, z.2)) := by
    dsimp only [Fpage]
    rw [hdupF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun res => (res.1, (idx + 1, res.2))) hemit
  dsimp only
  rw [hresP, hM_eq]
  refine ⟨?_, rfl, heqM.2.1, heqM.2.2⟩
  dsimp only
  rw [heqM.1]
  rfl

/-- On an allowed dead call (`(callLive idx && ioOk) = false`) with a fresh nonce batch
against `seen s`, `Fpage` returns reply `none`, advances `idx ↦ idx + 1`, and `seen` grows
by at most `batchNonces pc`. -/
theorem Fpage_fresh_dead {S : Type}
    (schedule : List CompiledPayment) (fallback : Fin schedule.length)
    (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State) (ioOk : Bool)
    (wc : WalletStoreContract stStore seen ioOk)
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (contents_exact : I2.StdVecTryReserveExactContents)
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
    (halloc : PTOP.R2L.FixClosure.Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ (i : Fin schedule.length) m k, schedule[i].effects.allocateWeights m k = true)
    (hae : ∀ (i : Fin schedule.length) q, schedule[i].effects.allocateEvaluation q = true)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (htg : ∀ i : Fin schedule.length, schedule[i].effects.traceGuard = realModelTraceGuard)
    (callLive : Nat → Bool)
    (avail : Nat → Fin 8 → Fin 16 → Bool)
    (havLive : ∀ i, callLive i = true → ∀ (j : Fin schedule.length) (k : Fin 8),
      (schedule[j].effects.data k.val).available = avail i k)
    (havDead : ∀ i, callLive i = false → avail i ⟨0, by decide⟩ = fun _ => false)
    (failure : Nat → Fin 8 → Fin 16 → getrandom_1.error.Error)
    (dupAbort : Bool)
    (idx : Nat)
    (hdead : (callLive idx && ioOk) = false)
    (r : ManySpend.Request)
    (hallow : Allowed (Multi.schedulePolicy (compiledRows schedule) entry) r)
    (H : Bytes → State) (pc : PC50) (s : S)
    (hfresh : BatchFresh (seen s) pc) :
    let resP := Fpage schedule fallback stStore avail failure dupAbort r H pc (idx, s)
    resP.1 = none ∧
    resP.2.1 = idx + 1 ∧
    seen resP.2.2 ⊆ seen s ∪ batchNonces pc := by
  have hkd : keysDistinct pc := keysDistinct_of_batchFresh hfresh
  have hdupF : (dupAbort && decide (¬ keysDistinct pc)) = false := by
    simp [hkd]
  let rows := compiledRows schedule
  let j := Multi.lookup rows fallback r.publicInput
  let c := schedule[j]
  cases hcl : callLive idx with
  | false =>
    have hres0 := FixStore.emittedRetryReplyAndStoreGen_avail0_false stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      (I3.publicOf32 c.payment c.compiled) c.compiled
      platform wrap32 wrap64 row32 row64
      (avail idx) (havDead idx hcl) (failure idx) r.publicInput H pc s
    have hstep : Fpage schedule fallback stStore avail failure dupAbort r H pc (idx, s) =
        (none, (idx + 1, s)) := by
      dsimp only [Fpage]
      rw [hdupF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun res => (res.1, (idx + 1, res.2))) hres0
    dsimp only
    rw [hstep]
    exact ⟨rfl, rfl, Finset.subset_union_left⟩
  | true =>
    rw [hcl] at hdead
    have hio : ioOk = false := by simpa using hdead
    subst hio
    have hj : j = entry r.note :=
      Multi.allowed_lookup rows fallback entry distinct r hallow
    have hx : r.publicInput = (rows j).publicInput := by rw [hallow.2, hj]
    have hwf : sourcePublicCheck (Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)) = true := by
      have h1 : sourcePublicCheck (rows j).publicInput = true := hx ▸ hallow.1
      exact h1
    have hGlueAlloc : PTOP.R2L.Glue.Stage4AllocSuccess :=
      halloc.toGlue platform hrev (weakReserve_of_i2 contents_exact)
    have hemit := emittedRetryReplyAndStoreGen_eq_modelStore c stStore wc.total
      platform   mapRow  (weakReserve_of_i2 contents_exact) reserve72 
      hco htz    hrange hpair  sortTotal sortAdopted
      dedupTotal dedupAdopted intoIter mt1 mt2 mt3  zRow hrev  htry_arr
       hmap hclone hopt64 hunwrap guard2 hmapQ hRevSpec 
      wrap32 wrap64 row32 row64 hasref32 hAlloc57 hGlueAlloc havail8
      (haw j) (hae j) (returned j) (htg j) hwf (avail idx) (havLive idx hcl j) (failure idx)
      r.publicInput H pc s
    rw [← emitted_nonDegenerateCheck_eq_nonDegenerateCheckInst] at hemit
    have hfalse := honestCallStore21_fresh_false
      { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
      stStore seen wc (avail idx) (payloadSerializer compactProofVecOfPublication)
      r.publicInput H pc s hfresh
    have hstep : Fpage schedule fallback stStore avail failure dupAbort r H pc (idx, s) =
        let sModel := { rowOf c realModelGuard4 with publicCheck := realModelNonDegenerateCheck }
        let z := honestCallStore21 sModel wc.total.step (avail idx) H pc s
        (outcomeWireReply (payloadSerializer compactProofVecOfPublication) r.publicInput pc z.1,
         (idx + 1, z.2)) := by
      dsimp only [Fpage]
      rw [hdupF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun res => (res.1, (idx + 1, res.2))) hemit
    dsimp only
    rw [hstep]
    exact ⟨hfalse.1, rfl, hfalse.2⟩

end AspisRRPage
end
