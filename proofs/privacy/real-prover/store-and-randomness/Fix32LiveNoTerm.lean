import Fix31LiveNoTerm

/-!
# Fix32LiveNoTerm — Slot-0 `havBelow` Per-Call Truncation & `getSecrets`-Congruence

Repairs Audit 32 MEDIUM-2 at the abstract per-call layer:
- `preludeCode`, `preludeProgram14m`, `prefixMaterial4`, `openingMaterial6`, `afterPrefix4`,
  `afterPrefix6`, `afterPrelude614m`, `prefixRun7`, `finishAttempt21`, and `attemptCode21`
  depend on `d.available` ONLY through `getSecrets d.coins d.available`.
- When `BatchNonZeroTape0 pc` holds and `avail k 0 = A k.val 0 = true`, `getSecrets_of_avail0_true`
  gives the exact same `.ok sec` regardless of draw slots `1..15`.
- Therefore `honestCallStore21_truncate_and_avail` holds under slot-0-only `havBelow`:
  `∀ k : Fin 8, k.val < rngCap → avail k 0 = A k.val 0`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

noncomputable section
namespace PTOP.R2L.Fix32

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23 PVSim.Round23.Provenance AspisRR
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeCheckZero
open PTOP.ComposeTerminal31P PTOP.ComposeInstance43P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Asm3 PTOP.R2L.FixStore PTOP.R2L.Fix31Live

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  PVSim.Causal.materialCode PVSim.Causal.honestCallGuarded21

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. `getSecrets`-Only Congruence for `attemptCode21` -/

theorem preludeCode_congr_getSecrets (st : Statement) (w : PVSim.Prelude.Witness) (coins : Coins)
    (enc : Encoder480) (av1 av2 : Fin 16 → Bool) (store : Store)
    (h : getSecrets coins av1 = getSecrets coins av2) :
    preludeCode st w coins enc av1 store = preludeCode st w coins enc av2 store := by
  unfold preludeCode
  rw [h]

private theorem preludeProgram14m_congr_avail (d : AttemptData) (av1 av2 : Fin 16 → Bool)
    (x : AspisRR.Public) (hg : getSecrets d.coins av1 = getSecrets d.coins av2) :
    preludeProgram14m { d with available := av1 } x =
    preludeProgram14m { d with available := av2 } x := by
  unfold preludeProgram14m
  exact preludeCode_congr_getSecrets _ _ _ _ av1 av2 _ hg

private theorem prefixMaterial4_congr_avail (d : AttemptData) (av1 av2 : Fin 16 → Bool)
    (x : AspisRR.Public) (rs : List (Bytes × State)) (helper : Semantic.Helper)
    (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (hg : getSecrets d.coins av1 = getSecrets d.coins av2) :
    prefixMaterial4 { d with available := av1 } x rs helper padding enc mask =
    prefixMaterial4 { d with available := av2 } x rs helper padding enc mask := by
  unfold prefixMaterial4
  dsimp only
  rw [preludeCode_congr_getSecrets _ _ _ _ av1 av2 _ hg]

private theorem openingMaterial6_congr_avail (d : AttemptData) (av1 av2 : Fin 16 → Bool)
    (x : AspisRR.Public) (rs : List (Bytes × State)) (helper : Semantic.Helper)
    (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (o : Result4)
    (hg : getSecrets d.coins av1 = getSecrets d.coins av2) :
    openingMaterial6 { d with available := av1 } x rs helper padding enc mask o =
    openingMaterial6 { d with available := av2 } x rs helper padding enc mask o := by
  unfold openingMaterial6
  dsimp only
  rw [prefixMaterial4_congr_avail d av1 av2 x rs helper padding enc mask hg, hg]

private theorem afterPrefix4_congr_avail {C : Type} (a : Arith4 C) (d : AttemptData)
    (av1 av2 : Fin 16 → Bool) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (p)
    (hg : getSecrets d.coins av1 = getSecrets d.coins av2) :
    afterPrefix4 a { d with available := av1 } x helper padding enc mask p =
    afterPrefix4 a { d with available := av2 } x helper padding enc mask p := by
  unfold afterPrefix4
  rw [prefixMaterial4_congr_avail d av1 av2 x p.1 helper padding enc mask hg]

private theorem afterPrefix6_congr_avail {C : Type} (a : Arith5 C) (d : AttemptData)
    (av1 av2 : Fin 16 → Bool) (x : AspisRR.Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (p : List (Bytes × State) × Result4)
    (hg : getSecrets d.coins av1 = getSecrets d.coins av2) :
    afterPrefix6 a { d with available := av1 } x helper padding enc mask p =
    afterPrefix6 a { d with available := av2 } x helper padding enc mask p := by
  unfold afterPrefix6
  rw [openingMaterial6_congr_avail d av1 av2 x p.1 helper padding enc mask p.2 hg]

private theorem afterPrelude614m_congr_avail {C D : Type} (d : AttemptData)
    (av1 av2 : Fin 16 → Bool) (x : AspisRR.Public) (h : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D)
    (r : List (Bytes × State) × PVSim.Prelude.Result)
    (hg : getSecrets d.coins av1 = getSecrets d.coins av2) :
    afterPrelude614m { d with available := av1 } x h helper padding enc mask a4 a5 r =
    afterPrelude614m { d with available := av2 } x h helper padding enc mask a4 a5 r := by
  unfold afterPrelude614m
  have h3 : afterPrelude314m { d with available := av1 } x h helper padding enc mask r =
      afterPrelude314m { d with available := av2 } x h helper padding enc mask r := rfl
  rw [h3]
  congr 1; funext q3
  dsimp only
  rw [afterPrefix4_congr_avail a4 d av1 av2 x helper padding enc mask (r.1 ++ q3.1, q3.2) hg]
  congr 1; funext q4
  exact afterPrefix6_congr_avail a5 d av1 av2 x helper padding enc mask ((r.1 ++ q3.1) ++ q4.1, q4.2) hg

private theorem prefixRun7_congr_avail (d : AttemptData) (av1 av2 : Fin 16 → Bool)
    (x : AspisRR.Public) (rs : List (Bytes × State)) (helper : Semantic.Helper)
    (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (hg : getSecrets d.coins av1 = getSecrets d.coins av2) :
    prefixRun7 { d with available := av1 } x rs helper padding enc mask =
    prefixRun7 { d with available := av2 } x rs helper padding enc mask := by
  unfold prefixRun7
  dsimp only
  rw [preludeCode_congr_getSecrets _ _ _ _ av1 av2 _ hg]

private theorem finishAttempt21_congr_avail {C D : Type} (s : CallInputs21 C D)
    (d : AttemptData) (av1 av2 : Fin 16 → Bool)
    (padding : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (hg : getSecrets d.coins av1 = getSecrets d.coins av2) :
    finishAttempt21 s { d with available := av1 } padding rs o =
    finishAttempt21 s { d with available := av2 } padding rs o := by
  unfold finishAttempt21
  dsimp only
  rw [prefixRun7_congr_avail d av1 av2 s.publicInput rs s.helper padding
    (backbone21 s).encodeC2 (backbone21 s).maskSum hg]

/-- **Slot-0 / `getSecrets`-Congruence for `attemptCode21`**:
If two `CallInputs21` differ only in `.data`, and at index `k` their `AttemptData` agree on
`variant`, `witness`, `coins`, `encoder`, and `getSecrets coins available`, then `attemptCode21`
at attempt `k` is identical. -/
theorem attemptCode21_congr_data_getSecrets {C D : Type} (s : CallInputs21 C D)
    (d' : Nat → AttemptData) (k : Nat) (store : Store)
    (hv : (d' k).variant = (s.data k).variant)
    (hw : (d' k).witness = (s.data k).witness)
    (hc : (d' k).coins = (s.data k).coins)
    (he : (d' k).encoder = (s.data k).encoder)
    (hg : getSecrets (d' k).coins (d' k).available = getSecrets (s.data k).coins (s.data k).available) :
    attemptCode21 { s with data := d' } k store = attemptCode21 s k store := by
  let d0 : AttemptData :=
    { variant := s.variant, witness := (s.data k).witness, coins := (s.data k).coins,
      encoder := (s.data k).encoder, available := (s.data k).available, store := store }
  have hg0 : getSecrets d0.coins (d' k).available = getSecrets d0.coins (s.data k).available := by
    dsimp only [d0]; rw [← hc]; simpa [hc] using hg
  have hpad : padding21 { s with data := d' } = padding21 s := rfl
  have hfin : ∀ d pad rs o, finishAttempt21 { s with data := d' } d pad rs o = finishAttempt21 s d pad rs o :=
    fun _ _ _ _ => rfl
  let b := backbone21 s
  have hb_enc : (backbone21 { s with data := d' }).encodeC2 = b.encodeC2 := rfl
  have hb_mask : (backbone21 { s with data := d' }).maskSum = b.maskSum := rfl
  have hb_a4 : (backbone21 { s with data := d' }).arith4 = b.arith4 := rfl
  have hb_a5 : (backbone21 { s with data := d' }).arith5 = b.arith5 := rfl
  have hd_lhs : attemptData7 (backbone21 { s with data := d' }).data k store =
      { d0 with available := (d' k).available } := by
    dsimp only [attemptData7, backbone21, d0]
    simp only [hw, hc, he]
  have hd_rhs : attemptData7 b.data k store = { d0 with available := (s.data k).available } := rfl
  unfold attemptCode21
  dsimp only
  simp only [hd_lhs, hb_enc, hb_mask, hb_a4, hb_a5, hpad, hfin]
  change AspisV8R19.OracleProgramOps.bind (record (preludeProgram14m { d0 with available := (d' k).available } s.publicInput)) (fun r =>
    AspisV8R19.OracleProgramOps.bind (record (afterPrelude614m { d0 with available := (d' k).available } s.publicInput s.history s.helper
      (selectPadding14m s.fallbackPadding (padding21 s) r.2) b.encodeC2 b.maskSum b.arith4 b.arith5 r)) (fun q =>
    .done (finishAttempt21 s { d0 with available := (d' k).available }
      (selectPadding14m s.fallbackPadding (padding21 s) r.2) (r.1 ++ q.1) q.2))) =
    AspisV8R19.OracleProgramOps.bind (record (preludeProgram14m { d0 with available := (s.data k).available } s.publicInput)) (fun r =>
    AspisV8R19.OracleProgramOps.bind (record (afterPrelude614m { d0 with available := (s.data k).available } s.publicInput s.history s.helper
      (selectPadding14m s.fallbackPadding (padding21 s) r.2) b.encodeC2 b.maskSum b.arith4 b.arith5 r)) (fun q =>
    .done (finishAttempt21 s { d0 with available := (s.data k).available }
      (selectPadding14m s.fallbackPadding (padding21 s) r.2) (r.1 ++ q.1) q.2)))
  rw [preludeProgram14m_congr_avail d0 (d' k).available (s.data k).available s.publicInput hg0]
  congr 1; funext r
  rw [afterPrelude614m_congr_avail d0 (d' k).available (s.data k).available
    s.publicInput s.history s.helper (selectPadding14m s.fallbackPadding (padding21 s) r.2)
    b.encodeC2 b.maskSum b.arith4 b.arith5 r hg0]
  congr 1; funext q
  exact congrArg AspisV8R19.MemoizedProgramLaw.Program.done
    (finishAttempt21_congr_avail s d0 (d' k).available (s.data k).available
      (selectPadding14m s.fallbackPadding (padding21 s) r.2) (r.1 ++ q.1) q.2 hg0)

/-! ## 2. Private Helpers for `callStore21` -/

private theorem callStore21_published_bounds {C D S : Type} (s : CallInputs21 C D)
    (step : S → State → State → Bool × S) (avail : Fin 8 → Fin 16 → Bool)
    (H : Hash) (pc : PC50) :
    ∀ (fuel k : Nat) (store : S) (k' : Nat) (p : PVSim.Causal.Publication),
      k + fuel = 8 →
      (callStore21 s step avail H pc fuel k store).1 = .published k' p →
      k ≤ k' ∧ k' < 8 := by
  intro fuel
  induction fuel with
  | zero => intro k store k' p _ h; simp [callStore21] at h
  | succ fuel ih =>
    intro k store k' p hk h
    have hklt : k < 8 := by omega
    simp only [callStore21, hklt, ↓reduceDIte] at h
    cases hg : getSecrets (coinsOf50 pc ⟨k, hklt⟩) (avail ⟨k, hklt⟩) with
    | error os => simp [hg] at h
    | ok sec =>
      simp only [hg] at h
      split at h
      · simp at h
      · cases ho : (eval H (attemptCode21 (withCoins50 s pc) k [])).2.outcome with
        | published p0 =>
          simp only [ho] at h; cases h; exact ⟨le_rfl, hklt⟩
        | terminal why => simp [ho] at h
        | refused _ =>
          simp only [ho] at h
          obtain ⟨h1, h2⟩ := ih (k + 1) _ k' p (by omega) h
          exact ⟨by omega, h2⟩

private theorem callStore21_seen_mono {C D S : Type} (s : CallInputs21 C D)
    (seen : S → Finset State) (step : S → State → State → Bool × S)
    (hmono : ∀ st d n, seen (step st d n).2 ⊆ insert n (seen st))
    (avail : Fin 8 → Fin 16 → Bool) (H : Hash) (pc : PC50) :
    ∀ (fuel k : Nat) (st0 st : S),
      k + fuel = 8 →
      seen st ⊆ seen st0 ∪ batchNonces pc →
      seen (callStore21 s step avail H pc fuel k st).2 ⊆ seen st0 ∪ batchNonces pc := by
  intro fuel
  induction fuel with
  | zero => intro k st0 st _ hsub; exact hsub
  | succ fuel ih =>
    intro k st0 st hk hsub
    have hklt : k < 8 := by omega
    let kf : Fin 8 := ⟨k, hklt⟩
    dsimp only [callStore21]
    simp only [hklt, ↓reduceDIte]
    cases hg : getSecrets (coinsOf50 pc kf) (avail kf) with
    | error _ => exact hsub
    | ok sec =>
      have hsec_n : sec.nonce = (publicCoins pc k).1 := by
        have hn := getSecrets_nonce_eq _ _ _ hg
        simpa [publicCoins, Nat.mod_eq_of_lt hklt, kf] using hn
      have hn_mem : sec.nonce ∈ batchNonces pc := by
        rw [hsec_n]; exact Finset.mem_image.mpr ⟨kf, Finset.mem_univ _, rfl⟩
      have hsub' : seen (step st (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).2 ⊆
          seen st0 ∪ batchNonces pc :=
        (hmono st _ sec.nonce).trans fun y hy =>
          (Finset.mem_insert.mp hy).elim (fun h => h ▸ Finset.mem_union_right _ hn_mem) (fun h => hsub h)
      dsimp only
      by_cases hb : (!(step st (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce).1) = true
      · rw [if_pos hb]; exact hsub'
      · rw [if_neg hb]
        cases (eval H (attemptCode21 (withCoins50 s pc) k [])).2.outcome with
        | published _ => exact hsub'
        | terminal _ => exact hsub'
        | refused _ => exact ih (k + 1) st0 _ (by omega) hsub'

/-! ## 3. Core Per-Call Truncation & Availability-State Theorem (Slot-0 `havBelow`) -/

/-- **Core Per-Call Truncation & Availability-State Theorem (Slot-0 `havBelow`)**:
Requires ONLY slot `0` equality `avail k 0 = A k.val 0` for `k.val < rngCap` (covering every
legitimate per-call draw `1..15` failure pattern). -/
theorem honestCallStore21_truncate_and_avail {C D S U : Type}
    (sS sM : CallInputs21 C D)
    (hpub_eq : sS.publicInput = sM.publicInput)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → U) (ioOk : U → Bool) (ioNext : U → U)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (A : Nat → Fin 16 → Bool)
    (rngCap : Nat)
    (avail : Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ k : Fin 8, k.val < rngCap → avail k 0 = A k.val 0)
    (havFail : ∀ h : rngCap < 8, avail ⟨rngCap, h⟩ 0 = false)
    (serialize : Serializer8) (x : AspisRR.Public) (H : Hash) (pc : PC50)
    (st : S) (ms : Store)
    (hpreS : publicPrecheck21 (withCoins50 sS pc) = true)
    (hpreM : publicPrecheck21 (withCoins50 sM pc) = true)
    (hatt_eq : ∀ k : Fin 8, k.val < min rngCap (aCap A) →
      attemptCode21 (withCoins50 sS pc) k.val [] = attemptCode21 (withCoins50 sM pc) k.val [])
    (hnoTerm : ∀ (k : Fin 8) (sec : Secrets),
      k.val < min rngCap (aCap A) →
      getSecrets (coinsOf50 pc k) (A k.val) = .ok sec →
      ∀ tag : Terminal21, (eval H (attemptCode21 (withCoins50 sM pc) k.val [])).2.outcome ≠ .terminal tag)
    (hfresh : BatchFresh (seen st ∪ pairStoreSeen ms) pc)
    (hnz : BatchNonZeroTape0 pc) :
    let rC := min rngCap (aCap A)
    let sC := storeCapFrom ioOk ioNext 8 (availState st)
    let zS := honestCallStore21 sS wc.total.step avail H pc st
    let zM := honestCallStore21 sM modelNonceStore_total.step (fun k : Fin 8 => A k.val) H pc ms
    let repM := outcomeWireReply serialize x pc zM.1
    outcomeWireReply serialize x pc zS.1 = truncateReply (min rC sC) repM ∧
    availState zS.2 = nextAvailState ioNext rC sC repM (availState st) ∧
    seen zS.2 ⊆ seen st ∪ batchNonces pc ∧
    pairStoreSeen zM.2 ⊆ pairStoreSeen ms ∪ batchNonces pc := by
  intro rC sC zS zM repM
  have hrC_le : rC ≤ 8 := le_trans (Nat.min_le_right _ _) (aCap_le_8 A)
  have hget_ok : ∀ (k : Fin 8), k.val < rC →
      ∃ sec,
        getSecrets (coinsOf50 pc k) (avail k) = .ok sec ∧
        getSecrets (coinsOf50 pc k) (A k.val) = .ok sec ∧
        sec.nonce = (publicCoins pc k.val).1 := by
    intro k hk
    have hk_rng : k.val < rngCap := lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hk_a : k.val < aCap A := lt_of_lt_of_le hk (Nat.min_le_right _ _)
    have hA0 : A k.val 0 = true := aCap_true A hk_a
    have hav0 : avail k 0 = true := (havBelow k hk_rng).trans hA0
    obtain ⟨hn, h1, h2⟩ := hnz k
    have hc1 : (coinsOf50 pc k).1 = (publicCoins pc k.val).1 := by
      simp [publicCoins, Nat.mod_eq_of_lt k.isLt]
    have hgS := getSecrets_of_avail0_true (coinsOf50 pc k) (avail k) hav0 (hc1 ▸ hn) h1 h2
    have hgA := getSecrets_of_avail0_true (coinsOf50 pc k) (A k.val) hA0 (hc1 ▸ hn) h1 h2
    exact ⟨_, hgS, hgA, hc1⟩
  have hav_rC_false : ∀ h : rC < 8, avail ⟨rC, h⟩ 0 = false := by
    intro h
    by_cases hle : rngCap ≤ aCap A
    · have hrC_eq : rC = rngCap := Nat.min_eq_left hle
      have h1 : rngCap < 8 := hrC_eq ▸ h
      have hfin : (⟨rC, h⟩ : Fin 8) = ⟨rngCap, h1⟩ := Fin.ext hrC_eq
      rw [hfin]
      exact havFail h1
    · have hrC_eq : rC = aCap A := Nat.min_eq_right (Nat.le_of_not_le hle)
      have hlt_rng : rC < rngCap := by omega
      rw [havBelow ⟨rC, h⟩ hlt_rng]
      dsimp only
      rw [hrC_eq]
      exact aCap_false A (hrC_eq ▸ h)
  have hloop : ∀ (fuel k : Nat) (st1 : S) (ms1 : Store),
      k + fuel = 8 →
      k ≤ rC →
      (∀ j : Fin 8, k ≤ j.val → (publicCoins pc j.val).1 ∉ seen st1) →
      (∀ j : Fin 8, k ≤ j.val → (publicCoins pc j.val).1 ∉ pairStoreSeen ms1) →
      seen st1 ⊆ seen st ∪ batchNonces pc →
      pairStoreSeen ms1 ⊆ pairStoreSeen ms ∪ batchNonces pc →
      let sC' := storeCapFrom ioOk ioNext fuel (availState st1)
      let r1 := callStore21 sS wc.total.step avail H pc fuel k st1
      let r2 := callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc fuel k ms1
      let rep2 := outcomeWireReply serialize x pc r2.1
      outcomeWireReply serialize x pc r1.1 = truncateReply (min rC (k + sC')) rep2 ∧
      availState r1.2 =
        ioNext^[usedReservations (rC - k) sC'
          (match rep2 with | some (pub, k') => some (pub, k' - k) | none => none)]
          (availState st1) ∧
      seen r1.2 ⊆ seen st ∪ batchNonces pc ∧
      pairStoreSeen r2.2 ⊆ pairStoreSeen ms ∪ batchNonces pc := by
    intro fuel
    induction fuel with
    | zero =>
      intro k st1 ms1 hk hkr _ _ hsub1 hsub2
      have hk8 : k = 8 := by omega
      have hrC8 : rC = 8 := by omega
      subst hk8
      have hused0 : usedReservations (rC - 8) 0 none = 0 := by rw [hrC8]; decide
      refine ⟨rfl, ?_, hsub1, hsub2⟩
      change availState st1 = ioNext^[usedReservations (rC - 8) 0 none] (availState st1)
      rw [hused0]; rfl
    | succ fuel ih =>
      intro k st1 ms1 hk hkr hf1 hf2 hsub1 hsub2
      have hklt : k < 8 := by omega
      let kf : Fin 8 := ⟨k, hklt⟩
      have hM_seen : pairStoreSeen (callStore21 sM modelNonceStore_total.step
          (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).2 ⊆ pairStoreSeen ms ∪ batchNonces pc :=
        callStore21_seen_mono sM pairStoreSeen modelNonceStore_total.step
          modelNonceStore_contract.seen_mono _ H pc (fuel + 1) k ms ms1 hk hsub2
      by_cases hkr_eq : k = rC
      · have hfin_rC : kf = ⟨rC, hkr_eq ▸ hklt⟩ := Fin.ext hkr_eq
        obtain ⟨os, hos⟩ := getSecrets_of_avail0_false (coinsOf50 pc kf) (avail kf)
          (by rw [hfin_rC]; exact hav_rC_false (hkr_eq ▸ hklt))
        have hr1 : callStore21 sS wc.total.step avail H pc (fuel + 1) k st1 =
            (CallOutcome21.terminal (if os then .entropyOS else .entropyZero), st1) := by
          dsimp only [callStore21]
          simp only [hklt, ↓reduceDIte]
          change (match getSecrets (coinsOf50 pc kf) (avail kf) with
            | .error os => (CallOutcome21.terminal (if os then .entropyOS else .entropyZero), st1)
            | .ok sec => _) = _
          rw [hos]
        have htrunc : truncateReply (min rC (k + storeCapFrom ioOk ioNext (fuel + 1) (availState st1)))
            (outcomeWireReply serialize x pc
              (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).1) = none := by
          have hmin : min rC (k + storeCapFrom ioOk ioNext (fuel + 1) (availState st1)) = k := by omega
          rw [hmin]
          cases ho : (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).1 with
          | published k' p =>
            have hge := (callStore21_published_bounds sM modelNonceStore_total.step
              (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1 k' p hk ho).1
            simp only [outcomeWireReply, truncateReply, show ¬ (k' < k) by omega, ↓reduceIte]
          | exhausted | invalidPublic | invalidVariant | terminal _ => rfl
        have hused : usedReservations (rC - k) (storeCapFrom ioOk ioNext (fuel + 1) (availState st1))
            (match outcomeWireReply serialize x pc
              (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).1 with
            | some (pub, k') => some (pub, k' - k) | none => none) = 0 := by
          have hsub0 : rC - k = 0 := by omega
          rw [hsub0]
          cases outcomeWireReply serialize x pc
              (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).1 with
          | none => simp [usedReservations]
          | some pk => simp [usedReservations]
        dsimp only
        rw [hr1, htrunc, hused]
        exact ⟨rfl, rfl, hsub1, hM_seen⟩
      · have hk_lt_rC : k < rC := by omega
        obtain ⟨sec, hg_S, hg_A, hsec_n⟩ := hget_ok kf hk_lt_rC
        have hn1 : sec.nonce ∉ seen st1 := by rw [hsec_n]; exact hf1 kf le_rfl
        have hn2 : sec.nonce ∉ pairStoreSeen ms1 := by rw [hsec_n]; exact hf2 kf le_rfl
        have hstep_b : (wc.total.step st1 (answer H (ExtraFrame.statement sS.publicInput.pubBytes)) sec.nonce).1 =
            ioOk (availState st1) := wc.fresh_step st1 _ sec.nonce hn1
        have hstep_u : availState (wc.total.step st1 (answer H (ExtraFrame.statement sS.publicInput.pubBytes)) sec.nonce).2 =
            ioNext (availState st1) := wc.fresh_avail st1 _ sec.nonce hn1
        have hn_mem : sec.nonce ∈ batchNonces pc := by
          rw [hsec_n]; exact Finset.mem_image.mpr ⟨kf, Finset.mem_univ _, rfl⟩
        have hsub1' : seen (wc.total.step st1 (answer H (ExtraFrame.statement sS.publicInput.pubBytes)) sec.nonce).2 ⊆
            seen st ∪ batchNonces pc :=
          (wc.seen_mono st1 _ sec.nonce).trans fun y hy =>
            (Finset.mem_insert.mp hy).elim (fun h => h ▸ Finset.mem_union_right _ hn_mem) (fun h => hsub1 h)
        cases hio : ioOk (availState st1) with
        | false =>
          have hsC0 : storeCapFrom ioOk ioNext (fuel + 1) (availState st1) = 0 :=
            storeCapFrom_eq_zero_of_false ioOk ioNext fuel (availState st1) hio
          have hr1 : callStore21 sS wc.total.step avail H pc (fuel + 1) k st1 =
              (CallOutcome21.terminal .reservation,
                (wc.total.step st1 (answer H (ExtraFrame.statement sS.publicInput.pubBytes)) sec.nonce).2) := by
            dsimp only [callStore21]
            simp only [hklt, ↓reduceDIte]
            change (match getSecrets (coinsOf50 pc kf) (avail kf) with | .error _ => _ | .ok sec => _) = _
            rw [hg_S]; dsimp only; rw [hstep_b, hio]; rfl
          have htrunc : truncateReply (min rC (k + 0))
              (outcomeWireReply serialize x pc
                (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).1) = none := by
            have hmin : min rC (k + 0) = k := by omega
            rw [hmin]
            cases ho : (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).1 with
            | published k' p =>
              have hge := (callStore21_published_bounds sM modelNonceStore_total.step
                (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1 k' p hk ho).1
              simp only [outcomeWireReply, truncateReply, show ¬ (k' < k) by omega, ↓reduceIte]
            | exhausted | invalidPublic | invalidVariant | terminal _ => rfl
          have hused : usedReservations (rC - k) 0
              (match outcomeWireReply serialize x pc
                (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).1 with
              | some (pub, k') => some (pub, k' - k) | none => none) = 1 := by
            have hnotle : ¬ (rC - k ≤ 0) := by omega
            cases outcomeWireReply serialize x pc
                (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1).1 with
            | none => simp [usedReservations, hnotle]
            | some pk => simp [usedReservations, hnotle]
          dsimp only
          rw [hr1, hsC0, htrunc, hused]
          exact ⟨rfl, by simpa only [Function.iterate_one] using hstep_u, hsub1', hM_seen⟩
        | true =>
          have hsC_eq : storeCapFrom ioOk ioNext (fuel + 1) (availState st1) =
              1 + storeCapFrom ioOk ioNext fuel (ioNext (availState st1)) :=
            storeCapFrom_succ_of_true ioOk ioNext fuel (availState st1) hio
          have hm_b : (modelNonceStore_total.step ms1 (answer H (ExtraFrame.statement sM.publicInput.pubBytes)) sec.nonce).1 = true :=
            modelNonceStore_contract.fresh_step ms1 _ sec.nonce hn2
          have hsub2' : pairStoreSeen (modelNonceStore_total.step ms1 (answer H (ExtraFrame.statement sM.publicInput.pubBytes)) sec.nonce).2 ⊆
              pairStoreSeen ms ∪ batchNonces pc :=
            (modelNonceStore_contract.seen_mono ms1 _ sec.nonce).trans fun y hy =>
              (Finset.mem_insert.mp hy).elim (fun h => h ▸ Finset.mem_union_right _ hn_mem) (fun h => hsub2 h)
          have hatt : attemptCode21 (withCoins50 sS pc) k [] = attemptCode21 (withCoins50 sM pc) k [] :=
            hatt_eq kf hk_lt_rC
          set st2 := (wc.total.step st1 (answer H (ExtraFrame.statement sS.publicInput.pubBytes)) sec.nonce).2
          set ms2 := (modelNonceStore_total.step ms1 (answer H (ExtraFrame.statement sM.publicInput.pubBytes)) sec.nonce).2
          have hstep1 : callStore21 sS wc.total.step avail H pc (fuel + 1) k st1 =
              match (eval H (attemptCode21 (withCoins50 sM pc) k [])).2.outcome with
              | .published p => (.published k p, st2)
              | .terminal why => (.terminal why, st2)
              | .refused _ => callStore21 sS wc.total.step avail H pc fuel (k + 1) st2 := by
            dsimp only [callStore21]
            simp only [hklt, ↓reduceDIte]
            change (match getSecrets (coinsOf50 pc kf) (avail kf) with | .error _ => _ | .ok sec => _) = _
            rw [hg_S]; dsimp only; rw [hstep_b, hio]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hatt]
            rfl
          have hstep2 : callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc (fuel + 1) k ms1 =
              match (eval H (attemptCode21 (withCoins50 sM pc) k [])).2.outcome with
              | .published p => (.published k p, ms2)
              | .terminal why => (.terminal why, ms2)
              | .refused _ => callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc fuel (k + 1) ms2 := by
            dsimp only [callStore21]
            simp only [hklt, ↓reduceDIte]
            change (match getSecrets (coinsOf50 pc kf) (A kf.val) with | .error _ => _ | .ok sec => _) = _
            rw [hg_A]; dsimp only; rw [hm_b]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl
          dsimp only
          rw [hstep1, hstep2]
          cases ho : (eval H (attemptCode21 (withCoins50 sM pc) k [])).2.outcome with
          | terminal why =>
            exact absurd ho (hnoTerm kf sec hk_lt_rC hg_A why)
          | published p =>
            have hk_lt_cap : k < min rC (k + storeCapFrom ioOk ioNext (fuel + 1) (availState st1)) := by
              rw [hsC_eq]; omega
            have h0_lt_cap' : 0 < min (rC - k) (storeCapFrom ioOk ioNext (fuel + 1) (availState st1)) := by
              rw [hsC_eq]; omega
            simp only [outcomeWireReply, truncateReply, hk_lt_cap, ↓reduceIte,
              usedReservations, Nat.sub_self, h0_lt_cap', Nat.zero_add, Function.iterate_one]
            exact ⟨trivial, hstep_u, hsub1', hsub2'⟩
          | refused _ =>
            have hih := ih (k + 1) st2 ms2 (by omega) (by omega)
              (by
                intro j hj hm
                rcases Finset.mem_insert.mp (wc.seen_mono st1 _ sec.nonce hm) with heq | hm'
                · exact hfresh.2 j kf (by intro h; subst h; dsimp only [kf] at hj; omega) (heq.trans hsec_n)
                · exact hf1 j (by omega) hm')
              (by
                intro j hj hm
                rcases Finset.mem_insert.mp (modelNonceStore_contract.seen_mono ms1 _ sec.nonce hm) with heq | hm'
                · exact hfresh.2 j kf (by intro h; subst h; dsimp only [kf] at hj; omega) (heq.trans hsec_n)
                · exact hf2 j (by omega) hm')
              hsub1' hsub2'
            dsimp only at hih
            rw [hstep_u] at hih
            have hcap_eq : min rC (k + storeCapFrom ioOk ioNext (fuel + 1) (availState st1)) =
                min rC (k + 1 + storeCapFrom ioOk ioNext fuel (ioNext (availState st1))) := by
              rw [hsC_eq]; omega
            refine ⟨hcap_eq ▸ hih.1, ?_, hih.2.2.1, hih.2.2.2⟩
            rw [hih.2.1, ← Function.iterate_succ_apply ioNext _ (availState st1)]
            congr 1
            rw [hsC_eq]
            set sC2 := storeCapFrom ioOk ioNext fuel (ioNext (availState st1))
            have hsC2_le : sC2 ≤ fuel := storeCapFrom_le ioOk ioNext fuel (ioNext (availState st1))
            cases hr2 : (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc fuel (k + 1) ms2).1 with
            | published k' p =>
              have hge := (callStore21_published_bounds sM modelNonceStore_total.step
                (fun j : Fin 8 => A j.val) H pc fuel (k + 1) ms2 k' p (by omega) hr2).1
              simp only [outcomeWireReply, usedReservations]
              have hlt_iff : (k' - k < min (rC - k) (1 + sC2)) ↔ (k' - (k + 1) < min (rC - (k + 1)) sC2) := by omega
              have hle_iff : (rC - k ≤ 1 + sC2) ↔ (rC - (k + 1) ≤ sC2) := by omega
              by_cases h1 : k' - k < min (rC - k) (1 + sC2)
              · rw [if_pos h1, if_pos (hlt_iff.mp h1)]; omega
              · rw [if_neg h1, if_neg (mt hlt_iff.mpr h1)]
                by_cases h2 : rC - k ≤ 1 + sC2
                · rw [if_pos h2, if_pos (hle_iff.mp h2)]; omega
                · rw [if_neg h2, if_neg (mt hle_iff.mpr h2)]; omega
            | exhausted | invalidPublic | invalidVariant | terminal _ =>
              simp only [outcomeWireReply, usedReservations]
              have hne8 : min (rC - (k + 1)) sC2 ≠ 8 := by omega
              rw [if_neg hne8]
              by_cases h8 : min (rC - k) (1 + sC2) = 8
              · rw [if_pos h8]
                have hk0 : k = 0 := by omega
                have hrC8 : rC = 8 := by omega
                have hsC2_7 : sC2 = 7 := by omega
                simp [hk0, hrC8, hsC2_7]
              · rw [if_neg h8]
                have hle_iff : (rC - k ≤ 1 + sC2) ↔ (rC - (k + 1) ≤ sC2) := by omega
                by_cases h2 : rC - k ≤ 1 + sC2
                · rw [if_pos h2, if_pos (hle_iff.mp h2)]; omega
                · rw [if_neg h2, if_neg (mt hle_iff.mpr h2)]; omega
  have h0 := hloop 8 0 st ms rfl (Nat.zero_le rC)
    (fun j _ hm => hfresh.1 j (Finset.mem_union_left _ hm))
    (fun j _ hm => hfresh.1 j (Finset.mem_union_right _ hm))
    Finset.subset_union_left Finset.subset_union_left
  dsimp only [zS, zM, honestCallStore21, repM, nextAvailState] at h0 ⊢
  rw [hpreS, hpreM]
  simp only [↓reduceIte, Nat.zero_add, Nat.sub_zero] at h0 ⊢
  have hmatch : (match outcomeWireReply serialize x pc
      (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc 8 0 ms).1 with
    | some (pub, k') => some (pub, k')
    | none => none) =
    outcomeWireReply serialize x pc
      (callStore21 sM modelNonceStore_total.step (fun j : Fin 8 => A j.val) H pc 8 0 ms).1 := by
    cases outcomeWireReply serialize x pc _ <;> rfl
  rw [hmatch] at h0
  exact h0

end PTOP.R2L.Fix32
end
