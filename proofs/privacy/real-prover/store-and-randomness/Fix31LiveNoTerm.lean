import Fix31LiveStore
import FixStorePerCall
import SatEpsInstance
import AspisPrivacyCertificate63_69be

/-!
# Fix31LiveNoTerm — Abstract Per-Call Truncation, Exact Availability-State Transition & No-Terminal Lemma

Split out from `Fix31LivePerCall` so that all abstract per-call theory (zero `CompiledPayment` /
`rowOf` unfolding) compiles in a small, low-RSS module:
1. `aCap`, `storeCapFrom`, `truncateReply`, `usedReservations`, `nextAvailState`, `zeroState`,
   `BatchNonZeroTape0`, `getSecrets_of_avail0_true`, `getSecrets_of_avail0_false`.
2. `attemptCode21_allSlots_ne_terminal`: on any valid compiled payment row (`WitnessValid` +
   `allocation_total_added`) with `getSecrets = .ok sec` and `store = []`, `attemptCode21`
   with `helperAllSlots23` and `realModelNonDegenerateCheck` NEVER returns `.terminal tag`.
3. `attemptCode21_congr_data`: changing only `s.data` outside index `k` preserves `attemptCode21 s k`.
4. `honestCallStore21_truncate_and_avail`: abstract per-call truncation and exact availability-state
   transition for ANY `WalletStoreContractLive` store and ANY per-call mid-retry RNG cap `rngCap`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

noncomputable section
namespace PTOP.R2L.Fix31Live

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeCheckZero
open PTOP.ComposeTerminal31P PTOP.ComposeInstance43P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall V1Close
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.PublicSampler ManySpend.PublicProvider
open PTOP.R2L PTOP.R2L.Repair PTOP.R2L.Asm3 PTOP.R2L.FixStore

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  PVSim.Causal.materialCode PVSim.Causal.afterPrelude614m
  PVSim.Causal.honestCallGuarded21

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Availability Caps, Reply Truncation & Exact Reservation-Count Transition -/

/-- First index `k` in `[start, start + fuel)` where `p k = false`, or `start + fuel` if all true. -/
def firstFalseFrom (p : Nat → Bool) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if p k then firstFalseFrom p fuel (k + 1) else k

theorem firstFalseFrom_le (p : Nat → Bool) :
    ∀ fuel k, firstFalseFrom p fuel k ≤ k + fuel
  | 0, _ => le_rfl
  | fuel + 1, k => by
    unfold firstFalseFrom
    split
    · have h := firstFalseFrom_le p fuel (k + 1); omega
    · omega

theorem firstFalseFrom_true (p : Nat → Bool) :
    ∀ fuel k j, k ≤ j → j < firstFalseFrom p fuel k → p j = true
  | 0, _, _, h1, h2 => by unfold firstFalseFrom at h2; omega
  | fuel + 1, k, j, h1, h2 => by
    unfold firstFalseFrom at h2
    split at h2
    · rename_i hpk
      by_cases hjk : j = k
      · subst hjk; exact hpk
      · exact firstFalseFrom_true p fuel (k + 1) j (by omega) h2
    · omega

theorem firstFalseFrom_false (p : Nat → Bool) :
    ∀ fuel k, firstFalseFrom p fuel k < k + fuel → p (firstFalseFrom p fuel k) = false
  | 0, _, h => by unfold firstFalseFrom at h; omega
  | fuel + 1, k, h => by
    unfold firstFalseFrom at h ⊢
    by_cases hpk : p k = true
    · rw [if_pos hpk] at h ⊢
      exact firstFalseFrom_false p fuel (k + 1) (by omega)
    · rw [if_neg hpk] at h ⊢
      exact Bool.eq_false_iff.mpr hpk

/-- First attempt index `k < 8` where `A k 0 = false`, or `8` if `A k 0 = true` for all `k < 8`. -/
def aCap (A : Nat → Fin 16 → Bool) : Nat :=
  firstFalseFrom (fun k => A k 0) 8 0

theorem aCap_le_8 (A : Nat → Fin 16 → Bool) : aCap A ≤ 8 := by
  simpa [aCap] using firstFalseFrom_le (fun k => A k 0) 8 0

theorem aCap_true (A : Nat → Fin 16 → Bool) {k : Nat} (hk : k < aCap A) : A k 0 = true :=
  firstFalseFrom_true (fun j => A j 0) 8 0 k (Nat.zero_le k) hk

theorem aCap_false (A : Nat → Fin 16 → Bool) (hlt : aCap A < 8) : A (aCap A) 0 = false := by
  simpa [aCap] using firstFalseFrom_false (fun j => A j 0) 8 0 (by simpa [aCap] using hlt)

/-- Number of consecutive fresh reservations accepted starting from availability state `u`,
capped at `m`. -/
def storeCapFrom {U : Type} (ioOk : U → Bool) (ioNext : U → U) : Nat → U → Nat
  | 0, _ => 0
  | m + 1, u => if ioOk u then 1 + storeCapFrom ioOk ioNext m (ioNext u) else 0

theorem storeCapFrom_le {U : Type} (ioOk : U → Bool) (ioNext : U → U) :
    ∀ m u, storeCapFrom ioOk ioNext m u ≤ m
  | 0, _ => le_rfl
  | m + 1, u => by
    unfold storeCapFrom
    split
    · have h := storeCapFrom_le ioOk ioNext m (ioNext u); omega
    · omega

theorem storeCapFrom_eq_zero_of_false {U : Type} (ioOk : U → Bool) (ioNext : U → U)
    (m : Nat) (u : U) (hf : ioOk u = false) :
    storeCapFrom ioOk ioNext (m + 1) u = 0 := by
  simp [storeCapFrom, hf]

theorem storeCapFrom_succ_of_true {U : Type} (ioOk : U → Bool) (ioNext : U → U)
    (m : Nat) (u : U) (ht : ioOk u = true) :
    storeCapFrom ioOk ioNext (m + 1) u = 1 + storeCapFrom ioOk ioNext m (ioNext u) := by
  simp [storeCapFrom, ht]

/-- Pure truncation of a wire reply `Reply Wire = Option (Publication × Nat)` to attempts
strictly below `cap`. -/
def truncateReply (cap : Nat) : Reply Wire → Reply Wire
  | some (pub, k) => if k < cap then some (pub, k) else none
  | none => none

/-- Exact number of store reservations made by an `Allowed` call with effective RNG cap
`rC ≤ 8`, store cap `sC ≤ 8`, and live-model reply `rep : Reply Wire`. -/
def usedReservations (rC sC : Nat) (rep : Reply Wire) : Nat :=
  let cap := min rC sC
  match rep with
  | some (_, k) =>
      if k < cap then k + 1
      else if rC ≤ sC then rC
      else sC + 1
  | none =>
      if cap = 8 then 8
      else if rC ≤ sC then rC
      else sC + 1

/-- Deterministic update of the store availability state `u : U` after an `Allowed` call. -/
def nextAvailState {U : Type} (ioNext : U → U) (rC sC : Nat) (rep : Reply Wire) (u : U) : U :=
  ioNext^[usedReservations rC sC rep] u

/-! ## 2. Non-Zero First-Slot Secrets & `getSecrets` Lemmas -/

/-- All-zero 256-bit state (`fun _ => 0`). -/
def zeroState : State := fun _ => 0

theorem nonzero_iff_ne_zeroState (s : State) : nonzero s ↔ s ≠ zeroState := by
  constructor
  · rintro ⟨i, hi⟩ h
    exact hi (congrFun h i)
  · intro hne
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, hi⟩

/-- All 8 attempts of `pc : PC50` have nonzero nonce and nonzero first private tape slot `0`. -/
def BatchNonZeroTape0 (pc : PC50) : Prop :=
  ∀ k : Fin 8,
    nonzero (publicCoins pc k.val).1 ∧
    nonzero ((coinsOf50 pc k).2 0).1 ∧
    nonzero ((coinsOf50 pc k).2 0).2

theorem getSecrets_of_avail0_true (c : Coins) (avail : Fin 16 → Bool)
    (hav0 : avail 0 = true)
    (hn : nonzero c.1) (h1 : nonzero (c.2 0).1) (h2 : nonzero (c.2 0).2) :
    getSecrets c avail = .ok ⟨c.1, (c.2 0).1, (c.2 0).2⟩ := by
  unfold getSecrets
  rw [ite_eq_left_iff.mpr (fun h => absurd hn h)]
  have hfin : List.finRange 16 = (0 : Fin 16) :: (List.finRange 16).tail := by decide
  rw [hfin]
  simp only [entropy, hav0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2, and_self]

theorem getSecrets_of_avail0_false (c : Coins) (avail : Fin 16 → Bool)
    (hav0 : avail 0 = false) :
    ∃ os, getSecrets c avail = .error os := by
  unfold getSecrets
  split
  · have hfin : List.finRange 16 = (0 : Fin 16) :: (List.finRange 16).tail := by decide
    rw [hfin]
    exact ⟨true, by simp [entropy, hav0]⟩
  · exact ⟨false, rfl⟩

/-! ## 3. No Terminal Exits on Valid Compiled Payment Attempts (`helperAllSlots23` + `quickNDModel`) -/

theorem attemptCode21_ne_env_terminal {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (sec : Secrets)
    (hg : getSecrets (s.data k).coins (s.data k).available = .ok sec)
    (tag : Terminal21)
    (htag : tag = .entropyOS ∨ tag = .entropyZero ∨ tag = .reservation) :
    (eval H (attemptCode21 s k [])).2.outcome ≠ .terminal tag := by
  intro hout
  have henv := env_exit43 H k [] tag htag hout
  simp only [environment31, hg, List.not_mem_nil, false_and, exists_false, ↓reduceIte] at henv
  cases henv

theorem attemptCode21_allSlots_ne_checked {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (g4 ndCheck : PublicChallenges7 → Bool) (j : Fin m)
    (hvalid : WitnessValid pivot (rows j).protocol.g (rows j).protocol.base
      (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
      (rows j).protocol.terminal (rows j).publicInput (rows j).witness)
    (halloc : allocation_total_added (rows j).aw (rows j).ae)
    (pc : PC50) (H : Hash) (k : Nat) (store : Store)
    (tag : Terminal21) (checked : arithmeticClass31 tag) :
    let sModel := { rowQuickInputAllSlots rows g4 j with publicCheck := ndCheck }
    (eval H (attemptCode21 (withCoins50 sModel pc) k store)).2.outcome ≠ .terminal tag := by
  intro sModel
  let row := rows j
  let P := row.protocol
  let R := canonicalRep22 P.base P.words P.tower
  apply attempt_no_checked_of_arithmetic_clear (withCoins50 sModel pc) rfl
  · intro lam chi
    exact helperAllSlots23_ne_publicError pivot P.g (protocolLayout P) R
      row.witness.pre row.witness.index row.witness.variant lam chi
  · intro ready lam chi raw hh
    have hh23 : helper23 pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant lam chi = .ok raw :=
      helperAllSlots23_ok_imp_helper23_ok pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant lam chi raw hh
    obtain ⟨hs, hp, hl⟩ := eps_padding_length pivot P.g P.base (protocolLayout P) P.words P.tower
      P.ext row.witness.pre row.witness.index row.witness.variant P.terminal
      row.witness.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
      realModelEarlyGuard P.traceGuard g4 row.aw row.ae hvalid ready lam chi raw hh23
    exact ⟨hs, hp, hl, eps_helper_total pivot P.g P.base (protocolLayout P) P.words P.tower
      P.ext row.witness.pre row.witness.index row.witness.variant P.terminal
      row.witness.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
      realModelEarlyGuard P.traceGuard g4 row.aw row.ae hvalid _ _ _ _ _ hh23 hp⟩
  · intro mat alpha hc hl
    obtain ⟨raw, hraw⟩ := hc
    have hc23 : ∃ raw', helper23 pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant mat.semantic.lambda mat.semantic.chi = .ok raw' :=
      ⟨raw, helperAllSlots23_ok_imp_helper23_ok pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant _ _ raw hraw⟩
    have hb := eps_boundaries pivot P.g P.base (protocolLayout P) P.words P.tower
      P.ext row.witness.pre row.witness.index row.witness.variant P.terminal
      row.witness.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
      realModelEarlyGuard P.traceGuard g4 row.aw row.ae hvalid mat alpha hc23 hl
    change decide (boundaryValue23 P.g R _ = R _) = true
    exact decide_eq_true hb
  · intro mat alpha hc hl
    obtain ⟨raw, hraw⟩ := hc
    have hc23 : ∃ raw', helper23 pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant mat.semantic.lambda mat.semantic.chi = .ok raw' :=
      ⟨raw, helperAllSlots23_ok_imp_helper23_ok pivot P.g (protocolLayout P) R
        row.witness.pre row.witness.index row.witness.variant _ _ raw hraw⟩
    have ht := eps_terminal_equality pivot P.g P.base (protocolLayout P) P.words P.tower
      P.ext row.witness.pre row.witness.index row.witness.variant P.terminal
      row.witness.data row.publicInput row.wallet.history P.domain P.queryPoint P.foldPoint
      realModelEarlyGuard P.traceGuard g4 row.aw row.ae hvalid mat alpha hc23 hl
    change decide (oracle23 P.g R P.terminal _ _ = R _) = true
    exact decide_eq_true ht
  · intro mat kappa
    simp only [withCoins50, sModel, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
      PTOP.ComposeFinal52P.I52, instance23, arithmetic523, halloc.1 mat kappa,
      ite_true, ne_eq, reduceCtorEq, not_false_eq_true]
  · intro q
    simp only [withCoins50, sModel, rowQuickInputAllSlots, rowQuickInput, ManySpend.input,
      PTOP.ComposeFinal52P.I52, instance23, arithmetic523, halloc.2 q,
      ite_true, ne_eq, reduceCtorEq, not_false_eq_true]
  · exact checked

/-- Combined no-terminal theorem: on any valid compiled payment row with `getSecrets = .ok sec`
and empty store `[]`, `attemptCode21` NEVER returns `.terminal tag` for ANY `tag : Terminal21`. -/
theorem attemptCode21_allSlots_ne_terminal {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (g4 ndCheck : PublicChallenges7 → Bool) (j : Fin m)
    (hvalid : WitnessValid pivot (rows j).protocol.g (rows j).protocol.base
      (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
      (rows j).protocol.terminal (rows j).publicInput (rows j).witness)
    (halloc : allocation_total_added (rows j).aw (rows j).ae)
    (pc : PC50) (H : Hash) (k : Nat) (sec : Secrets)
    (hg : getSecrets ((withCoins50 { rowQuickInputAllSlots rows g4 j with publicCheck := ndCheck } pc).data k).coins
      ((withCoins50 { rowQuickInputAllSlots rows g4 j with publicCheck := ndCheck } pc).data k).available = .ok sec)
    (tag : Terminal21) :
    let sModel := { rowQuickInputAllSlots rows g4 j with publicCheck := ndCheck }
    (eval H (attemptCode21 (withCoins50 sModel pc) k [])).2.outcome ≠ .terminal tag := by
  intro sModel
  cases tag with
  | entropyOS => exact attemptCode21_ne_env_terminal H (withCoins50 sModel pc) k sec hg _ (Or.inl rfl)
  | entropyZero => exact attemptCode21_ne_env_terminal H (withCoins50 sModel pc) k sec hg _ (Or.inr (Or.inl rfl))
  | reservation => exact attemptCode21_ne_env_terminal H (withCoins50 sModel pc) k sec hg _ (Or.inr (Or.inr rfl))
  | helperPublic | padding | helperLength | helperSum | boundary _ | terminal
  | weightsAllocation | evaluationAllocation =>
    exact attemptCode21_allSlots_ne_checked rows g4 ndCheck j hvalid halloc pc H k [] _ trivial

/-- Generic congruence: if two `CallInputs21` differ only in `.data` and agree at `.data k`,
then `attemptCode21` at attempt `k` is identical. -/
theorem attemptCode21_congr_data {C D : Type} (s : CallInputs21 C D)
    (d' : Nat → AttemptData) (k : Nat) (hk : d' k = s.data k) (store : Store) :
    attemptCode21 { s with data := d' } k store = attemptCode21 s k store := by
  have hpad : padding21 { s with data := d' } = padding21 s := rfl
  have hfin : ∀ d pad rs o, finishAttempt21 { s with data := d' } d pad rs o = finishAttempt21 s d pad rs o :=
    fun _ _ _ _ => rfl
  unfold attemptCode21
  dsimp only [attemptData7, backbone21]
  simp only [hk, hpad, hfin]

/-! ## 4. Core Per-Call Truncation & Availability-State Theorem -/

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

/-- **Core Per-Call Truncation & Availability-State Theorem**:
Compares a real call with arbitrary `WalletStoreContractLive` store `stStore` and per-call
mid-retry RNG availability `avail` (matching base `A` below `rngCap`, failing at `rngCap`)
against the live reference model call (`modelNonceStore` with `A`). -/
theorem honestCallStore21_truncate_and_avail {C D S U : Type}
    (sS sM : CallInputs21 C D)
    (hpub_eq : sS.publicInput = sM.publicInput)
    (stStore : StateOnlyMaskNonceStore S) (seen : S → Finset State)
    (availState : S → U) (ioOk : U → Bool) (ioNext : U → U)
    (wc : WalletStoreContractLive stStore seen availState ioOk ioNext)
    (A : Nat → Fin 16 → Bool)
    (rngCap : Nat)
    (avail : Fin 8 → Fin 16 → Bool)
    (havBelow : ∀ k : Fin 8, k.val < rngCap → avail k = A k.val)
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
      avail k = A k.val ∧
      ∃ sec, getSecrets (coinsOf50 pc k) (A k.val) = .ok sec ∧ sec.nonce = (publicCoins pc k.val).1 := by
    intro k hk
    have hk_rng : k.val < rngCap := lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hk_a : k.val < aCap A := lt_of_lt_of_le hk (Nat.min_le_right _ _)
    have hav_k : avail k = A k.val := havBelow k hk_rng
    have hA0 : A k.val 0 = true := aCap_true A hk_a
    obtain ⟨hn, h1, h2⟩ := hnz k
    have hc1 : (coinsOf50 pc k).1 = (publicCoins pc k.val).1 := by
      simp [publicCoins, Nat.mod_eq_of_lt k.isLt]
    have hg := getSecrets_of_avail0_true (coinsOf50 pc k) (A k.val) hA0 (hc1 ▸ hn) h1 h2
    exact ⟨hav_k, _, hg, hc1⟩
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
        obtain ⟨hav_k, sec, hg_A, hsec_n⟩ := hget_ok kf hk_lt_rC
        have hg_S : getSecrets (coinsOf50 pc kf) (avail kf) = .ok sec := by rw [hav_k]; exact hg_A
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

#print axioms attemptCode21_allSlots_ne_terminal
#print axioms honestCallStore21_truncate_and_avail

end PTOP.R2L.Fix31Live
end
