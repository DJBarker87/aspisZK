import PlatformWord
import CpLinkComposedFinal
import AspisRefusalFinalG36

/-! # Composed Emitted Core-Prover Completeness Bound with G36 Closure (`CpLinkComposedG36`)

Closes ALL algebraic guard inputs (`a₀ / hGuard3Wit`, `pG4d / hG4d`) using
`AspisG36.Final.real_perAttempt_refusal_bound_g36` (`failFrac ≤ 481 / 1000`),
discharging:
- `hpole` via `CpLinkPole.realPole_card_le c`,
- `hpole_imp` via `CpLinkPole.rowOf_helper_activePole_iff` (real compiled payment's `helperAllSlots23`),
- `hextra_imp` via `CpLinkPole.realModelEarlyGuard_false_iff` (real compiled payment's `extraMaskOk`),
- `hTransport` via `AspisCPT.Final.honestCall21_exhausted_prob_le` / `callCode21_exhausted_prob_le`,
- `hCallRef` via `R2LRepairJoinTarget.emitted_retrying_equals_model_quick_allSlots`.

Explicit rational upper bounds (zero open guard terms):
- Per attempt (clean prior table `S.card ≤ 7 * 3552902`):
  `perAttemptG36Exact ≤ 489 / 1000 < 49 / 100`.
- Eight attempts (shared oracle, **first call of a fresh wallet**, empty store `[]` & empty oracle
  table `fun _ => none`):
  `eightAttemptG36Exact ≤ 33 / 10000 < 4 / 1000`.
- Prior-state generalization (`emitted_retrying_priorState_complete_g36_of_rows`):
  for any prior wallet state `(store, t, S)` satisfying `TableBounded t S`, `NoBadTable t`,
  `NoUnreservedPrecommit ... store S`, and `S.card ≤ M_prior`.

32-bit compliant: no `System.Platform.numBits = 64`, no unfolding of `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Quick PTOP.QuickObligations
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.GuardModel AspisG33.Generic AspisG33.Pin3 AspisG34.Generic AspisG34.Pin3 AspisG34.G4a AspisG35.Tail AspisG35.Final
open AspisG36.Final
open FieldInstance54

attribute [local instance high] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal
  CpLink.realPole PVSim.Causal.attemptCode21 PVSim.Causal.honestCall21 PVSim.Causal.honestCallGuarded21

/-! ## 1. Unconditional G36 Uniform Bounds & Non-Vacuity on `realPole c` -/

/-- Unconditional per-attempt uniform refusal bound on `Refused fallback (realPole c)` (`≤ 481 / 1000`). -/
theorem realPole_g36_perAttempt_bound
    (c : CompiledPayment) (fallback : QM31 × QM31) :
    failFrac (Refused fallback (realPole c)) ≤ (481 : NNRat) / 1000 :=
  real_perAttempt_refusal_bound_g36 fallback (realPole c) (realPole_card_le c)

/-- Unconditional 8-attempt uniform-product refusal bound on `Refused fallback (realPole c)`. -/
theorem realPole_g36_eightAttempt_uniform_bound
    (c : CompiledPayment) (fallback : QM31 × QM31) :
    failFrac (fun xs : Fin 8 → AttemptChallenge => ∀ k : Fin 8, Refused fallback (realPole c) (xs k)) ≤
      ((481 : NNRat) / 1000) ^ 8 :=
  real_eightAttempt_refusal_bound_g36 fallback (realPole c) (realPole_card_le c)

/-- Unconditional algebraic non-vacuity: for every compiled payment `c` and fallback,
there exists a real challenge passing every algebraic guard of `Refused fallback (realPole c)`. -/
theorem realPole_g36_exists_passing_challenge
    (c : CompiledPayment) (fallback : QM31 × QM31) :
    ∃ x : AttemptChallenge, ¬ Refused fallback (realPole c) x :=
  exists_passing_challenge_g36 fallback (realPole c) (realPole_card_le c)

/-! ## 2. Exact & Explicit Rational Bounds (Per-Attempt and 8-Attempt Shared Oracle) -/

/-- Exact per-attempt refusal probability upper bound with prior-query budget `M`. -/
def perAttemptG36Exact (M : ℕ) : ℚ :=
  transportC_pin3 * ((481 : ℚ) / 1000 + rareCircleMass) +
    rareExhaustionMass + deltaColl_attempt M

/-- Exact 8-attempt shared-oracle exhaustion upper bound with prior-query budget `M`. -/
def eightAttemptG36Exact (M : ℕ) : ℚ :=
  perAttemptG36Exact M ^ 8 + sharedOracleTail

theorem perAttemptG36Exact_nonneg (M : ℕ) : (0 : ℚ) ≤ perAttemptG36Exact M := by
  unfold perAttemptG36Exact rareCircleMass rareExhaustionMass deltaColl_attempt
  have hc : (0 : ℚ) ≤ transportC_pin3 := transportC_pin3_nonneg
  have h1 : (0 : ℚ) ≤ (481 : ℚ) / 1000 + 2 * (P : ℚ) ^ 2 / (P : ℚ) ^ 4 := by
    unfold P; positivity
  have h2 : (0 : ℚ) ≤ transportC_pin3 * ((481 : ℚ) / 1000 + 2 * (P : ℚ) ^ 2 / (P : ℚ) ^ 4) :=
    mul_nonneg hc h1
  positivity

theorem rareCircleMass_le : rareCircleMass ≤ (1 : ℚ) / 10 ^ 18 := by
  unfold rareCircleMass P
  norm_num

theorem rareExhaustionMass_le : rareExhaustionMass ≤ (1 : ℚ) / 10 ^ 20 := by
  unfold rareExhaustionMass
  have h496 : (2 : ℚ) ^ 100 ≤ (2 : ℚ) ^ 496 :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h454 : (2 : ℚ) ^ 100 ≤ (2 : ℚ) ^ 454 :=
    pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hpos : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have h1 : (21345 : ℚ) / (2 : ℚ) ^ 496 ≤ (21345 : ℚ) / (2 : ℚ) ^ 100 :=
    div_le_div_of_nonneg_left (by norm_num) hpos h496
  have h2 : (4096 : ℚ) / (2 : ℚ) ^ 496 ≤ (4096 : ℚ) / (2 : ℚ) ^ 100 :=
    div_le_div_of_nonneg_left (by norm_num) hpos h496
  have h3 : (1 : ℚ) / (2 : ℚ) ^ 454 ≤ (1 : ℚ) / (2 : ℚ) ^ 100 :=
    div_le_div_of_nonneg_left (by norm_num) hpos h454
  have h4 : (21345 : ℚ) / (2 : ℚ) ^ 100 + (4096 : ℚ) / (2 : ℚ) ^ 100 +
      (1 : ℚ) / (2 : ℚ) ^ 100 ≤ (1 : ℚ) / 10 ^ 20 := by norm_num
  linarith

theorem deltaColl_attempt_fresh_le : deltaColl_attempt (7 * 3552902) ≤ (1 : ℚ) / 10 ^ 60 := by
  unfold deltaColl_attempt
  norm_num

theorem sharedOracleTail_le : sharedOracleTail ≤ (1 : ℚ) / 10 ^ 60 := by
  unfold sharedOracleTail
  norm_num

/-- Explicit rational per-attempt upper bound for a fresh wallet (`M = 7 * 3552902`):
`perAttemptG36Exact (7 * 3552902) ≤ 489 / 1000` (hence `< 49 / 100`). -/
theorem perAttemptG36Exact_fresh_le : perAttemptG36Exact (7 * 3552902) ≤ (489 : ℚ) / 1000 := by
  unfold perAttemptG36Exact
  have htc : transportC_pin3 ≤ (127 : ℚ) / 125 := AspisCPT.Generic.transportC_pin3_le
  have hrc : rareCircleMass ≤ (1 : ℚ) / 10 ^ 18 := rareCircleMass_le
  have hre : rareExhaustionMass ≤ (1 : ℚ) / 10 ^ 20 := rareExhaustionMass_le
  have hdc : deltaColl_attempt (7 * 3552902) ≤ (1 : ℚ) / 10 ^ 60 := deltaColl_attempt_fresh_le
  have hsum : (481 : ℚ) / 1000 + rareCircleMass ≤ (481 : ℚ) / 1000 + 1 / 10 ^ 18 := by linarith
  have hsum0 : (0 : ℚ) ≤ (481 : ℚ) / 1000 + rareCircleMass := by
    unfold rareCircleMass P; positivity
  have hmul : transportC_pin3 * ((481 : ℚ) / 1000 + rareCircleMass) ≤
      (127 : ℚ) / 125 * ((481 : ℚ) / 1000 + 1 / 10 ^ 18) :=
    mul_le_mul htc hsum hsum0 (by norm_num)
  linarith

theorem perAttemptG36Exact_fresh_lt : perAttemptG36Exact (7 * 3552902) < (49 : ℚ) / 100 :=
  lt_of_le_of_lt perAttemptG36Exact_fresh_le (by norm_num)

/-- Explicit rational 8-attempt shared-oracle upper bound for a fresh wallet:
`eightAttemptG36Exact (7 * 3552902) ≤ 33 / 10000` (hence `< 4 / 1000`). -/
theorem eightAttemptG36Exact_fresh_le : eightAttemptG36Exact (7 * 3552902) ≤ (33 : ℚ) / 10000 := by
  unfold eightAttemptG36Exact
  have hpow : perAttemptG36Exact (7 * 3552902) ^ 8 ≤ ((489 : ℚ) / 1000) ^ 8 :=
    pow_le_pow_left₀ (perAttemptG36Exact_nonneg _) perAttemptG36Exact_fresh_le 8
  have htail : sharedOracleTail ≤ (1 : ℚ) / 10 ^ 60 := sharedOracleTail_le
  have hnum : ((489 : ℚ) / 1000) ^ 8 + (1 : ℚ) / 10 ^ 60 ≤ (33 : ℚ) / 10000 := by norm_num
  linarith

theorem eightAttemptG36Exact_fresh_lt : eightAttemptG36Exact (7 * 3552902) < (4 : ℚ) / 1000 :=
  lt_of_le_of_lt eightAttemptG36Exact_fresh_le (by norm_num)

/-! ## 3. Discharged Per-Attempt & 8-Attempt Shared-Oracle Bounds on `attemptInput c pc` -/

/-- **Per-attempt refusal probability bound on `attemptInput c pc`** (with `hpole`, `hpole_imp`,
`hextra_imp`, and G36 guard bounds ALL discharged):
for any clean prior oracle table `(t, S)` with `S.card ≤ M` and `NoUnreservedPrecommit`,
the per-attempt refusal probability is `≤ perAttemptG36Exact M`. -/
theorem attemptCode21_attemptInput_refusal_prob_g36_le
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive : ActiveRowMasksReturned)
    (c : CompiledPayment) (htg : c.effects.traceGuard = realModelTraceGuard)
    (fallback : QM31 × QM31) (pc : PC50)
    (k : Nat) (store : Store) (t : Table Bytes State) (S : Finset Bytes) (M : ℕ)
    (ht : AspisCPT.Samplers.TableBounded t S) (hSM : S.card ≤ M)
    (hpre : AspisCPT.Final.NoUnreservedPrecommit (attemptInput c pc).publicInput.pubBytes
      (attemptInput c pc).variant store S) :
    lazyMean (attemptCode21 (attemptInput c pc) k store) t
      (fun v => ind (AspisCPT.Final.isRefused21 v.2 = true)) ≤
      perAttemptG36Exact M := by
  have hraw := AspisCPT.Final.attemptCode21_refusal_prob_le
    (attemptInput c pc) k store
    (by exact htg) rfl rfl fallback (realPole c)
    (fun lam chi hpole => by
      have h := (rowOf_helper_activePole_iff c realModelGuard4 (realRep.symm lam) (realRep.symm chi)).mp hpole
      simpa only [Equiv.apply_symm_apply] using h)
    (fun x hextra => (realModelEarlyGuard_false_iff R hAny hactive fallback x).mp hextra)
    t S M ht hSM hpre
  have hg36 : (failFrac (Refused fallback (realPole c)) : ℚ) ≤ (481 : ℚ) / 1000 := by
    exact_mod_cast realPole_g36_perAttempt_bound c fallback
  have hc0 : (0 : ℚ) ≤ transportC_pin3 := transportC_pin3_nonneg
  have hmul : transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) ≤
      transportC_pin3 * ((481 : ℚ) / 1000) := mul_le_mul_of_nonneg_left hg36 hc0
  have hrew :
      AspisCPT.Generic.transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
        AspisCPT.Generic.transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) +
        (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 +
        1 / (2 : ℚ) ^ 454 + AspisCPT.Final.deltaColl_attempt M ≤
      perAttemptG36Exact M := by
    change transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
        transportC_pin3 * rareCircleMass +
        (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 +
        1 / (2 : ℚ) ^ 454 + deltaColl_attempt M ≤
      transportC_pin3 * ((481 : ℚ) / 1000 + rareCircleMass) +
        ((21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 + 1 / (2 : ℚ) ^ 454) +
        deltaColl_attempt M
    linarith
  exact le_trans hraw hrew

/-- **8-attempt shared-oracle exhaustion bound from any clean prior wallet state `(store, t, S)`**:
discharges `hpole`, `hpole_imp`, `hextra_imp`, and G36 guards via `callCode21_exhausted_prob_le`. -/
theorem honestCall21_attemptInput_priorState_exhausted_g36_le
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive : ActiveRowMasksReturned)
    (c : CompiledPayment) (htg : c.effects.traceGuard = realModelTraceGuard)
    (fallback : QM31 × QM31) (pc : PC50)
    (store : Store) (t : Table Bytes State) (S : Finset Bytes) (M_prior : ℕ)
    (ht : AspisCPT.Samplers.TableBounded t S)
    (hnb : AspisCPT.Final.NoBadTable t)
    (hpre : AspisCPT.Final.NoUnreservedPrecommit (attemptInput c pc).publicInput.pubBytes
      (attemptInput c pc).variant store S)
    (hSM : S.card ≤ M_prior) :
    lazyMean (honestCall21 (attemptInput c pc) store) t
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (M_prior + 7 * 3552902) := by
  have hcall := AspisCPT.Final.callCode21_exhausted_prob_le
    (attemptInput c pc) (M_prior + 7 * 3552902) (perAttemptG36Exact (M_prior + 7 * 3552902))
    (perAttemptG36Exact_nonneg _)
    (fun k' store' t' S' ht' hS' hpre' =>
      attemptCode21_attemptInput_refusal_prob_g36_le R hAny hactive c htg fallback pc
        k' store' t' S' (M_prior + 7 * 3552902) ht' hS' hpre')
    8 0 store t S ht hnb hpre (by omega)
  unfold honestCall21
  exact hcall

/-- **8-attempt shared-oracle exhaustion bound for the FIRST CALL OF A FRESH WALLET**
(`store = []`, `t = fun _ => none`): exact bound + explicit `< 4 / 1000` (`≤ 33 / 10000`). -/
theorem honestCall21_attemptInput_freshWallet_exhausted_g36_le
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive : ActiveRowMasksReturned)
    (c : CompiledPayment) (htg : c.effects.traceGuard = realModelTraceGuard)
    (fallback : QM31 × QM31) (pc : PC50) :
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  have h0 := honestCall21_attemptInput_priorState_exhausted_g36_le
    R hAny hactive c htg fallback pc [] (fun _ => none) ∅ 0
    AspisCPT.Samplers.tableBounded_empty AspisCPT.Final.noBadTable_empty
    (AspisCPT.Final.noUnreservedPrecommit_empty _ _) (by simp)
  simp only [Nat.zero_add] at h0
  exact ⟨h0, le_trans h0 eightAttemptG36Exact_fresh_le⟩

/-! ## 4. Composed Emitted Core-Prover Completeness (Zero Open Guard Terms) -/

/-- Event that an honest 8-attempt call of the emitted Rust core retrying prover
starting from nonce store `store` returns `.Ok retried` with `retried.proof = compactProofVecOfPublication pub`. -/
def EmittedCallPublishedFromStore
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (store : Store) (H : Hash) : Prop :=
  ∃ (retried : prover.RetriedProof) (st' : Store)
    (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
    (k : Nat) (pub : Publication),
    prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (Asm.callEntropy (fun k : Fin 8 => (c.effects.data k.val).available) failure))
      st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
      transport.Variant.S2 H store (initPublicationSecrets pc) () =
      ok (.Ok retried, st', p', ()) ∧
    (eval H (honestCall21 (attemptInput c pc) store)).2.outcome = .published k pub ∧
    retried.proof = compactProofVecOfPublication pub

/-- **Prior-State Conditioned Emitted Core-Prover Completeness (G36 Closed)**:
for any compiled payment `c` and prior wallet state `(store, t, S)` satisfying `TableBounded t S`,
`NoBadTable t`, `NoUnreservedPrecommit ... store S`, and `S.card ≤ M_prior`,
with `hCallRef`, `hTransport`, `hpole`, `hpole_imp`, `hextra_imp`, and ALL G36 algebraic guards
DISCHARGED (zero open guard terms). -/
theorem emitted_retrying_priorState_complete_g36_of_rows
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (fallback : QM31 × QM31) (pc : PC50)
    (store : Store) (t : Table Bytes State) (S : Finset Bytes) (M_prior : ℕ)
    (ht : AspisCPT.Samplers.TableBounded t S)
    (hnb : AspisCPT.Final.NoBadTable t)
    (hpre : AspisCPT.Final.NoUnreservedPrecommit (attemptInput c pc).publicInput.pubBytes
      (attemptInput c pc).variant store S)
    (hSM : S.card ≤ M_prior)
    (hPrecheck : publicPrecheck21 (attemptInput c pc) = true)
    (hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) store)).2.outcome = .terminal why) :
    (∀ H : Hash,
      ¬ EmittedCallPublishedFromStore c st failure pc store H →
        (eval H (honestCall21 (attemptInput c pc) store)).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) store) t
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (M_prior + 7 * 3552902) := by
  have hactive := activeRowMasksReturned_of_rows platform guard2.toTryReserveContents reserve72
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter
  constructor
  · intro H hnotpub
    have hguard : honestCallGuarded21 (attemptInput c pc) store = honestCall21 (attemptInput c pc) store := by
      unfold honestCallGuarded21
      rw [hPrecheck]; rfl
    have hnoinv := honestCall21_ne_invalid (attemptInput c pc) H store
    cases ho : (eval H (honestCall21 (attemptInput c pc) store)).2.outcome with
    | exhausted => rfl
    | invalidPublic => exact absurd ho hnoinv.1
    | invalidVariant => exact absurd ho hnoinv.2
    | terminal why => exact absurd ⟨why, ho⟩ (hNoTerm H)
    | published k pub =>
        exfalso
        obtain ⟨p', hcall⟩ := emitted_retrying_equals_model_quick_allSlots c st platform
          contents_exact reserve72 hco htz hrange
          sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev
          htry_arr guard2 hRevSpec
          wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg
          failure pc H store
        have ho_g : (eval H (honestCallGuarded21 (attemptInput c pc) store)).2.outcome = .published k pub := by
          rw [hguard]; exact ho
        obtain ⟨retried, st', hres, hproof, _⟩ :=
          emitted_retrying_published_of_model c p' _ pc H store k pub hcall ho_g
        exact hnotpub ⟨retried, st', p', k, pub, hres, ho, hproof⟩
  · exact honestCall21_attemptInput_priorState_exhausted_g36_le
      guard2 (stdIteratorAnyRangeUsize_of_adopted hrange)
      hactive c htg fallback pc store t S M_prior ht hnb hpre hSM

/-- **FIRST CALL OF A FRESH WALLET — Emitted Core-Prover Completeness (G36 Fully Closed)**:
for any compiled payment `c` on the first call of a fresh wallet (empty store `[]`, empty oracle
table `fun _ => none`), with ZERO open algebraic guard terms (`a₀/hGuard3Wit`, `pG4d/hG4d` gone),
and `hCallRef`, `hTransport`, `hpole`, `hpole_imp`, `hextra_imp` ALL DISCHARGED:
1. Pointwise: for every oracle `H`, either the emitted Rust core prover returns
   `ok (.Ok retried, ...)` with `retried.proof = compactProofVecOfPublication pub` (57,607 bytes),
   or `honestCall21 (attemptInput c pc) []` returns `.exhausted`.
2. Exact 8-attempt shared-oracle bound:
   `≤ (transportC_pin3 * (481/1000 + 2*P^2/P^4) + (21345+4096)/2^496 + 1/2^454 + deltaColl_attempt (7*3552902))^8 + (8*3552902)/2^240`.
3. Explicit checkable rational bound: `≤ 33 / 10000` (hence `< 4 / 1000`). -/
theorem emitted_retrying_freshWallet_complete_g36_of_rows
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (false, store)
      | some ns => st.reserve store (Asm.sourceState digest) (Asm.sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (haw : ∀ m k, c.effects.allocateWeights m k = true)
    (hae : ∀ q, c.effects.allocateEvaluation q = true)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (htg : c.effects.traceGuard = realModelTraceGuard)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (fallback : QM31 × QM31) (pc : PC50)
    (hPrecheck : publicPrecheck21 (attemptInput c pc) = true)
    (hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why) :
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      eightAttemptG36Exact (7 * 3552902) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤ (33 : ℚ) / 10000 := by
  have h := emitted_retrying_priorState_complete_g36_of_rows
    c st platform contents_exact reserve72
    hco htz hrange sortTotal sortAdopted dedupTotal
    dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec wrap32 wrap64 row32 row64
    hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure fallback
    pc [] (fun _ => none) ∅ 0
    AspisCPT.Samplers.tableBounded_empty AspisCPT.Final.noBadTable_empty
    (AspisCPT.Final.noUnreservedPrecommit_empty _ _) (by simp)
    hPrecheck hNoTerm
  simp only [Nat.zero_add] at h
  exact ⟨h.1, h.2, le_trans h.2 eightAttemptG36Exact_fresh_le⟩

#print axioms realPole_g36_perAttempt_bound
#print axioms realPole_g36_exists_passing_challenge
#print axioms perAttemptG36Exact_fresh_le
#print axioms eightAttemptG36Exact_fresh_le
#print axioms attemptCode21_attemptInput_refusal_prob_g36_le
#print axioms honestCall21_attemptInput_freshWallet_exhausted_g36_le
#print axioms emitted_retrying_priorState_complete_g36_of_rows
#print axioms emitted_retrying_freshWallet_complete_g36_of_rows

end CpLink
end
