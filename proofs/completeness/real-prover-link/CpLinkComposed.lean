import PlatformWord
import CpLinkPole
import CpLinkRefusalEmitted
import CpLinkPublication
import AspisRefusalGuard3G35

/-!
# Deliverable (4): Composed Core-Prover Completeness & Refusal-Bound Statement (`CpLinkComposed`)

Combines:
- Deliverable (1) (`CpLinkPole.realPole`, `CpLinkPole.realPole_card_le`): discharges `hpole`
  unconditionally (`∀ lam, (realPole c lam).card ≤ 4096`) for every compiled payment `c`.
- G35 (`AspisG35.Final.real_perAttempt_refusal_bound_of_guard3Wit_and_g4d`,
  `real_eightAttempt_refusal_bound_g35`): uniform refusal bound `≤ 97/1000 + pG4d` per attempt
  and `≤ (97/1000 + pG4d)^8` over 8 independent uniform attempts.
- Deliverable (2) (`CpLinkRefusal`, `CpLinkRefusalEmitted`, `R2LRepairJoinTarget`): exact
  refusal & retrying-entry correspondence between the emitted Rust prover
  (`prover.prove_masked_attempt_timed_with_digest`, `prover.prove_masked_retrying_from_timed_with_digest`)
  and `attemptCode21` / `honestCallGuarded21` on `attemptInput c pc`.
- Named transport input (`hTransport`) matching the exact statement shape of the parallel
  `cp-transport` lane (`AspisRefusalTransportFinal.honestCall21_exhausted_prob_le`, using
  `transportC_pin3`, `rareCircleMass = 2 * P^2 / P^4`, `rareExhaustionMass = (21345 + 4096)/2^496 + 1/2^454`,
  `deltaColl_attempt (7 * 3552902)`, `sharedOracleTail = (8 * 3552902) / 2^240`).
- Zero gap-restating hypotheses: `CpLinkComposed` states honestly what is proved for the emitted
  retrying prover (returning the exact 57,607-byte compact proof `compactProofVecOfPublication pub`
  except with probability bounded above). Downstream `one_tx::pack` + `verify_unobserved` +
  `frame_for_publication` in `RealR1_client.publication.prove_for_publication` are treated
  separately in `CpLinkPack*` (Round B).

32-bit compliant: never uses `System.Platform.numBits = 64` or unfolds `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpLink

open Aeneas Aeneas.Std Result ProverAspis
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Model
open PTOP.R2L.Glue hiding CanonM31 CanonQM31
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8 PTOP.Quick PTOP.QuickObligations
open PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.OnePayment ManySpend.Multi ManySpend.Quick
open PTOP.GuardModel AspisG33.Generic AspisG33.Pin3 AspisG34.Generic AspisG34.Pin3 AspisG34.G4a AspisG35.Tail AspisG35.Final
open FieldInstance54

attribute [local instance high] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal
  CpLink.realPole PVSim.Causal.attemptCode21 PVSim.Causal.honestCall21 PVSim.Causal.honestCallGuarded21

/-! ## 1. Exact Transport Constants & Indicator (Mirrored Verbatim from `cp-transport`) -/

/-- Boolean indicator in `ℚ` (`AspisRefusalTransportGeneric.ind`). -/
def ind (P : Prop) : ℚ := if P then 1 else 0

/-- Exact multiplicative density ratio per `QM31` challenge (`AspisRefusalTransportGeneric.cQ_pin3`). -/
def cQ_pin3 : ℚ :=
  ((P ^ 4 : ℕ) : ℚ) * ((2 ^ 256 / P ^ 4 + 1 : ℕ) : ℚ) / ((2 ^ 256 : ℚ))

/-- Exact multiplicative density ratio per `WideE` challenge (`AspisRefusalTransportGeneric.cE_pin3`). -/
def cE_pin3 : ℚ :=
  (257 : ℚ) * ((P ^ 8 : ℕ) : ℚ) / ((2 ^ 256 : ℚ))

/-- Combined multiplicative transport constant across 14 `QM31` + 4 `WideE` challenges
(`AspisRefusalTransportGeneric.transportC_pin3`). -/
def transportC_pin3 : ℚ := cQ_pin3 ^ 14 * cE_pin3 ^ 4

/-- Per-attempt oracle collision budget (`AspisRefusalTransportFinal.deltaColl_attempt`). -/
def deltaColl_attempt (M : ℕ) : ℚ :=
  ((150 * (M + 4500000) : ℕ) : ℚ) / (2 : ℚ) ^ 256

/-- Circle-rejection rare-event uniform mass (`CircleRejectionRun`: `t0.im = 0 ∨ t1.im = 0`),
matching `cp-transport`'s `2 * P^2 / P^4`. -/
def rareCircleMass : ℚ := (2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)

/-- Sum of the three sampler-exhaustion rare-event bounds (`MaskExhaustedRun`, `DExhaustedRun`,
`QueryExhaustedRun`), matching `cp-transport`'s `21345/2^496 + 4096/2^496 + 1/2^454`. -/
def rareExhaustionMass : ℚ :=
  (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 + 1 / (2 : ℚ) ^ 454

/-- Shared-oracle 8-attempt bad-precommit-prefix tail (`AspisRefusalTransportFinal`). -/
def sharedOracleTail : ℚ := ((8 * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240

theorem transportC_pin3_nonneg : (0 : ℚ) ≤ transportC_pin3 := by
  unfold transportC_pin3 cQ_pin3 cE_pin3 P
  positivity

/-! ## 2. G35 Uniform Refusal Bounds Instantiated on `realPole c` (`hpole` DISCHARGED) -/

/-- Per-attempt uniform refusal bound on `Refused fallback (realPole c)`:
discharges G35's `hpole` unconditionally via `CpLinkPole.realPole_card_le c`.
Remaining open inputs (landing lead's side): `a₀, hGuard3Wit`, `pG4d, hG4d`. -/
theorem realPole_g35_perAttempt_bound
    (c : CompiledPayment) (fallback : QM31 × QM31)
    (a₀ : Fin 10 → QM31)
    (hGuard3Wit : PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀)))
    (pG4d : NNRat)
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d) :
    failFrac (Refused fallback (realPole c)) ≤ (97 : NNRat) / 1000 + pG4d :=
  real_perAttempt_refusal_bound_of_guard3Wit_and_g4d fallback (realPole c)
    (realPole_card_le c) a₀ hGuard3Wit pG4d hG4d

/-- Eight-attempt independent uniform refusal bound on `Refused fallback (realPole c)`:
discharges G35's `hpole` unconditionally via `CpLinkPole.realPole_card_le c`. -/
theorem realPole_g35_eightAttempt_uniform_bound
    (c : CompiledPayment) (fallback : QM31 × QM31)
    (a₀ : Fin 10 → QM31)
    (hGuard3Wit : PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀)))
    (pG4d : NNRat)
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d) :
    failFrac (fun xs : Fin 8 → AttemptChallenge => ∀ k : Fin 8, Refused fallback (realPole c) (xs k)) ≤
      ((97 : NNRat) / 1000 + pG4d) ^ 8 :=
  real_eightAttempt_refusal_bound_g35 fallback (realPole c)
    (realPole_card_le c) a₀ hGuard3Wit pG4d hG4d

/-! ## 3. Composed Core-Prover Publication & Refusal-Probability Bound -/

/-- `callCode21` never outputs `.invalidPublic` or `.invalidVariant` (those come solely from
`honestCallGuarded21`'s `publicPrecheck21` guard). -/
theorem callCode21_ne_invalid {C D : Type} (s : CallInputs21 C D) (H : Hash) :
    ∀ (fuel k : Nat) (store : Store),
      (eval H (callCode21 s fuel k store)).2.outcome ≠ .invalidPublic ∧
      (eval H (callCode21 s fuel k store)).2.outcome ≠ .invalidVariant := by
  intro fuel
  induction fuel with
  | zero =>
      intro k store
      rw [callCode_eval21]; simp [callAnswers21]
  | succ n ih =>
      intro k store
      rw [callCode_eval21]; dsimp only [callAnswers21]
      cases ho : (attemptAnswers21 H s k store).2.outcome with
      | refused why =>
          dsimp only [prependAttempt21]
          have htail := ih (k + 1) (attemptAnswers21 H s k store).2.store
          rw [callCode_eval21] at htail
          exact htail
      | terminal why =>
          simp [terminalCall21, terminalOutcome21, ho]
      | published p =>
          simp [terminalCall21, terminalOutcome21, ho]

/-- `honestCall21` unconditionally never returns `.invalidPublic` or `.invalidVariant`. -/
theorem honestCall21_ne_invalid {C D : Type} (s : CallInputs21 C D) (H : Hash) (store : Store) :
    (eval H (honestCall21 s store)).2.outcome ≠ .invalidPublic ∧
    (eval H (honestCall21 s store)).2.outcome ≠ .invalidVariant := by
  unfold honestCall21
  exact callCode21_ne_invalid s H 8 0 store

/-- Exact event that an honest 8-attempt call of the emitted Rust core retrying prover
`prover.prove_masked_retrying_from_timed_with_digest` on compiled payment `c` and oracle `H`
returns `.Ok retried` whose `retried.proof` equals `compactProofVecOfPublication pub` for the
model's published attempt `(k, pub)` (57,607-byte compact proof). -/
def EmittedCallPublished
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (pc : PC50) (H : Hash) : Prop :=
  ∃ (retried : prover.RetriedProof) (st' : Store)
    (p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState)
    (k : Nat) (pub : Publication),
    prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (Asm.callEntropy (fun k : Fin 8 => (c.effects.data k.val).available) failure))
      st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
      transport.Variant.S2 H [] (initPublicationSecrets pc) () =
      ok (.Ok retried, st', p', ()) ∧
    (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .published k pub ∧
    retried.proof = compactProofVecOfPublication pub

/-- **Composed Emitted-Prover Core Publication & Failure-Probability Bound**:
For a compiled payment `c`, coins `pc`, and nonce store `st`, with ZERO gap-restating hypotheses:
1. **(Pointwise publication)**: for every oracle `H`, either the emitted 8-attempt Rust core prover
   returns `ok (.Ok retried, ...)` carrying the exact 57,607-byte compact proof
   `compactProofVecOfPublication pub` of a non-refused attempt, OR `honestCall21 (attemptInput c pc) []`
   returns `.exhausted` (all 8 attempts refused).
2. **(Quantitative 8-attempt failure-probability bound)**: under the uniform random oracle, the
   probability of `.exhausted` is at most
   `(transportC_pin3 * (97/1000 + pG4d + rareCircleMass) + rareExhaustionMass + deltaColl_attempt (7 * 3552902)) ^ 8 + sharedOracleTail`.

Named inputs:
- `hCallRef`: DISCHARGED by `R2LRepairJoinTarget.emitted_retrying_equals_model_quick_allSlots`
  (see `emitted_retrying_published_except_prob_bound_of_rows` below).
- `hPrecheck, hNoTerm`: operational non-refusal preconditions (valid public/variant, entropy &
  fresh nonce reservation succeed).
- `a₀, hGuard3Wit`, `pG4d, hG4d`: OPEN (landing lead's G35/G36 lane).
- `hTransport`: OPEN interface to parallel `cp-transport` lane (`honestCall21_exhausted_prob_le`). -/
theorem emitted_retrying_published_except_prob_bound
    (c : CompiledPayment) (st : StateOnlyMaskNonceStore Store)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (fallback : QM31 × QM31) (pc : PC50)
    -- (A) Emitted 8-attempt refinement (discharged by `emitted_retrying_equals_model_quick_allSlots`)
    (hCallRef : ∀ H : Hash,
      ∃ p' : RealR1_client.publication.PublicationSecrets Asm.CallEntropyState,
        prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest
          (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (Asm.callEntropy (fun k : Fin 8 => (c.effects.data k.val).available) failure))
          st PTOP.R2L.Asm3.nonDegenerateCheckInst (I3.publicOf32 c.payment c.compiled) c.compiled
          transport.Variant.S2 H [] (initPublicationSecrets pc) () =
        callEncoding compactPayloadFn realFatal p'
          (eval H (honestCallGuarded21 (attemptInput c pc) [])).2)
    -- (B) Non-refusal operational preconditions (valid public/variant, entropy ok, no terminal)
    (hPrecheck : publicPrecheck21 (attemptInput c pc) = true)
    (hNoTerm : ∀ H : Hash, ¬ ∃ why : Terminal21,
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why)
    -- (C) OPEN (landing lead G35/G36): Guard 4 witness `a₀` and Guard 5 bound `pG4d`
    (a₀ : Fin 10 → QM31)
    (hGuard3Wit : PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀)))
    (pG4d : NNRat)
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    -- (D) OPEN interface (parallel `cp-transport` lane): oracle-to-uniform transport + circle coupling + 3 exhaustions
    (hTransport :
      lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
        (fun v => ind (v.2.outcome = .exhausted)) ≤
      (transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
        transportC_pin3 * rareCircleMass + rareExhaustionMass +
        deltaColl_attempt (7 * 3552902)) ^ 8 +
      sharedOracleTail) :
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      (transportC_pin3 * ((97 : ℚ) / 1000 + (pG4d : ℚ) + rareCircleMass) +
        rareExhaustionMass + deltaColl_attempt (7 * 3552902)) ^ 8 +
      sharedOracleTail := by
  constructor
  · intro H hnotpub
    have hguard : honestCallGuarded21 (attemptInput c pc) [] = honestCall21 (attemptInput c pc) [] := by
      unfold honestCallGuarded21
      rw [hPrecheck]; rfl
    have hnoinv := honestCall21_ne_invalid (attemptInput c pc) H []
    cases ho : (eval H (honestCall21 (attemptInput c pc) [])).2.outcome with
    | exhausted => rfl
    | invalidPublic => exact absurd ho hnoinv.1
    | invalidVariant => exact absurd ho hnoinv.2
    | terminal why => exact absurd ⟨why, ho⟩ (hNoTerm H)
    | published k pub =>
        exfalso
        obtain ⟨p', hcall⟩ := hCallRef H
        have ho_g : (eval H (honestCallGuarded21 (attemptInput c pc) [])).2.outcome = .published k pub := by
          rw [hguard]; exact ho
        obtain ⟨retried, st', hres, hproof, _⟩ :=
          emitted_retrying_published_of_model c p' _ pc H [] k pub hcall ho_g
        exact hnotpub ⟨retried, st', p', k, pub, hres, ho, hproof⟩
  · have hg35_nn : failFrac (Refused fallback (realPole c)) ≤ (97 : NNRat) / 1000 + pG4d :=
      realPole_g35_perAttempt_bound c fallback a₀ hGuard3Wit pG4d hG4d
    have hg35_q : (failFrac (Refused fallback (realPole c)) : ℚ) ≤ (97 : ℚ) / 1000 + (pG4d : ℚ) := by
      exact_mod_cast hg35_nn
    have hc_nn : (0 : ℚ) ≤ transportC_pin3 := transportC_pin3_nonneg
    have hbase_le :
        transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
          transportC_pin3 * rareCircleMass + rareExhaustionMass +
          deltaColl_attempt (7 * 3552902) ≤
        transportC_pin3 * ((97 : ℚ) / 1000 + (pG4d : ℚ) + rareCircleMass) +
          rareExhaustionMass + deltaColl_attempt (7 * 3552902) := by
      have hm := mul_le_mul_of_nonneg_left hg35_q hc_nn
      linarith
    have hbase_nn : (0 : ℚ) ≤
        transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
          transportC_pin3 * rareCircleMass + rareExhaustionMass +
          deltaColl_attempt (7 * 3552902) := by
      have h1 : (0 : ℚ) ≤ transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) :=
        mul_nonneg hc_nn (NNRat.cast_nonneg _)
      have h2 : (0 : ℚ) ≤ transportC_pin3 * rareCircleMass := by
        unfold rareCircleMass P; exact mul_nonneg hc_nn (by positivity)
      have h3 : (0 : ℚ) ≤ rareExhaustionMass := by unfold rareExhaustionMass; positivity
      have h4 : (0 : ℚ) ≤ deltaColl_attempt (7 * 3552902) := by unfold deltaColl_attempt; positivity
      linarith
    have hpow_le :
        (transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
          transportC_pin3 * rareCircleMass + rareExhaustionMass +
          deltaColl_attempt (7 * 3552902)) ^ 8 ≤
        (transportC_pin3 * ((97 : ℚ) / 1000 + (pG4d : ℚ) + rareCircleMass) +
          rareExhaustionMass + deltaColl_attempt (7 * 3552902)) ^ 8 :=
      pow_le_pow_left₀ hbase_nn hbase_le 8
    linarith

/-- Same composed statement with `hCallRef` DISCHARGED directly via
`R2LRepairJoinTarget.emitted_retrying_equals_model_quick_allSlots` (passing `platform : I1.PlatformWord64`
strictly opaquely, zero unfolding). -/
theorem emitted_retrying_published_except_prob_bound_of_rows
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
      (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal why)
    (a₀ : Fin 10 → QM31)
    (hGuard3Wit : PTOP.EndLink.scheduledChart (PTOP.GuardModel.coverageColumn (recOfAlpha fallback a₀)))
    (pG4d : NNRat)
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    (hTransport :
      lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
        (fun v => ind (v.2.outcome = .exhausted)) ≤
      (transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
        transportC_pin3 * rareCircleMass + rareExhaustionMass +
        deltaColl_attempt (7 * 3552902)) ^ 8 +
      sharedOracleTail) :
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      (transportC_pin3 * ((97 : ℚ) / 1000 + (pG4d : ℚ) + rareCircleMass) +
        rareExhaustionMass + deltaColl_attempt (7 * 3552902)) ^ 8 +
      sharedOracleTail :=
  emitted_retrying_published_except_prob_bound c st failure fallback pc
    (fun H => emitted_retrying_equals_model_quick_allSlots c st platform
      contents_exact reserve72 hco htz hrange
      sortTotal sortAdopted dedupTotal dedupAdopted intoIter zRow hrev
      htry_arr guard2 hRevSpec
      wrap32 wrap64 row32 row64 hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg
      failure pc H [])
    hPrecheck hNoTerm a₀ hGuard3Wit pG4d hG4d hTransport

#print axioms callCode21_ne_invalid
#print axioms honestCall21_ne_invalid
#print axioms realPole_g35_perAttempt_bound
#print axioms realPole_g35_eightAttempt_uniform_bound
#print axioms emitted_retrying_published_except_prob_bound
#print axioms emitted_retrying_published_except_prob_bound_of_rows

end CpLink
end
