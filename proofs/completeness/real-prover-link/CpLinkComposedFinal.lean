import PlatformWord
import CpLinkComposed
import AspisRefusalTransportFinal

/-! # Composed Emitted Core-Prover Completeness Bound with `hTransport` DISCHARGED

Discharges the parallel `cp-transport` interface `hTransport` in `CpLinkComposed`
directly using `AspisCPT.Final.honestCall21_exhausted_prob_le` from the sealed
`codex-pv-cptransport-v2-20261206` root (with the relaxed 3-way `hextra_imp`),
`CpLinkPole.rowOf_helper_activePole_iff`, and `CpLinkPole.realModelEarlyGuard_false_iff`.

Result: for any compiled payment `c` and honest emitted retrying prover call,
`hCallRef` AND `hTransport` are BOTH discharged; the ONLY remaining open completeness
inputs are the landing lead's G35/G36 terms (`a₀ / hGuard3Wit`, `pG4d / hG4d`).
32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64` unfolding.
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

/-- Discharge of `hTransport` on `attemptInput c pc` directly from
`AspisCPT.Final.honestCall21_exhausted_prob_le` (sealed `cp-transport` v2 root). -/
theorem honestCall21_attemptInput_exhausted_prob_le
    (R : GuardLibraryRows2) (hAny : StdIteratorAnyRangeUsize)
    (hactive : ActiveRowMasksReturned)
    (c : CompiledPayment) (htg : c.effects.traceGuard = realModelTraceGuard)
    (fallback : QM31 × QM31) (pc : PC50) :
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
    (transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
      transportC_pin3 * rareCircleMass + rareExhaustionMass +
      deltaColl_attempt (7 * 3552902)) ^ 8 +
    sharedOracleTail := by
  have hraw := AspisCPT.Final.honestCall21_exhausted_prob_le
    (attemptInput c pc)
    (by exact htg)
    rfl
    rfl
    fallback
    (realPole c)
    (fun lam chi hpole => by
      have h := (rowOf_helper_activePole_iff c realModelGuard4 (realRep.symm lam) (realRep.symm chi)).mp hpole
      simpa only [Equiv.apply_symm_apply] using h)
    (fun x hextra => (realModelEarlyGuard_false_iff R hAny hactive fallback x).mp hextra)
  have hEq :
      (AspisCPT.Generic.transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
        AspisCPT.Generic.transportC_pin3 * ((2 * (P : ℚ) ^ 2) / ((P : ℚ) ^ 4)) +
        (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 +
        1 / (2 : ℚ) ^ 454 + AspisCPT.Final.deltaColl_attempt (7 * 3552902)) ^ 8 +
      ((8 * 3552902 : ℕ) : ℚ) / (2 : ℚ) ^ 240 =
      (transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
        transportC_pin3 * rareCircleMass + rareExhaustionMass +
        deltaColl_attempt (7 * 3552902)) ^ 8 +
      sharedOracleTail := by
    change (transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
        transportC_pin3 * rareCircleMass +
        (21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 +
        1 / (2 : ℚ) ^ 454 + deltaColl_attempt (7 * 3552902)) ^ 8 +
      sharedOracleTail =
      (transportC_pin3 * (failFrac (Refused fallback (realPole c)) : ℚ) +
        transportC_pin3 * rareCircleMass +
        ((21345 : ℚ) / (2 : ℚ) ^ 496 + (4096 : ℚ) / (2 : ℚ) ^ 496 + 1 / (2 : ℚ) ^ 454) +
        deltaColl_attempt (7 * 3552902)) ^ 8 +
      sharedOracleTail
    ring
  exact le_trans hraw (le_of_eq hEq)

/-- **Full Emitted Core-Prover Composed Completeness Bound (`hCallRef` AND `hTransport` DISCHARGED)**:
Every honest call of the emitted retrying core prover
`prover.prove_masked_retrying_from_timed_with_digest` on compiled payment `c`
returns `ok (.Ok retried, st', ())` with `retried.proof = compactProofVecOfPublication pub`
except on `.exhausted`, whose exact shared-oracle probability is bounded by
`(transportC_pin3 * (97/1000 + pG4d + 2*P^2/P^4) + (21345+4096)/2^496 + 1/2^454 + deltaColl_attempt (7*3552902))^8 + (8*3552902)/2^240`.
Open inputs: ONLY `a₀ / hGuard3Wit` and `pG4d / hG4d` (landing lead's G35/G36 lane). -/
theorem emitted_retrying_published_complete_bound_of_rows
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
    (hG4d : failFrac (fun x : AttemptChallenge => ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d) :
    (∀ H : Hash,
      ¬ EmittedCallPublished c st failure pc H →
        (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .exhausted) ∧
    lazyMean (honestCall21 (attemptInput c pc) []) (fun _ => none)
      (fun v => ind (v.2.outcome = .exhausted)) ≤
      (transportC_pin3 * ((97 : ℚ) / 1000 + (pG4d : ℚ) + rareCircleMass) +
        rareExhaustionMass + deltaColl_attempt (7 * 3552902)) ^ 8 +
      sharedOracleTail := by
  have hactive := activeRowMasksReturned_of_rows platform guard2.toTryReserveContents reserve72
    sortTotal sortAdopted dedupTotal dedupAdopted intoIter
  have hTransport := honestCall21_attemptInput_exhausted_prob_le
    guard2 (stdIteratorAnyRangeUsize_of_adopted hrange)
    hactive c htg fallback pc
  exact emitted_retrying_published_except_prob_bound_of_rows
    c st platform contents_exact reserve72
    hco htz hrange sortTotal sortAdopted dedupTotal
    dedupAdopted intoIter zRow hrev htry_arr
    guard2 hRevSpec wrap32 wrap64 row32 row64
    hasref32 hres_agree hAlloc57 halloc havail8 haw hae returned htg failure fallback
    pc hPrecheck hNoTerm a₀ hGuard3Wit pG4d hG4d hTransport

#print axioms honestCall21_attemptInput_exhausted_prob_le
#print axioms emitted_retrying_published_complete_bound_of_rows

end CpLink
end
