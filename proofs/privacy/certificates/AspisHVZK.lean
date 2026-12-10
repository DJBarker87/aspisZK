import HvzkNoPole_V1PrivacyHeadlines
import HvzkNoPole46
import CausalWitness20V
import ComposeStaged32P
import R2LPAllCampaign

/-!
# Honest-verifier zero knowledge for one Aspis spend (`AspisHVZK`)

A leaf module of named headline corollaries.  Nothing here is new mathematics:
each theorem is an instance or a conjunction of theorems already proved in the
HVZK landing selection, with exactly the premises of those theorems (no new
premise, no `sorry`, no `axiom`, no `native_decide`).

* `AspisHVZK.aspis_hvzk_one_spend`: the zero-knowledge statement in the
  non-interactive random-oracle form, `V1Close.privacy_one_spend_simulated_np`
  at `epsPole = 0`.
* `AspisHVZK.aspis_hvzk_exact_algebraic`: the exact (zero-error) algebraic layer,
  `CausalWitness20V.field_public_law20V` and `ComposeStaged32P.attempt_public_law32`
  stated together as witness independence.
* `AspisHVZK.aspis_hvzk_exact_field_clear`: the field layer with validity required
  only at the `clear` challenges (the form `field_public_law20V` was written for).
* `AspisHVZK.aspis_hvzk_rust`: the Rust prover's many-payment theorem
  `ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots` at one call
  (`n = 1`).
-/

noncomputable section
open Classical
open scoped BigOperators

/-! ## 1. One spend, non-interactive random-oracle form -/

namespace AspisHVZK.OneSpend
open PTOP PTOP.ComposeReplayX
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
open V1Close
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
open PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeFinal53 PTOP.ComposeFinal52P PTOP.CallLaw31V
attribute [local irreducible] layout25 withCoins50
attribute [local irreducible] replayLogX publishX pubOf50 Finset.univ callExpectation
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- **Honest-verifier zero knowledge for one spend (non-interactive, random-oracle form).**

A simulator that sees only the public statement (the public protocol `P` and the
public view `v`; no witness, no private callback) and reads the random oracle only
at public addresses (`PublicOracleAddress P v`), with the hidden addresses fresh,
that is, programmed by the simulator from the published transcript
(`V1Close.publicDet`), produces a view that no observer making `Q1 + Q2` oracle
queries can tell from the honest prover's, up to

  `Q1/2^186 + (Q2+1256)/2^159 + 1/2^200 + 56/2^190`.

Formally: for every honest spend record `a` satisfying the original hypotheses,
every publication map, every two-phase observer `d` with `Q1` queries before and
`Q2` queries after it sees the publication (`PrivacyGame.TwoPhase`, arbitrary
adaptive strategy and retained state), and every wallet coin law `mu` that is a
product with the nonce-key law at 190 bits (`walletKeys`), the observer's
acceptance probability in the real experiment and in the simulated one
(`simAcceptanceProbability`, defined from `P`, `v`, the oracle and the coins
only) differ by at most the bound above.

Proof: `V1Close.privacy_one_spend_simulated_np` holds for every `epsPole ≥ 0`, and
is instantiated here at `epsPole = 0`; this adds no premise.  The value `0` is
the correct reading of that parameter in the pole-free model, because the pole
events are empty: `PTOP.HvzkNoPole46.poleTC45_false` and `poleV_false`, and the
executed stop mass is bounded by `epsChk` alone (`stop_bound_exec46_nopole`).
The guard fields of `OriginalHypotheses` (`valid`, `helper_balance_added`,
`material_cube_clear_added`) are the HVZK-PIN-STEP3 §4.3 clear-conditioned forms,
which are tautologically unconditional for the total helper; they are the
original theorem's premises, carried unchanged, not new ones.

Scope: one spend, one experiment, a fixed public protocol and view.  The
hypotheses `OriginalHypotheses a`, `protocolOf a = P` and `pubView … = v` tie the
real record to the statement; `walletKeys` is the wallet's coin-law premise of the
original theorem.  Repeated attempts and many payments are covered by
`aspis_hvzk_rust` and the many-payment theorems, not by this statement. -/
theorem aspis_hvzk_one_spend (P : PublicProtocol pivot F E) (v : PublicView)
    (a : AspisData pivot F E) (hyp : OriginalHypotheses a)
    (hp : protocolOf a = P) (hv : pubView a.s a.store = v)
    {Pi R : Type} [Fintype Pi] (publish0 : Publication → Pi) {Q1 Q2 : Nat}
    (d : TwoPhase (PublicOracleAddress P v) State (RawObservation Pi) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    |originalRealAcceptance P v a hyp hv publish0 d mu - simAcceptanceProbability P v publish0 d mu| ≤
      (Q1 : ℚ)/2^186 + ((Q2 : ℚ)+1256)/2^159 + 1/2^200 + 56/(2 : ℚ)^190 :=
  (privacy_one_spend_simulated_np P v a hyp hp hv publish0 d mu nu walletKeys 0 le_rfl).trans
    (le_of_eq (by ring))

end AspisHVZK.OneSpend

/-! ## 2. The exact algebraic layer -/

namespace AspisHVZK.Exact
open PTOP.SpecAttempt (Public)
open PTOP.SpecAttemptPivot PTOP.TypedSpecPivot PTOP.ProtocolRecords PTOP.EarlyRows PTOP.EndRecord PTOP.FoldCoset PTOP.LateRowsPivot
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.TypedAssemblyPivot PTOP.TypedCallPivot PTOP.CallLawPivot PTOP.SpecBoundPivot
open PTOP.CausalWitness20P PTOP.CausalWitness20V PTOP.ComposeStaged32P
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {F E A B Ch C TC J TR Pi PC : Type}
  [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
  [Fintype F] [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [Fintype TC] [Fintype J] [Fintype TR] [Fintype Pi]
  [Nonempty TC] [Nonempty J] [Nonempty TR] {n m nq : Nat} (pivot : Fin n → Bool)
  (base : Subfield F) (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
  (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
  (bTyped : ∀ b, bSource b ∈ typedColumns base)
  (issued : C → Public F E Ch n m nq) (cOf : TC → C)
  (joint : J → Option (A × B))
  (publish : C × (URecord F nq × V F E n m nq) → TR → Pi)

/-- **Exact (zero-error) honest-verifier zero knowledge of the algebraic record.**

For two valid witnesses `W` and `W'` (boundary-valid at every challenge whose
specification check passes, `valid20`):

1. for every challenge weighting `wc` (in particular for every single fixed
   challenge), the published masked field record `law20 … wc W` has exactly the
   same distribution as for `W'` (the `field_privacy20` form); and
2. for every environment `e`, gate set `g` and coin value `pc`, the published
   outcome of one staged attempt, `push uniform (publicStagedAttempt32 … W hW)`,
   which includes the refusal decision (early and late refusals, the sampler's
   `none`, and the late terminal), has exactly the same distribution as for `W'`.

Both distributions equal the witness-free laws `publicLawT … wc` and
`attemptLaw32 …` (`field_public_law20V`, `attempt_public_law32`), so the
statement is that of a perfect simulator for this layer.  Premises are exactly
those of the two source theorems: typed sources (`aTyped`, `bTyped`), the
terminal degree bound at passing challenges (`degree`), and a balanced joint
sampler (`balanced`). -/
theorem aspis_hvzk_exact_algebraic
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped →
      terminalDegree terminal (issued c))
    (balanced : ∀ p q, Nat.card {t // joint t = some p} = Nat.card {t // joint t = some q})
    (W W' : C → Columns F n)
    (hW : ∀ c, W c ∈ typedColumns base) (hW' : ∀ c, W' c ∈ typedColumns base)
    (valid : valid20 pivot base aSource bSource terminal bTyped issued W)
    (valid' : valid20 pivot base aSource bSource terminal bTyped issued W') :
    (∀ wc : C → ℚ,
      law20 pivot base aSource bSource terminal bTyped issued wc W hW =
        law20 pivot base aSource bSource terminal bTyped issued wc W' hW') ∧
    (∀ (e : Environment32 PC) (g : Gates32 C) (pc : PC),
      push uniform (publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint
          publish e g pc W hW) =
        push uniform (publicStagedAttempt32 pivot base aSource bSource terminal bTyped issued cOf joint
          publish e g pc W' hW')) := by
  refine ⟨fun wc => ?_, fun e g pc => ?_⟩
  · exact (field_public_law20V pivot base aSource bSource terminal bTyped issued (fun _ => True) wc
        (fun _ h => absurd trivial h) aTyped degree W hW
        (validClear_of_valid20 pivot base aSource bSource terminal bTyped issued _ W valid)).trans
      (field_public_law20V pivot base aSource bSource terminal bTyped issued (fun _ => True) wc
        (fun _ h => absurd trivial h) aTyped degree W' hW'
        (validClear_of_valid20 pivot base aSource bSource terminal bTyped issued _ W' valid')).symm
  · exact (attempt_public_law32 pivot base aSource bSource terminal bTyped issued cOf joint publish
        aTyped degree balanced e g pc W hW valid).trans
      (attempt_public_law32 pivot base aSource bSource terminal bTyped issued cOf joint publish
        aTyped degree balanced e g pc W' hW' valid').symm

/-- The field layer with validity required only at the `clear` challenges
(`validClear`): for every weighting `wc` supported on `clear`, the published field
record has the same distribution for `W` and `W'`.  Instance of
`field_public_law20V`, applied twice. -/
theorem aspis_hvzk_exact_field_clear (clear : C → Prop)
    (wc : C → ℚ) (hsupp : ∀ i, ¬ clear i → wc i = 0)
    (aTyped : ∀ a, aSource a ∈ typedColumns base)
    (degree : ∀ c, specPassT pivot base aSource bSource (issued c) bTyped →
      terminalDegree terminal (issued c))
    (W W' : C → Columns F n)
    (hW : ∀ c, W c ∈ typedColumns base) (hW' : ∀ c, W' c ∈ typedColumns base)
    (valid : validClear pivot base aSource bSource terminal bTyped issued clear W)
    (valid' : validClear pivot base aSource bSource terminal bTyped issued clear W') :
    law20 pivot base aSource bSource terminal bTyped issued wc W hW =
      law20 pivot base aSource bSource terminal bTyped issued wc W' hW' :=
  (field_public_law20V pivot base aSource bSource terminal bTyped issued clear wc hsupp aTyped degree
      W hW valid).trans
    (field_public_law20V pivot base aSource bSource terminal bTyped issued clear wc hsupp aTyped degree
      W' hW' valid').symm

end AspisHVZK.Exact

/-! ## 3. The Rust prover, one call -/

namespace AspisHVZK.Rust
open ManySpend
open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.Repair PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2 ManySpend.Own3
open ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.CampaignSplice
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open ManySpend.Quick.AllSlots
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
local notation "Wire" => attAdapter.Wire
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.randCampaignLaw ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv

/-- **The Rust prover's form, one call.**  The real execution of the Rust
prover's model (`quickProviderAllSlots`, the corrected all-slots helper, fixed
guards) and the simulated execution, run by an adaptive campaign `C` in class
`Class C q k 1 p` (one prover call, `q` oracle work, `k` submissions, `p` own
wallet operations), produce observations whose acceptance under any test differ
by at most `(q + k + 1 + p)/2^100`.

Direct instance of `ManySpend.Quick.AllSlots.privacy_many_payments_quick_real_allSlots`
at `n = 1` (the side conditions `1 ≤ n` and `n ≤ 2^20` are discharged); every other
premise is the original theorem's, unchanged. -/
theorem aspis_hvzk_rust
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (A : Nat → Fin 16 → Bool)
    (hA : ∀ c ∈ U, ∀ t, (c.effects.data t).available = A t)
    (heg : ∀ c ∈ U, c.effects.earlyGuard = realModelEarlyGuard)
    (htg : ∀ c ∈ U, c.effects.traceGuard = realModelTraceGuard)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = realModelGuard4)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k p : Nat)
    (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k 1 p)
    (test : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform reserve
      trailing
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      mu nu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
      walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := quickProviderAllSlots rows fallback entry side rel st0 blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env 1 p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (pobservation (pexecution RPq env .real () C d))))
      (L.mass (fun d => test (pobservation (pexecution RPq env .simulated () C d)))) ≤
      ((q + k + 1 + p : Nat) : ℚ) / 2^100 :=
  privacy_many_payments_quick_real_allSlots U c0 h0 hdistinct platform reserve trailing returned
    weights_total evaluation_total A hA heg htg hg4 mu nu hmu hnu walletKeys st0 ownWallet ownEffects
    cost charges serialize exposed D q k 1 p (le_refl 1) Nat.one_le_two_pow hstore outside tailSeed C
    hclass test

end AspisHVZK.Rust

#print axioms AspisHVZK.OneSpend.aspis_hvzk_one_spend
#print axioms AspisHVZK.Exact.aspis_hvzk_exact_algebraic
#print axioms AspisHVZK.Exact.aspis_hvzk_exact_field_clear
#print axioms AspisHVZK.Rust.aspis_hvzk_rust

end
