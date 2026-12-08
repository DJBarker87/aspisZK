import WrapD.Funs
import FixWrapDigestParamB
import Fix32ObjCoreVerify
import R2LAsmRetry
import R2LAsmEntropy
import ProviderCapacity

/-!
# WrapDCore — Family-Free Core Decomposition & Read-List Module for the Emitted `WrapD` Function

The per-call browser-wrapper object is now the **unmodified emitted function itself**:
`WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` instantiated at the
random-oracle digest provider `oracleWrapDDigest` (whose `ProverAspis` bridge is definitionally
`Asm.oracleDigest`), the emitted entropy source, and the emitted nonce store — with **no copy
of its body**, **no `AtomicCounter` row**, **no `ProgressSink` row**, and **no
`HostSha256IsRandomOracle` hypothesis**.

Random-oracle model statement: the shipped browser page calls the thin 1-line emitted entry
`WrapD.spend.browser_prover.prove_payment_for_publication` (`WrapD/Funs.lean:266-282`), which
passes `OsEntropy {}` and `prover::HostSha256` where the theorem passes the campaign entropy
and `oracleWrapDDigest` (`Asm.oracleDigest`).

Family-free imports (zero `WrapAspis`, zero `FixQuick*`, zero `FixWrapTheorem`, zero `MsFinal*`,
zero `R2LPAll*`, zero `PvFinal*`, zero `MultiStart*`, zero `WireMulti*`):
importable simultaneously by BOTH `AspisRRPageFinal` (redirect lane) and `WrapDRel` (privacy lane).

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

noncomputable section
namespace PTOP.R2L.WrapDCore

open Aeneas Aeneas.Std Result ControlFlow ProverAspis Classical
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate50P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open HonestCall ManySpend.FiniteTree ManySpend.TraceFold ManySpend.Capacity
open PTOP.R2L PTOP.R2L.Asm PTOP.R2L.FixWrap PTOP.R2L.Fix32Core

/-! ## 1. Type-Level Conversions Between `ProverAspis` and `WrapD` -/

def fromProverPayment :
    ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1 →
    WrapD.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1
  | .PrivateTransfer p => .PrivateTransfer p
  | .Withdrawal p => .Withdrawal p

def fromProverLatePublic
    (s : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1) :
    WrapD.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1 :=
  { live_snapshot := s.live_snapshot
    candidate_afterstate := s.candidate_afterstate }

def fromProverCompiled
    (c : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1) :
    WrapD.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1 :=
  { trace := c.trace
    semantic_c1 := c.semantic_c1
    public_statement := fromProverLatePublic c.public_statement }

def fromProverStore {S : Type}
    (st : ProverAspis.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S) :
    WrapD.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S :=
  { reserve := st.reserve }

def fromProverEntropy {E : Type}
    (ent : ProverAspis.aspis_prover.state_only_entropy.EntropySource E) :
    WrapD.aspis_prover.state_only_entropy.EntropySource E :=
  { fill := ent.fill }

@[simp] theorem toProverCompiled_fromProverCompiled
    (c : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1) :
    WrapD.Bridge.toProverCompiled (fromProverCompiled c) = c := by
  cases c with
  | mk tr sc ps =>
    cases ps; rfl

@[simp] theorem toProverStore_fromProverStore {S : Type}
    (st : ProverAspis.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S) :
    WrapD.Bridge.toProverStore (fromProverStore st) = st := by
  cases st; rfl

@[simp] theorem toProverEntropy_fromProverEntropy {E : Type}
    (ent : ProverAspis.aspis_prover.state_only_entropy.EntropySource E) :
    WrapD.Bridge.toProverEntropy (fromProverEntropy ent) = ent := by
  cases ent; rfl

@[simp] theorem toProverLatePublic_fromProverLatePublic
    (s : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1) :
    WrapD.Bridge.toProverLatePublic (fromProverLatePublic s) = s := by
  cases s; rfl

@[simp] theorem toProverError_fromProverError (e : ProverAspis.verifier.Error) :
    WrapD.Bridge.toProverError (WrapD.Bridge.fromProverError e) = e := by
  cases e <;> rfl

/-- Typed public input built from `(payment, compiled)` (definitionally equal to `I3.publicOf32`). -/
def publicOfPayment
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1) :
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public :=
  match payment with
  | .PrivateTransfer p => .Transfer p compiled.public_statement
  | .Withdrawal p => .Withdrawal p compiled.public_statement

theorem wrapD_public_of_eq_publicOfPayment
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1) :
    ∃ wpub,
      WrapD.spend.browser_prover.public_of (fromProverPayment payment) (fromProverCompiled compiled) = ok wpub ∧
      WrapD.Bridge.toProverPublic wpub = publicOfPayment payment compiled := by
  rcases compiled with ⟨tr, sc, ⟨ls, ca⟩⟩
  cases payment with
  | PrivateTransfer p => exact ⟨.Transfer p (fromProverLatePublic ⟨ls, ca⟩), rfl, rfl⟩
  | Withdrawal p => exact ⟨.Withdrawal p (fromProverLatePublic ⟨ls, ca⟩), rfl, rfl⟩

/-! ## 2. The Per-Call Object: Unmodified Emitted `WrapD` Function at the Random-Oracle Digest -/

/-- `WrapD.aspis_core.digest.Digest32` instance evaluating `Asm.oracleDigest.digest`. -/
def oracleWrapDDigest : WrapD.aspis_core.digest.Digest32 Hash :=
  { coremarkerCopyInst := { cloneInst := { clone := fun x => ok x } }
    digest := fun h parts => Asm.oracleDigest.digest h parts }

theorem toProverDigest_oracleWrapDDigest :
    WrapD.Bridge.toProverDigest oracleWrapDDigest = Asm.oracleDigest := rfl

/-- **The per-call browser-wrapper object**: the unmodified emitted function
`WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` directly instantiated
at `oracleWrapDDigest` (`Asm.oracleDigest`), the emitted entropy source, and the emitted
nonce store. Zero body copy. -/
abbrev emittedWrapDCall {E S : Type}
    (ent : ProverAspis.aspis_prover.state_only_entropy.EntropySource E)
    (st : ProverAspis.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (H : Hash)
    (keys : Array (Array Std.U8 32#usize) 8#usize) :
    Result ((core.result.Result
      WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
      WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S) :=
  WrapD.spend.browser_prover.prove_payment_for_publication_with_digest
    (fromProverEntropy ent) oracleWrapDDigest (fromProverStore st)
    (fromProverPayment payment) (fromProverCompiled compiled)
    store entropy H keys

/-- Thin one-line emitted `HostSha256` + `OsEntropy` browser entry (`WrapD/Funs.lean:266-282`).
The random-oracle model is simply that the page calls this entry (passing `prover::HostSha256`
and `OsEntropy {}`) where the theorem instantiates `prove_payment_for_publication_with_digest`
at `oracleWrapDDigest` (`Asm.oracleDigest`) and campaign entropy. -/
theorem thin_hostSha256_caller_eq {S : Type}
    (st : WrapD.aspis_prover.state_only_hiding.StateOnlyMaskNonceStore S)
    (payment : WrapD.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : WrapD.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (keys : Array (Array Std.U8 32#usize) 8#usize) :
    WrapD.spend.browser_prover.prove_payment_for_publication st payment compiled store keys =
    WrapD.spend.browser_prover.prove_payment_for_publication_with_digest
      WrapD.aspis_prover.state_only_entropy.OsEntropy.Insts.Aspis_proverState_only_entropyEntropySource
      WrapD.aspis_r1_cost_probe.prover.HostSha256.Insts.Aspis_coreDigestDigest32
      st payment compiled store () () keys := rfl

/-! ## 3. Unconditional Retry Equivalence (ZERO Wrapper Hypotheses) -/

def liftBrowserSecrets {E : Type}
    (p : ProverAspis.RealR1_client.publication.PublicationSecrets E) :
    WrapD.spend.browser_prover.BrowserSecrets E :=
  { keys := p.keys, entered := p.entered, entropy := p.entropy }

def forgetBrowserSecrets {E : Type}
    (p : WrapD.spend.browser_prover.BrowserSecrets E) :
    ProverAspis.RealR1_client.publication.PublicationSecrets E :=
  { keys := p.keys, entered := p.entered, entropy := p.entropy }

@[simp] theorem forgetBrowserSecrets_lift {E : Type}
    (p : ProverAspis.RealR1_client.publication.PublicationSecrets E) :
    forgetBrowserSecrets (liftBrowserSecrets p) = p := by
  cases p; rfl

private theorem bind_congr_right_d {α β : Type} (r : Result α) {k1 k2 : α → Result β}
    (hk : ∀ a, k1 a = k2 a) :
    Aeneas.Std.bind r k1 = Aeneas.Std.bind r k2 := by
  have : k1 = k2 := funext hk
  rw [this]

private theorem fail_not_ok_d {α : Type} {e : Aeneas.Std.Error} {a : α}
    (h : Aeneas.Std.Result.fail e = ok a) : False := by
  have hm := congrArg Result.match h
  simp only [Result.match.fail, Result.match.ok] at hm
  cases hm

private theorem vis_not_ok_d {α : Type} {i : RustEffect.Input}
    {k : RustEffect.Output i → Result α} {a : α}
    (h : Result.vis i k = ok a) : False := by
  obtain ⟨e, he⟩ := result_vis_eq_fail i k
  rw [he] at h
  exact fail_not_ok_d h

private theorem div_not_ok_d {α : Type} {a : α}
    (h : (Result.div : Result α) = ok a) : False := by
  have hm := congrArg Result.match h
  simp only [Result.match.div, Result.match.ok] at hm
  cases hm

private theorem browserSecrets_attempt_secrets_congr {E : Type}
    (ent : EntropySource E)
    (p : ProverAspis.RealR1_client.publication.PublicationSecrets E) (k : Std.Usize) :
    (WrapD.Bridge.toProverProvider
      (WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (fromProverEntropy ent))).attempt_secrets (liftBrowserSecrets p) k =
    mapRes (Prod.map id liftBrowserSecrets)
      ((ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        ent).attempt_secrets p k) := by
  dsimp only [WrapD.Bridge.toProverProvider,
    WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider,
    WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets,
    ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider,
    ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets,
    liftBrowserSecrets,
    WrapD.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.generate_for_mask_nonce_with_entropy]
  simp only [toProverEntropy_fromProverEntropy]
  split_ifs with hkeq
  · rw [mapRes_bind, std_bind_assoc]
    apply bind_congr_right_d; intro nonce
    rw [mapRes_bind, std_bind_assoc]
    apply bind_congr_right_d; intro i
    rw [mapRes_bind, std_bind_assoc]
    apply bind_congr_right_d; intro pair
    rcases pair with ⟨r, t⟩
    cases r with
    | Ok value =>
      change Aeneas.Std.bind (ok (core.result.Result.Ok value,
        ({ keys := p.keys, entered := i, entropy := t } : WrapD.spend.browser_prover.BrowserSecrets E))) _ =
        mapRes (Prod.map id liftBrowserSecrets) (ok (core.result.Result.Ok value,
          ({ keys := p.keys, entered := i, entropy := t } : ProverAspis.RealR1_client.publication.PublicationSecrets E)))
      rw [Aeneas.Std.bind_ok, mapRes_ok]
      rfl
    | Err _ =>
      change Aeneas.Std.bind (ok (core.result.Result.Err WrapD.aspis_r1_cost_probe.verifier.Error.Entropy,
        ({ keys := p.keys, entered := i, entropy := t } : WrapD.spend.browser_prover.BrowserSecrets E))) _ =
        mapRes (Prod.map id liftBrowserSecrets) (ok (core.result.Result.Err ProverAspis.verifier.Error.Entropy,
          ({ keys := p.keys, entered := i, entropy := t } : ProverAspis.RealR1_client.publication.PublicationSecrets E)))
      rw [Aeneas.Std.bind_ok, mapRes_ok]
      rfl
  · rw [mapRes_bind, std_bind_assoc]
    apply bind_congr_right_d; intro _
    simp only [Aeneas.Std.bind_fail, mapRes_fail]

/-- **Unconditional Retry Equivalence**: the retry call inside `WrapD`'s emitted
`prove_payment_for_publication_with_digest` at `oracleWrapDDigest` equals `mapRes` of
emitted `client-quick` `prove_masked_retrying_from_timed_with_digest` at `Asm.oracleDigest H`,
with **ZERO** hypotheses (no atomic row, no sink row, no ROM assumption). -/
theorem wrapD_retry_eq_clientQuick {E S : Type}
    (ent : EntropySource E)
    (stStore : StateOnlyMaskNonceStore S)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (H : Hash) (store : S)
    (keys : Array (Array Std.U8 32#usize) 8#usize) (entropy : E)
    (wpub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hto : WrapD.Bridge.toProverPublic wpub = pub) :
    WrapD.aspis_r1_cost_probe.prover.prove_masked_retrying_from_timed_with_digest
      oracleWrapDDigest
      (WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (fromProverEntropy ent))
      (fromProverStore stStore)
      WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      wpub (fromProverCompiled compiled) WrapD.aspis_r1_cost_probe.transport.Variant.S2
      H store { keys := keys, entered := 0#usize, entropy := entropy } () =
    mapRes
      (fun (r, s, p, c) =>
        (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverRetriedProof
          WrapD.Bridge.fromProverError r, s, liftBrowserSecrets p, c))
      (prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          ent)
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled ProverAspis.transport.Variant.S2
        H store { keys := keys, entered := 0#usize, entropy := entropy } ()) := by
  unfold WrapD.aspis_r1_cost_probe.prover.prove_masked_retrying_from_timed_with_digest
  simp only [hto, toProverCompiled_fromProverCompiled, toProverStore_fromProverStore,
    toProverDigest_oracleWrapDDigest]
  let dgConst : ProverAspis.aspis_core.digest.Digest32 Unit :=
    { coremarkerCopyInst := { cloneInst := { clone := fun u => ok u } }
      digest := fun _ parts => Asm.oracleDigest.digest H parts
      digest_into := fun _ parts _ => Asm.oracleDigest.digest H parts }
  have hret1 :=
    prove_masked_retrying_from_timed_with_digest_congr
      Asm.oracleDigest dgConst H (fun _ => rfl)
      (WrapD.Bridge.toProverProvider
        (WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (fromProverEntropy ent)))
      (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        ent)
      liftBrowserSecrets forgetBrowserSecrets forgetBrowserSecrets_lift
      (browserSecrets_attempt_secrets_congr ent)
      stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled ProverAspis.transport.Variant.S2
      store { keys := keys, entered := 0#usize, entropy := entropy } ()
  have hret2 :=
    prove_masked_retrying_from_timed_with_digest_congr
      Asm.oracleDigest dgConst H (fun _ => rfl)
      (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        ent)
      (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        ent)
      id id (fun _ => rfl) (fun _ _ => by simp only [Prod.map_id, mapRes_id]; rfl)
      stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled ProverAspis.transport.Variant.S2
      store { keys := keys, entered := 0#usize, entropy := entropy } ()
  have hret2' :
      prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          ent)
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled ProverAspis.transport.Variant.S2
        H store { keys := keys, entered := 0#usize, entropy := entropy } () =
      prover.prove_masked_retrying_from_timed_with_digest
        dgConst
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          ent)
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled ProverAspis.transport.Variant.S2
        () store { keys := keys, entered := 0#usize, entropy := entropy } () := by
    have hfun : (fun (x : (core.result.Result prover.RetriedProof verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E × prover.NonDegenerateCheck) =>
        (x.1, x.2.1, id x.2.2.1, x.2.2.2)) = id := by
      funext ⟨_, _, _, _⟩; rfl
    dsimp only [id] at hret2
    rw [hret2]
    change mapRes (fun (x : (core.result.Result prover.RetriedProof verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E × prover.NonDegenerateCheck) =>
        (x.1, x.2.1, id x.2.2.1, x.2.2.2)) _ = _
    rw [hfun, mapRes_id]
  change mapRes
    (fun (r, s1, p1, c1) =>
      (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverRetriedProof
        WrapD.Bridge.fromProverError r, s1, p1, c1))
    (prover.prove_masked_retrying_from_timed_with_digest
      Asm.oracleDigest
      (WrapD.Bridge.toProverProvider
        (WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (fromProverEntropy ent)))
      stStore
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled ProverAspis.transport.Variant.S2
      H store (liftBrowserSecrets { keys := keys, entered := 0#usize, entropy := entropy }) ()) = _
  rw [hret1, ← hret2', mapRes_comp]

/-! ## 4. Unreachability of All Three `InvalidSuccessfulCount` Checks -/

private theorem pub_secrets_step_entered_d {E : Type}
    (entInst : EntropySource E)
    (p : RealR1_client.publication.PublicationSecrets E)
    (k : Usize)
    (r : core.result.Result ProverAspis.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets verifier.Error)
    (p1 : RealR1_client.publication.PublicationSecrets E)
    (hstep :
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        entInst).attempt_secrets p k = ok (r, p1)) :
    k = p.entered ∧ p1.entered = Usize.wrapping_add k 1#usize := by
  dsimp only [RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider,
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets] at hstep
  by_cases hkeq : k = p.entered
  · rw [if_pos hkeq] at hstep
    obtain ⟨nonce, _, hstep1⟩ := res_bind_eq_ok hstep
    obtain ⟨i, hi, hstep2⟩ := res_bind_eq_ok hstep1
    have hi_eq : i = Usize.wrapping_add p.entered 1#usize := res_ok_inj hi.symm
    obtain ⟨⟨r0, t⟩, _, hstep3⟩ := res_bind_eq_ok hstep2
    cases r0 with
    | Ok val =>
      have hinj := Prod.mk.inj (res_ok_inj hstep3)
      have hp1 : p1 = { p with entered := i, entropy := t } := hinj.2.symm
      exact ⟨hkeq, by rw [hp1, hi_eq, hkeq]⟩
    | Err _ =>
      have hinj := Prod.mk.inj (res_ok_inj hstep3)
      have hp1 : p1 = { p with entered := i, entropy := t } := hinj.2.symm
      exact ⟨hkeq, by rw [hp1, hi_eq, hkeq]⟩
  · rw [if_neg hkeq] at hstep
    obtain ⟨_, _, hstep1⟩ := res_bind_eq_ok hstep
    exact False.elim (fail_not_ok_d hstep1)

private theorem retrySpec_pub_entered_and_bounds_d {E S C : Type}
    (entInst : EntropySource E)
    (att : ProverAspis.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets → S → C →
      Result ((core.result.Result AttemptValue verifier.Error) × S × C))
    (fuel : Nat) :
    ∀ (k : Usize) (ns : S) (p : RealR1_client.publication.PublicationSecrets E) (c : C)
      (rp : prover.RetriedProof) (ns' : S)
      (p' : RealR1_client.publication.PublicationSecrets E) (c' : C),
      k.val + fuel ≤ 8 →
      retrySpec
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          entInst).attempt_secrets
        att fuel k ns p c = ok (.Ok rp, ns', p', c') →
      p'.entered = rp.attempts ∧ k.val + 1 ≤ rp.attempts.val ∧ rp.attempts.val ≤ k.val + fuel := by
  induction fuel with
  | zero =>
    intro k ns p c rp ns' p' c' _ h
    simp only [retrySpec] at h
    have hinj := Prod.mk.inj (res_ok_inj h)
    cases hinj.1
  | succ n ih =>
    intro k ns p c rp ns' p' c' hkf h
    simp only [retrySpec] at h
    obtain ⟨⟨r, p1⟩, hstep, h1⟩ := res_bind_eq_ok h
    have ⟨_, hp1_ent⟩ := pub_secrets_step_entered_d entInst p k r p1 hstep
    have hadd : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      PlatformWord.usize_wrapping_add_one k (by omega)
    cases r with
    | Err e =>
      have hinj := Prod.mk.inj (res_ok_inj h1)
      cases hinj.1
    | Ok secret =>
      obtain ⟨⟨r', ns1, c1⟩, _, h2⟩ := res_bind_eq_ok h1
      cases r' with
      | Ok pair' =>
        rcases pair' with ⟨proof, audit⟩
        simp! only [] at h2
        have hinj := Prod.mk.inj (res_ok_inj h2)
        have hrp : rp = ⟨proof, audit, Usize.wrapping_add k 1#usize⟩ :=
          (core.result.Result.Ok.inj hinj.1).symm
        have hp' : p' = p1 := (Prod.mk.inj (Prod.mk.inj hinj.2).2).1.symm
        refine ⟨by rw [hp', hrp, hp1_ent], ?_, ?_⟩
        · rw [hrp]; simp only [hadd]; omega
        · rw [hrp]; simp only [hadd]; omega
      | Err e =>
        simp! only [] at h2
        by_cases hrej : e = .Rejected
        · rw [if_pos hrej] at h2
          have ⟨he, hlo, hhi⟩ := ih (Usize.wrapping_add k 1#usize) ns1 p1 c1 rp ns' p' c'
            (by omega) h2
          exact ⟨he, by omega, by omega⟩
        · rw [if_neg hrej] at h2
          have hinj := Prod.mk.inj (res_ok_inj h2)
          cases hinj.1

theorem retrying_pub_entered_and_bounds {H E S C : Type}
    (dg : aspis_core.digest.Digest32 H) (entInst : EntropySource E)
    (st : StateOnlyMaskNonceStore S) (chk : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (hash : H) (ns : S) (p : RealR1_client.publication.PublicationSecrets E) (c : C)
    (rp : prover.RetriedProof) (ns' : S)
    (p' : RealR1_client.publication.PublicationSecrets E) (c' : C)
    (h : prover.prove_masked_retrying_from_timed_with_digest dg
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        entInst) st chk pub compiled transport.Variant.S2 hash ns p c = ok (.Ok rp, ns', p', c')) :
    p'.entered = rp.attempts ∧ 1 ≤ rp.attempts.val ∧ rp.attempts.val ≤ 8 := by
  rw [retrying_eq _ _ _ _ _ _ _ _ _ _ _ platformWord_holds] at h
  simp only [↓reduceIte] at h
  have h0 : (0#usize).val = 0 := by decide
  have ⟨he, hlo, hhi⟩ := retrySpec_pub_entered_and_bounds_d entInst _ 8 0#usize ns p c
    rp ns' p' c' (by omega) h
  exact ⟨he, by omega, by omega⟩

/-- **Unconditional unreachability of all three `InvalidSuccessfulCount` sites** (`spend.rs:955-957`). -/
theorem wrapD_invalidSuccessfulCount_unreachable {E S : Type}
    (ent : EntropySource E)
    (stStore : StateOnlyMaskNonceStore S)
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (H : Hash) (store : S)
    (keys : Array (Array Std.U8 32#usize) 8#usize) (entropy : E)
    (wpub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hto : WrapD.Bridge.toProverPublic wpub = pub)
    (rp : WrapD.aspis_r1_cost_probe.prover.RetriedProof) (store1 : S)
    (prov1 : WrapD.spend.browser_prover.BrowserSecrets E)
    (chk1 : WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck)
    (hok : WrapD.aspis_r1_cost_probe.prover.prove_masked_retrying_from_timed_with_digest
      oracleWrapDDigest
      (WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        (fromProverEntropy ent))
      (fromProverStore stStore)
      WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      wpub (fromProverCompiled compiled) WrapD.aspis_r1_cost_probe.transport.Variant.S2
      H store { keys := keys, entered := 0#usize, entropy := entropy } () =
      ok (.Ok rp, store1, prov1, chk1)) :
    ¬(rp.attempts = 0#usize) ∧ ¬(rp.attempts > 8#usize) ∧ rp.attempts = prov1.entered ∧
      1 ≤ rp.attempts.val ∧ rp.attempts.val ≤ 8 := by
  rw [wrapD_retry_eq_clientQuick ent stStore pub compiled H store keys entropy wpub hto] at hok
  cases hcore :
      prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          ent)
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled ProverAspis.transport.Variant.S2
        H store { keys := keys, entered := 0#usize, entropy := entropy } () with
  | vis e k =>
    rw [hcore, mapRes_vis] at hok
    exact False.elim (vis_not_ok_d hok)
  | div =>
    rw [hcore, mapRes_div] at hok
    exact False.elim (div_not_ok_d hok)
  | ret quad =>
    rcases quad with ⟨res, s1, p1, c1⟩
    rw [hcore, mapRes_ok] at hok
    have hinj := res_ok_inj hok
    cases res with
    | Err e => cases hinj
    | Ok rp0 =>
      simp only [WrapD.Bridge.mapCoreResult, Prod.mk.injEq, core.result.Result.Ok.injEq] at hinj
      rcases hinj with ⟨hrp, _, hprov, _⟩
      have ⟨hent, hlo, hhi⟩ := retrying_pub_entered_and_bounds
        Asm.oracleDigest ent stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled H store { keys := keys, entered := 0#usize, entropy := entropy } ()
        rp0 s1 p1 c1 hcore
      have hatt_eq : rp.attempts = rp0.attempts := by rw [← hrp]; rfl
      have hatt_val : rp.attempts.val = rp0.attempts.val := congrArg UScalar.val hatt_eq
      have hent_eq : prov1.entered = p1.entered := by rw [← hprov]; rfl
      refine ⟨?_, ?_, ?_, by omega, by omega⟩
      · intro h0
        have : rp0.attempts.val = 0 := by rw [← hatt_val, h0]; decide
        omega
      · intro hgt
        have h8 : (8#usize).val = 8 := by decide
        have : rp0.attempts.val > 8 := by rw [← hatt_val]; exact hgt
        omega
      · rw [hatt_eq, hent_eq, hent]

/-! ## 5. Post-Processing Tail & Exact Decomposition Theorem (ZERO Hypotheses) -/

/-- Exact `ProverAspis`-level post-processing (pack, verify_unobserved, `PROOF_BYTES` check,
afterstate encode, `prefix ++ body` framing) on a successful `RetriedProof`. -/
def clientQuickPostFinish {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (H : Hash)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) :
    Result ((core.result.Result
      ProverAspis.RealR1_client.publication.Publication
      ProverAspis.RealR1_client.publication.PublicationError) × S) := do
  let selected_account_index ← lift (Std.Usize.wrapping_sub rp.attempts 1#usize)
  let s := alloc.vec.Vec.deref rp.proof
  let r ← ProverAspis.verifier.candidate.one_tx.pack Asm.oracleDigest pub s H
  match r with
  | core.result.Result.Ok body =>
    let s1 := alloc.vec.Vec.deref body
    let r1 ← ProverAspis.verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub s1 H
    match r1 with
    | core.result.Result.Ok _ =>
      let i := alloc.vec.Vec.len body
      let i1 ← ProverAspis.verifier.candidate.one_tx.format.PROOF_BYTES
      if i != i1 then
        ok (core.result.Result.Err
          ProverAspis.RealR1_client.publication.PublicationError.PackedLength, store1)
      else
        let r2 ←
          ProverAspis.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
            compiled.public_statement.candidate_afterstate
        match r2 with
        | core.result.Result.Ok «prefix» =>
          let s2 ← lift (Array.to_slice «prefix»)
          let proof ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
          let s3 := alloc.vec.Vec.deref body
          let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s3
          ok (core.result.Result.Ok
            { proof := proof1
              selected_account_index := selected_account_index
              attempts := rp.attempts
              audit := rp.audit }, store1)
        | core.result.Result.Err error =>
          ok (core.result.Result.Err
            (ProverAspis.RealR1_client.publication.PublicationError.Afterstate error), store1)
    | core.result.Result.Err error =>
      ok (core.result.Result.Err
        (ProverAspis.RealR1_client.publication.PublicationError.Prover error), store1)
  | core.result.Result.Err error =>
    ok (core.result.Result.Err
      (ProverAspis.RealR1_client.publication.PublicationError.Prover error), store1)

/-- Exact post-retry tail of `WrapD`, expressed directly in `ProverAspis` types (handles all
error paths including `InvalidSuccessfulCount`, `Prover`, `PackedLength`, `Afterstate`). -/
def clientQuickPostProcess {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (H : Hash)
    (res : core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error)
    (store1 : S) (entered : Std.Usize) :
    Result ((core.result.Result
      ProverAspis.RealR1_client.publication.Publication
      ProverAspis.RealR1_client.publication.PublicationError) × S) :=
  match res with
  | core.result.Result.Err error =>
    ok (core.result.Result.Err
      (ProverAspis.RealR1_client.publication.PublicationError.Prover error), store1)
  | core.result.Result.Ok rp =>
    if rp.attempts = 0#usize then
      ok (core.result.Result.Err
        ProverAspis.RealR1_client.publication.PublicationError.InvalidSuccessfulCount, store1)
    else if rp.attempts > 8#usize then
      ok (core.result.Result.Err
        ProverAspis.RealR1_client.publication.PublicationError.InvalidSuccessfulCount, store1)
    else if rp.attempts != entered then
      ok (core.result.Result.Err
        ProverAspis.RealR1_client.publication.PublicationError.InvalidSuccessfulCount, store1)
    else
      clientQuickPostFinish pub compiled H rp store1

/-- Exact post-retry tail in `WrapD` types (definitionally the tail of
`WrapD.spend.browser_prover.prove_payment_for_publication_with_digest`). -/
def wrapDPostRetry {S : Type}
    (compiled : WrapD.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (wpub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (H : Hash)
    (result : core.result.Result WrapD.aspis_r1_cost_probe.prover.RetriedProof
      WrapD.aspis_r1_cost_probe.verifier.Error)
    (store1 : S) (entered : Std.Usize) :
    Result ((core.result.Result
      WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
      WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S) :=
  match result with
  | core.result.Result.Ok result1 =>
    if result1.attempts = 0#usize then
      ok (core.result.Result.Err
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.InvalidSuccessfulCount,
        store1)
    else if result1.attempts > 8#usize then
      ok (core.result.Result.Err
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.InvalidSuccessfulCount,
        store1)
    else if result1.attempts != entered then
      ok (core.result.Result.Err
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.InvalidSuccessfulCount,
        store1)
    else
      do
        let selected_account_index ← lift (Std.Usize.wrapping_sub result1.attempts 1#usize)
        let s := alloc.vec.Vec.deref result1.proof
        let r ← WrapD.aspis_r1_cost_probe.verifier.candidate.one_tx.pack oracleWrapDDigest wpub s H
        match r with
        | core.result.Result.Ok body =>
          let s1 := alloc.vec.Vec.deref body
          let r1 ← WrapD.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
            oracleWrapDDigest wpub s1 H
          match r1 with
          | core.result.Result.Ok _ =>
            let i := alloc.vec.Vec.len body
            let i1 ← WrapD.aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES
            if i != i1 then
              ok (core.result.Result.Err
                WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.PackedLength,
                store1)
            else
              let r2 ←
                WrapD.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
                  compiled.public_statement.candidate_afterstate
              match r2 with
              | core.result.Result.Ok «prefix» =>
                let s2 ← lift (Array.to_slice «prefix»)
                let proof ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
                let s3 := alloc.vec.Vec.deref body
                let proof1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 proof s3
                ok (core.result.Result.Ok
                  { proof := proof1
                    selected_account_index
                    attempts := result1.attempts
                    audit := result1.audit }, store1)
              | core.result.Result.Err error =>
                ok (core.result.Result.Err
                  (WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.Afterstate
                    error), store1)
          | core.result.Result.Err error =>
            ok (core.result.Result.Err
              (WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.Prover error),
              store1)
        | core.result.Result.Err error =>
          ok (core.result.Result.Err
            (WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.Prover error),
            store1)
  | core.result.Result.Err error =>
    ok (core.result.Result.Err
      (WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.Prover error), store1)

theorem wrapDPostRetry_eq_map_clientQuickPostProcess {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (wpub : WrapD.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (hto : WrapD.Bridge.toProverPublic wpub = pub)
    (H : Hash)
    (res : core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error)
    (store1 : S) (entered : Std.Usize) :
    wrapDPostRetry (fromProverCompiled compiled) wpub H
      (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverRetriedProof
        WrapD.Bridge.fromProverError res)
      store1 entered =
    mapRes
      (fun (pubRes, s2) =>
        (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
          WrapD.Bridge.fromProverPubError pubRes, s2))
      (clientQuickPostProcess pub compiled H res store1 entered) := by
  cases res with
  | Err e => simp only [wrapDPostRetry, clientQuickPostProcess, WrapD.Bridge.mapCoreResult, mapRes_ok]; rfl
  | Ok rp =>
    unfold wrapDPostRetry clientQuickPostProcess
    dsimp only [WrapD.Bridge.mapCoreResult, WrapD.Bridge.fromProverRetriedProof]
    by_cases h0 : rp.attempts = 0#usize
    · simp only [h0, ↓reduceIte, mapRes_ok]; rfl
    · simp only [h0, ↓reduceIte]
      by_cases hgt : rp.attempts > 8#usize
      · simp only [hgt, ↓reduceIte, mapRes_ok]; rfl
      · simp only [hgt, ↓reduceIte]
        by_cases hne : (rp.attempts != entered) = true
        · simp only [hne, ↓reduceIte, mapRes_ok]; rfl
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]
          unfold clientQuickPostFinish
          rw [mapRes_bind]
          apply bind_congr_right_d; intro sel
          unfold WrapD.aspis_r1_cost_probe.verifier.candidate.one_tx.pack
          simp only [toProverDigest_oracleWrapDDigest, hto]
          rw [std_bind_assoc, mapRes_bind]
          apply bind_congr_right_d; intro r
          rw [bind_ok]
          cases r with
          | Err e => simp only [WrapD.Bridge.mapCoreResult, mapRes_ok]; rfl
          | Ok body =>
            dsimp only [WrapD.Bridge.mapCoreResult, id]
            unfold WrapD.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
            simp only [toProverDigest_oracleWrapDDigest, hto]
            rw [std_bind_assoc, mapRes_bind]
            apply bind_congr_right_d; intro r1
            rw [bind_ok]
            cases r1 with
            | Err e => simp only [WrapD.Bridge.mapCoreResult, mapRes_ok]; rfl
            | Ok _ =>
              dsimp only [WrapD.Bridge.mapCoreResult, id]
              unfold WrapD.aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES
              rw [mapRes_bind]
              apply bind_congr_right_d; intro i1
              by_cases hlen : (alloc.vec.Vec.len body != i1) = true
              · simp only [hlen, ↓reduceIte, mapRes_ok]; rfl
              · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
                unfold WrapD.aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
                dsimp only [fromProverCompiled, fromProverLatePublic]
                rw [mapRes_bind]
                apply bind_congr_right_d; intro r2
                cases r2 with
                | Err e => simp only [mapRes_ok]; rfl
                | Ok pfx =>
                  rw [mapRes_bind]
                  apply bind_congr_right_d; intro s2
                  rw [mapRes_bind]
                  apply bind_congr_right_d; intro proof
                  rw [mapRes_bind]
                  apply bind_congr_right_d; intro proof1
                  simp only [mapRes_ok]; rfl

/-- **Exact Decomposition of the Emitted `WrapD` Function (Result & Store, All Inputs & Error Paths)**:
With **ZERO** idealisation hypotheses, **ZERO** `AtomicCounter` row, and **ZERO** `ProgressSink`
row, the unmodified emitted function
`WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` instantiated at
`oracleWrapDDigest` (`Asm.oracleDigest`) equals the exact composition of:
1. the emitted `client-quick` retry `ProverAspis.prover.prove_masked_retrying_from_timed_with_digest`
   at `Asm.oracleDigest H`, followed by
2. `clientQuickPostFinish` (`one_tx::pack`, `one_tx::verify_unobserved`, `PROOF_BYTES` check,
   afterstate framing `prefix ++ body`) on `.Ok rp`, or `PublicationError.Prover e` on `.Err e`
   (all three `InvalidSuccessfulCount` sites are proved unreachable on every input),
producing the exact same result and store on every input and every error path. -/
theorem wrapD_eq_clientQuick_retry_then_post {E S : Type}
    (ent : EntropySource E) (st : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (H : Hash)
    (keys : Array (Array Std.U8 32#usize) 8#usize) :
    emittedWrapDCall ent st payment compiled store entropy H keys =
    Aeneas.Std.bind
      (ProverAspis.prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          ent)
        st
        ProverAspis.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (publicOfPayment payment compiled) compiled ProverAspis.transport.Variant.S2
        H store { keys := keys, entered := 0#usize, entropy := entropy } ())
      (fun (res, store1, _, _) =>
        mapRes
          (fun (pubRes, store2) =>
            (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
              WrapD.Bridge.fromProverPubError pubRes, store2))
          (match res with
           | core.result.Result.Ok rp =>
             clientQuickPostFinish (publicOfPayment payment compiled) compiled H rp store1
           | core.result.Result.Err e =>
             ok (core.result.Result.Err
               (ProverAspis.RealR1_client.publication.PublicationError.Prover e), store1))) := by
  obtain ⟨wpub, hwpub, hto⟩ := wrapD_public_of_eq_publicOfPayment payment compiled
  have hfold :
      emittedWrapDCall ent st payment compiled store entropy H keys =
      Aeneas.Std.bind
        (WrapD.spend.browser_prover.public_of (fromProverPayment payment) (fromProverCompiled compiled))
        (fun wp =>
          Aeneas.Std.bind
            (WrapD.aspis_r1_cost_probe.prover.prove_masked_retrying_from_timed_with_digest
              oracleWrapDDigest
              (WrapD.spend.browser_prover.BrowserSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
                (fromProverEntropy ent))
              (fromProverStore st)
              WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
              wp (fromProverCompiled compiled) WrapD.aspis_r1_cost_probe.transport.Variant.S2
              H store { keys := keys, entered := 0#usize, entropy := entropy } ())
            (fun quad =>
              wrapDPostRetry (fromProverCompiled compiled) wp H quad.1 quad.2.1 quad.2.2.1.entered)) := rfl
  rw [hfold, hwpub, bind_ok]
  rw [wrapD_retry_eq_clientQuick ent st (publicOfPayment payment compiled) compiled H store keys entropy wpub hto]
  cases hcore :
      ProverAspis.prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          ent)
        st
        ProverAspis.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (publicOfPayment payment compiled) compiled ProverAspis.transport.Variant.S2
        H store { keys := keys, entered := 0#usize, entropy := entropy } () with
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    simp only [he, mapRes_fail, Aeneas.Std.bind_fail]
  | div =>
    simp only [mapRes_div, Aeneas.Std.bind_div]
  | ret quad =>
    rcases quad with ⟨res, store1, prov1, chk1⟩
    rw [mapRes_ok, bind_ok, bind_ok]
    change wrapDPostRetry (fromProverCompiled compiled) wpub H
      (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverRetriedProof
        WrapD.Bridge.fromProverError res)
      store1 prov1.entered = _
    rw [wrapDPostRetry_eq_map_clientQuickPostProcess (publicOfPayment payment compiled) compiled
      wpub hto H res store1 prov1.entered]
    cases res with
    | Err e => rfl
    | Ok rp =>
      have ⟨hent, hlo, hhi⟩ := retrying_pub_entered_and_bounds
        Asm.oracleDigest ent st
        ProverAspis.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (publicOfPayment payment compiled) compiled H store
        { keys := keys, entered := 0#usize, entropy := entropy } ()
        rp store1 prov1 chk1 hcore
      have hne0 : ¬(rp.attempts = 0#usize) := by
        intro h0
        have : rp.attempts.val = 0 := by rw [h0]; decide
        omega
      have hngt8 : ¬(rp.attempts > 8#usize) := by
        intro hgt
        have h8 : (8#usize).val = 8 := by decide
        have : rp.attempts.val > 8 := hgt
        omega
      have hne_ent : (rp.attempts != prov1.entered) = false := by
        rw [hent]
        simp
      unfold clientQuickPostProcess
      simp only [hne0, hngt8, hne_ent, Bool.false_eq_true, ↓reduceIte]

/-! ## 6. Complete 6-Site Error Classification (ZERO Hypotheses) -/

def extractPublicationReply {S R : Type}
    (onOk : WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication → R)
    (fallbackStore : S)
    (res : Result ((core.result.Result
      WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
      WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S)) :
    Option R × S :=
  if h : ∃ x, res = ok x then
    match Classical.choose h with
    | (core.result.Result.Ok pub, s1) => (some (onOk pub), s1)
    | (core.result.Result.Err _, s1) => (none, s1)
  else
    (none, fallbackStore)

theorem wrapD_err_reply_eq_none {E S R : Type}
    (ent : EntropySource E) (st : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (H : Hash)
    (keys : Array (Array Std.U8 32#usize) 8#usize)
    (onOk : WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication → R)
    (fallbackStore store1 : S)
    (err : WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError)
    (herr : emittedWrapDCall ent st payment compiled store entropy H keys =
      ok (core.result.Result.Err err, store1)) :
    extractPublicationReply onOk fallbackStore
      (emittedWrapDCall ent st payment compiled store entropy H keys) = (none, store1) := by
  rw [herr]
  unfold extractPublicationReply
  have hex : ∃ x : (core.result.Result
      WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
      WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S,
      ok (core.result.Result.Err err, store1) = ok x := ⟨_, rfl⟩
  rw [dif_pos hex]
  have hch := res_ok_inj (Classical.choose_spec hex).symm
  rw [hch]

/-- **Complete 6-site `PublicationError` classification** of the emitted `WrapD` function:
every `.Err err` return is one of the 4 constructors across the 6 sites (`spend.rs:953, 956,
961, 965, 968, 974`), and `InvalidSuccessfulCount` (all 3 sites) is proved unreachable. -/
theorem wrapD_err_classification {E S : Type}
    (ent : EntropySource E) (st : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (H : Hash)
    (keys : Array (Array Std.U8 32#usize) 8#usize)
    (store1 : S)
    (err : WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError)
    (herr : emittedWrapDCall ent st payment compiled store entropy H keys =
      ok (core.result.Result.Err err, store1)) :
    (∃ e, err = .Prover e) ∨ (err = .PackedLength) ∨ (∃ e, err = .Afterstate e) := by
  rw [wrapD_eq_clientQuick_retry_then_post] at herr
  obtain ⟨⟨res, s1, p1, c1⟩, hret, htail⟩ := res_bind_eq_ok herr
  cases res with
  | Err e =>
    dsimp only at htail
    rw [mapRes_ok] at htail
    have hinj := Prod.mk.inj (res_ok_inj htail)
    have herr_eq := core.result.Result.Err.inj hinj.1
    exact Or.inl ⟨WrapD.Bridge.fromProverError e, herr_eq.symm⟩
  | Ok rp =>
    dsimp only at htail
    unfold clientQuickPostFinish at htail
    rw [mapRes_bind] at htail
    obtain ⟨sel, _, h1⟩ := res_bind_eq_ok htail
    rw [mapRes_bind] at h1
    obtain ⟨r, _, h2⟩ := res_bind_eq_ok h1
    cases r with
    | Err e =>
      rw [mapRes_ok] at h2
      have hinj := Prod.mk.inj (res_ok_inj h2)
      have herr_eq := core.result.Result.Err.inj hinj.1
      exact Or.inl ⟨WrapD.Bridge.fromProverError e, herr_eq.symm⟩
    | Ok body =>
      rw [mapRes_bind] at h2
      obtain ⟨r1, _, h3⟩ := res_bind_eq_ok h2
      cases r1 with
      | Err e =>
        rw [mapRes_ok] at h3
        have hinj := Prod.mk.inj (res_ok_inj h3)
        have herr_eq := core.result.Result.Err.inj hinj.1
        exact Or.inl ⟨WrapD.Bridge.fromProverError e, herr_eq.symm⟩
      | Ok _ =>
        rw [mapRes_bind] at h3
        obtain ⟨i1, _, h4⟩ := res_bind_eq_ok h3
        by_cases hlen : (alloc.vec.Vec.len body != i1) = true
        · simp only [hlen, ↓reduceIte, mapRes_ok] at h4
          have hinj := Prod.mk.inj (res_ok_inj h4)
          have herr_eq := core.result.Result.Err.inj hinj.1
          exact Or.inr (Or.inl herr_eq.symm)
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte, mapRes_bind] at h4
          obtain ⟨r2, _, h5⟩ := res_bind_eq_ok h4
          cases r2 with
          | Err e =>
            rw [mapRes_ok] at h5
            have hinj := Prod.mk.inj (res_ok_inj h5)
            have herr_eq := core.result.Result.Err.inj hinj.1
            exact Or.inr (Or.inr ⟨e, herr_eq.symm⟩)
          | Ok pfx =>
            rw [mapRes_bind] at h5
            obtain ⟨s2, _, h6⟩ := res_bind_eq_ok h5
            rw [mapRes_bind] at h6
            obtain ⟨proof, _, h7⟩ := res_bind_eq_ok h6
            rw [mapRes_bind] at h7
            obtain ⟨proof1, _, h8⟩ := res_bind_eq_ok h7
            rw [mapRes_ok] at h8
            have hinj := Prod.mk.inj (res_ok_inj h8)
            cases hinj.1

/-! ## 7. Unconditional Post-Processing Query Bound & Oracle Read-List Decomposition -/

/-- Unconditional `OracleBounded` (`≤ 1,526 = 136 + 1,390`) for `clientQuickPostFinish` on any
`pub`, `compiled`, `rp`, `store1`. -/
theorem clientQuickPostFinish_oracleBounded {S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (rp : ProverAspis.prover.RetriedProof)
    (store1 : S) :
    OracleBounded
      (fun H => clientQuickPostFinish pub compiled H rp store1)
      pubFinishQueriesCore := by
  rw [← obRes_iff_ob]
  unfold clientQuickPostFinish
  apply obRes_bind_const; intro sel
  refine obRes_bind_id_sub
    ((obRes_iff_ob _ 136).2 (one_tx_pack_oracleBounded_uncond pub (alloc.vec.Vec.deref rp.proof)))
    (by decide : 136 ≤ pubFinishQueriesCore) fun r => ?_
  cases r with
  | Err error =>
    exact obRes_mono (obRes_const _) (Nat.zero_le _)
  | Ok body =>
    dsimp only
    refine obRes_bind_id_sub
      ((obRes_iff_ob _ 1390).2 (one_tx_verify_unobserved_oracleBounded_uncond pub (alloc.vec.Vec.deref body)))
      (by decide : 1390 ≤ pubFinishQueriesCore - 136) fun r1 => ?_
    cases r1 with
    | Err error =>
      exact obRes_mono (obRes_const _) (Nat.zero_le _)
    | Ok _ =>
      exact obRes_mono (obRes_const _) (Nat.zero_le _)

/-- Canonical `HonestCall.Program` for the post-processing tail of `WrapD` given any retry
outcome `quad`, making at most `pubFinishQueriesCore = 1,526` oracle reads on every oracle `H`. -/
def wrapDPostProg {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) :
    HonestCall.Program Bytes State
      (Result ((core.result.Result
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
        WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S)) :=
  if h : ∃ x, quad = ok x then
    match Classical.choose h with
    | (core.result.Result.Err e, store1, _, _) =>
      .done (ok (core.result.Result.Err
        (WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError.Prover
          (WrapD.Bridge.fromProverError e)), store1))
    | (core.result.Result.Ok rp, store1, _, _) =>
      let p := Classical.choose (clientQuickPostFinish_oracleBounded pub compiled rp store1)
      progBind p fun r =>
        .done (mapRes
          (fun (pubRes, store2) =>
            (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
              WrapD.Bridge.fromProverPubError pubRes, store2))
          r)
  else
    .done (Aeneas.Std.bind quad fun _ => Result.div)

private theorem wrapDPostProg_eval_and_queries {E S : Type}
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (H : Hash)
    (quad : Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
      ProverAspis.RealR1_client.publication.PublicationSecrets E ×
      ProverAspis.prover.NonDegenerateCheck)) :
    (evalProgram H (wrapDPostProg pub compiled quad) =
      Aeneas.Std.bind quad fun (res, store1, _, _) =>
        mapRes
          (fun (pubRes, store2) =>
            (WrapD.Bridge.mapCoreResult WrapD.Bridge.fromProverPublication
              WrapD.Bridge.fromProverPubError pubRes, store2))
          (match res with
           | core.result.Result.Ok rp => clientQuickPostFinish pub compiled H rp store1
           | core.result.Result.Err e =>
             ok (core.result.Result.Err
               (ProverAspis.RealR1_client.publication.PublicationError.Prover e), store1))) ∧
    queries H (wrapDPostProg pub compiled quad) ≤ pubFinishQueriesCore := by
  cases quad with
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    have hno : ¬ ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        Result.vis i k = ok x := fun ⟨_, hx⟩ => vis_not_ok_d hx
    unfold wrapDPostProg
    rw [dif_neg hno]
    refine ⟨?_, Nat.zero_le _⟩
    simp only [evalProgram, he, Aeneas.Std.bind_fail]
  | div =>
    have hno : ¬ ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        Result.div = ok x := fun ⟨_, hx⟩ => div_not_ok_d hx
    unfold wrapDPostProg
    rw [dif_neg hno]
    exact ⟨by simp only [evalProgram, Aeneas.Std.bind_div], Nat.zero_le _⟩
  | ret q =>
    have hex : ∃ x : (core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck,
        ok q = ok x := ⟨q, rfl⟩
    have hch : Classical.choose hex = q := res_ok_inj (Classical.choose_spec hex).symm
    unfold wrapDPostProg
    rw [dif_pos hex, hch]
    rcases q with ⟨res, store1, prov1, chk1⟩
    cases res with
    | Err e =>
      exact ⟨by simp only [evalProgram, bind_ok, mapRes_ok]; rfl, Nat.zero_le _⟩
    | Ok rp =>
      have hspec := Classical.choose_spec (clientQuickPostFinish_oracleBounded pub compiled rp store1)
      refine ⟨?_, ?_⟩
      · simp only [evalProgram_progBind, evalProgram, bind_ok]
        rw [hspec.1 H]
      · simp only [queries_progBind, queries, Nat.add_zero]
        exact hspec.2 H

/-- **Standalone Family-Free Decomposition & Oracle Read-List Theorem (`wrapD_oracle_program_decomposition`)**:
For ANY `HonestCall.Program` `retryProg` computing the emitted `client-quick` retry at
`Asm.oracleDigest`, the composed program
`fullProg := progBind retryProg (wrapDPostProg (publicOfPayment payment compiled) compiled)`
satisfies, on EVERY oracle `H` with **ZERO** idealisation, atomic, or sink hypotheses:
1. `evalProgram H fullProg = emittedWrapDCall ent st payment compiled store entropy H keys`
   (the unmodified emitted `WrapD` function itself, result and store on every path);
2. `progReadPairs H fullProg = progReadPairs H retryProg ++ progReadPairs H (wrapDPostProg ... (evalProgram H retryProg))`
   (the exact chronological oracle read list is the retry's followed by the post-processing's);
3. `queries H (wrapDPostProg ... (evalProgram H retryProg)) ≤ 1526`;
4. `queries H fullProg = queries H retryProg + queries H (wrapDPostProg ... (evalProgram H retryProg))`
   and `queries H fullProg ≤ queries H retryProg + 1526`;
5. `(progReadPairs H fullProg).length ≤ (progReadPairs H retryProg).length + 1526`. -/
theorem wrapD_oracle_program_decomposition {E S : Type}
    (ent : EntropySource E) (st : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (retryProg : HonestCall.Program Bytes State
      (Result ((core.result.Result ProverAspis.prover.RetriedProof ProverAspis.verifier.Error) × S ×
        ProverAspis.RealR1_client.publication.PublicationSecrets E ×
        ProverAspis.prover.NonDegenerateCheck)))
    (hretry : ∀ H : Hash,
      evalProgram H retryProg =
      ProverAspis.prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          ent)
        st
        ProverAspis.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        (publicOfPayment payment compiled) compiled ProverAspis.transport.Variant.S2
        H store { keys := keys, entered := 0#usize, entropy := entropy } ()) :
    let postProg := wrapDPostProg (E := E) (S := S) (publicOfPayment payment compiled) compiled
    let fullProg := progBind retryProg postProg
    (∀ H, evalProgram H fullProg =
      emittedWrapDCall ent st payment compiled store entropy H keys) ∧
    (∀ H, progReadPairs H fullProg =
      progReadPairs H retryProg ++ progReadPairs H (postProg (evalProgram H retryProg))) ∧
    (∀ H, queries H (postProg (evalProgram H retryProg)) ≤ 1526) ∧
    (∀ H, queries H fullProg ≤ queries H retryProg + 1526) ∧
    (∀ H, (progReadPairs H fullProg).length ≤ (progReadPairs H retryProg).length + 1526) := by
  intro postProg fullProg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H
    rw [evalProgram_progBind, wrapD_eq_clientQuick_retry_then_post, ← hretry H]
    exact (wrapDPostProg_eval_and_queries (publicOfPayment payment compiled) compiled H
      (evalProgram H retryProg)).1
  · intro H
    exact progReadPairs_progBind H retryProg postProg
  · intro H
    exact (wrapDPostProg_eval_and_queries (publicOfPayment payment compiled) compiled H
      (evalProgram H retryProg)).2
  · intro H
    rw [queries_progBind]
    have hpost := (wrapDPostProg_eval_and_queries (publicOfPayment payment compiled) compiled H
      (evalProgram H retryProg)).2
    exact Nat.add_le_add_left hpost _
  · intro H
    rw [progReadPairs_length_eq_queries, progReadPairs_length_eq_queries, queries_progBind]
    have hpost := (wrapDPostProg_eval_and_queries (publicOfPayment payment compiled) compiled H
      (evalProgram H retryProg)).2
    exact Nat.add_le_add_left hpost _

/-- **Per-Call Read Bound at `providerReadCap + 1,526` (`28,424,742`)** (ZERO wrapper hypotheses). -/
theorem wrapD_reads_le_providerReadCap_add_1526 {E S : Type}
    (ent : EntropySource E) (st : StateOnlyMaskNonceStore S)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : S) (entropy : E) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (hretry : OracleBounded
      (fun H =>
        ProverAspis.prover.prove_masked_retrying_from_timed_with_digest
          Asm.oracleDigest
          (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            ent)
          st
          ProverAspis.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          (publicOfPayment payment compiled) compiled ProverAspis.transport.Variant.S2
          H store { keys := keys, entered := 0#usize, entropy := entropy } ())
      ManySpend.Capacity.providerReadCap) :
    ∃ prog : HonestCall.Program Bytes State
        (Result ((core.result.Result
          WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
          WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × S)),
      (∀ H, evalProgram H prog =
        emittedWrapDCall ent st payment compiled store entropy H keys) ∧
      (∀ H, queries H prog ≤ ManySpend.Capacity.providerReadCap + 1526) ∧
      (∀ H, (progReadPairs H prog).length ≤ ManySpend.Capacity.providerReadCap + 1526) := by
  rcases hretry with ⟨retryProg, heval, hq⟩
  have hdec := wrapD_oracle_program_decomposition ent st payment compiled store entropy keys
    retryProg heval
  refine ⟨progBind retryProg (wrapDPostProg (publicOfPayment payment compiled) compiled),
    hdec.1, fun H => ?_, fun H => ?_⟩
  · exact Nat.le_trans (hdec.2.2.2.1 H) (Nat.add_le_add_right (hq H) 1526)
  · rw [progReadPairs_length_eq_queries]
    exact Nat.le_trans (hdec.2.2.2.1 H) (Nat.add_le_add_right (hq H) 1526)

theorem providerReadCap_add_1526_eq :
    ManySpend.Capacity.providerReadCap + 1526 = 28424742 := by
  rw [ManySpend.Capacity.providerReadCap_eq]

/-- **Per-Call Read Bound & Chronological Read-List Decomposition Directly from
`honestCallGuarded21`** (`ManySpend.Capacity.native_read_envelope`, ZERO wrapper hypotheses and
ZERO read-count hypotheses). -/
theorem wrapD_reads_le_of_honestCallGuarded21 {C D E : Type}
    (s : CallInputs21 C D)
    (ent : EntropySource E)
    (stStore : StateOnlyMaskNonceStore Store)
    (payment : ProverAspis.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
    (compiled : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (store : Store) (entropy : E) (keys : Array (Array Std.U8 32#usize) 8#usize)
    (payload : Nat → PVSim.Causal.Publication → AttemptValue)
    (fatal : Terminal21 → verifier.Error)
    (hModel : ∀ H : Hash,
      ∃ p' : RealR1_client.publication.PublicationSecrets E,
        prover.prove_masked_retrying_from_timed_with_digest
          Asm.oracleDigest
          (ProverAspis.RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            ent)
          stStore
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          (publicOfPayment payment compiled) compiled ProverAspis.transport.Variant.S2
          H store { keys := keys, entered := 0#usize, entropy := entropy } () =
        callEncoding payload fatal p'
          (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2) :
    let postProgOf : CallResult21 →
        HonestCall.Program Bytes State
          (Result ((core.result.Result
            WrapD.aspis_r1_cost_probe.RealR1_client.publication.Publication
            WrapD.aspis_r1_cost_probe.RealR1_client.publication.PublicationError) × Store)) :=
      fun cr =>
        wrapDPostProg (E := E) (S := Store) (publicOfPayment payment compiled) compiled
          (ok (callOutcomeCode payload fatal cr.outcome, cr.store,
            { keys := keys, entered := 0#usize, entropy := entropy }, ()))
    let prog := progBind (memoProgToHCProg (honestCallGuarded21 s store)) postProgOf
    (∀ H, evalProgram H prog =
      emittedWrapDCall ent stStore payment compiled store entropy H keys) ∧
    (∀ H, progReadPairs H prog =
      (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).1 ++
      progReadPairs H (postProgOf (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2)) ∧
    (∀ H, queries H (postProgOf (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2) ≤ 1526) ∧
    (∀ H, queries H prog ≤ ManySpend.Capacity.providerReadCap + 1526) ∧
    (∀ H, (progReadPairs H prog).length ≤ ManySpend.Capacity.providerReadCap + 1526) := by
  intro postProgOf prog
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H
    rw [evalProgram_progBind, evalProgram_memoProgToHCProg, wrapD_eq_clientQuick_retry_then_post]
    obtain ⟨p', hretH⟩ := hModel H
    rw [hretH]
    dsimp only [callEncoding, postProgOf]
    rw [(wrapDPostProg_eval_and_queries (publicOfPayment payment compiled) compiled H _).1]
    simp only [Aeneas.Std.bind_ok]
  · intro H
    rw [progReadPairs_progBind, progReadPairs_memoProgToHCProg, evalProgram_memoProgToHCProg]
  · intro H
    exact (wrapDPostProg_eval_and_queries (publicOfPayment payment compiled) compiled H _).2
  · intro H
    rw [queries_progBind, queries_memoProgToHCProg, evalProgram_memoProgToHCProg]
    exact Nat.add_le_add (ManySpend.Capacity.native_read_envelope H s store)
      (wrapDPostProg_eval_and_queries (publicOfPayment payment compiled) compiled H _).2
  · intro H
    rw [progReadPairs_length_eq_queries, queries_progBind, queries_memoProgToHCProg,
      evalProgram_memoProgToHCProg]
    exact Nat.add_le_add (ManySpend.Capacity.native_read_envelope H s store)
      (wrapDPostProg_eval_and_queries (publicOfPayment payment compiled) compiled H _).2

end PTOP.R2L.WrapDCore
end
