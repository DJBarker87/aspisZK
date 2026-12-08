import PlatformWord
import FixQuickTheorem

/-!
# FixQuickPublication — Emitted `client-quick` `RealR1_client.publication.prove_for_publication` Observation

Compiled directly against `pin-20261202-v2/packages/client-quick/out` (`141b8f6681f`,
`release-quick` enabled; zero import of `client-default`'s `R2LFinCompose`).

Proves what `RealR1_client.publication.prove_for_publication` adds on top of the core
retrying prover `prover.prove_masked_retrying_from_timed_with_digest` (with emitted
`NonDegenerateCheck`):
1. `frame_for_publication_prefix_688`: `frame_for_publication` prepends the 688-byte encoded
   `compiled.public_statement.candidate_afterstate` to the packed body (`framed.val = pre.val ++ body.val`).
2. `pubFinishBytesWith_ok_shape`: `pubFinishBytesWith` runs `one_tx::pack` →
   `one_tx::verify_unobserved` → `body.len == one_tx::format::PROOF_BYTES` →
   `frame_for_publication` (688-byte afterstate prefix + packed body).
3. `retrying_pub_entered_and_bounds`: unconditionally (under `PlatformWord64` only), whenever
   `prove_masked_retrying_from_timed_with_digest` with `PublicationSecrets` succeeds with `.Ok rp`,
   `p'.entered = rp.attempts` and `1 ≤ rp.attempts.val ∧ rp.attempts.val ≤ 8`.
4. `prove_for_publication_wire_reply_eq_postprocess`: under `PlatformWord64` and
   `HostSha256AttemptIdealQuick` (no `FinishCompleteness` assumption!), the wire reply of the
   `client-quick` emitted `RealR1_client.publication.prove_for_publication` equals
   `pubPostProcessWith HostSha256 () pub compiled.public_statement.candidate_afterstate coreReply`,
   where `coreReply = (emittedClientQuickRetryReplyAndStore ...).1`.
5. `prove_for_publication_pair_eq_postprocess`: whenever `pubFinishBytesWith` terminates (`ok _`,
   whether `.Ok` or any `.Err`), the full `(wireReply, nextStore)` of `prove_for_publication`
   equals `(pubPostProcessWith HostSha256 () pub compiled.public_statement.candidate_afterstate coreReply, coreNextStore)`.
6. `prove_for_publication_wire_reply_eq_oracle_postprocess`: under `HostSha256PackIdealQuick`
   and `HostSha256VerifyIdealQuick`, the post-processing function equals
   `pubPostProcessWith oracleDigest H pub compiled.public_statement.candidate_afterstate coreReply`
   — an explicit public function of `(pub, candidate_afterstate, coreReply, H)` (reading zero
   witness, secret, entropy, or store state).
7. `privacy_many_payments_emitted_client_quick_with_postprocess`: observing the core campaign
   transcript PLUS `postProcessCampaignObs` (applying `pubPostProcessWith HostSha256 ()` to
   every honest reply) satisfies the `≤ ((q + k + n + p : Nat) : ℚ) / 2^100` bound with zero
   new hypotheses. (Note: when `HostSha256` inside `one_tx::pack` / `verify_unobserved` is
   replaced by the draw's random oracle `d.oracle`, adaptive query-budget accounting charges
   `+136n` queries for `pack` and `+1,111` distinct / `+1,247` raw queries per proof if
   `verify_unobserved` is also counted — AUDIT 28 HIGH-2.)
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
namespace PTOP.R2L.FixQuick

open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.X8
open PTOP.R2L.Inhab3 PTOP.R2L.Repair PTOP.R2L.Asm PTOP.R2L.Asm2 PTOP.R2L.Asm3 PTOP.R2L.Final
open PTOP.Satisfier PTOP.Satisfier.Native PTOP.Quick
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2
open ManySpend.Own3 ManySpend.MsFinal ManySpend.MfFix ManySpend.Quick ManySpend.Quick.AllSlots
open ManySpend.AdaptivePublic ManySpend.PublicProvider
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  ManySpend.MsFinal.randCampaignLaw ManySpend.MsFinal.relSpecOfProto
  ManySpend.Join2.statementEnv compactProofVecOfPublication
  verifier.candidate.one_tx.pack
  verifier.candidate.one_tx.verify_unobserved
  RealR1_client.publication.frame_for_publication
  RealR1_client.publication.finish_publication
  prover.prove_masked_attempt_timed_with_digest
  aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1

private abbrev Wire := ManySpend.AttSampler.Wire

/-! ## 1. Byte & Result Helpers -/

private theorem result_bind_eq_ok {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (h : Aeneas.Std.bind m f = ok y) :
    ∃ x : α, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | vis e k =>
    exfalso
    exact vis_not_ok (by simpa only [bind_vis] using h)
  | div =>
    exfalso
    exact div_not_ok (by simpa only [bind_div] using h)

private theorem extractOk_not_ok {α β : Type} (r : Result α) (f : α → β) (default : β)
    (h : ∀ x, r ≠ ok x) : extractOk r f default = default := by
  unfold extractOk
  split
  · rename_i hex
    rcases hex with ⟨x, hx⟩
    exact False.elim (h x hx)
  · rfl

private theorem u8_ofNatCore_sourceByte (u : U8) :
    U8.ofNatCore (Asm.sourceByte u).val (Asm.sourceByte u).isLt = u := by
  cases u with
  | mk bv =>
    have hlt : bv.toNat < 256 := bv.isLt
    have hmod : bv.toNat % 256 = bv.toNat := Nat.mod_eq_of_lt hlt
    apply UScalar.eq_of_val_eq
    simp only [Asm.sourceByte, U8.ofNatCore, UScalar.ofNatCore, UScalar.val, hmod]
    rfl

/-- Decode model `Bytes` back into a `List U8`. -/
def bytesToU8List (bs : Bytes) : List U8 :=
  bs.map (fun b => U8.ofNatCore b.val b.isLt)

/-- Decode model `Bytes` into an Aeneas `Slice U8` when its length fits in `Usize`. -/
def bytesToSlice (bs : Bytes) : Option (Slice U8) :=
  if h : (bytesToU8List bs).length ≤ Usize.max then
    some (Slice.from (bytesToU8List bs) h)
  else
    none

theorem bytesToU8List_vecToBytes (v : alloc.vec.Vec U8) :
    bytesToU8List (vecToBytes v) = v.val := by
  unfold bytesToU8List vecToBytes
  rw [List.map_map]
  have hfn : (fun x : U8 => U8.ofNatCore (Asm.sourceByte x).val (Asm.sourceByte x).isLt) = id := by
    funext x
    exact u8_ofNatCore_sourceByte x
  change List.map (fun x : U8 => U8.ofNatCore (Asm.sourceByte x).val (Asm.sourceByte x).isLt) v.val = v.val
  rw [hfn, List.map_id]

theorem bytesToSlice_vecToBytes (v : alloc.vec.Vec U8) :
    bytesToSlice (vecToBytes v) = some (alloc.vec.Vec.deref v) := by
  unfold bytesToSlice
  have hval : bytesToU8List (vecToBytes v) = v.val := bytesToU8List_vecToBytes v
  have hlen : (bytesToU8List (vecToBytes v)).length ≤ Usize.max := by
    rw [hval]
    exact v.property
  rw [dif_pos hlen]
  congr 1
  simp only [alloc.vec.Vec.deref, hval]

/-! ## 2. 688-Byte Afterstate Framing (`frame_for_publication`) -/

private theorem list_clone_u8_fq (l : List U8) :
    List.clone core.clone.CloneU8.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold List.clone at ih ⊢
    simp only [List.mapM_with_length, liftFun1, core.clone.impls.CloneU8.clone,
      ih, bind_tc_eq, bind_ok]
    rfl

private theorem slice_to_vec_u8_fq (s : Slice U8) :
    ∃ v : alloc.vec.Vec U8,
      alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v ∧
      v.val = s.val := by
  unfold alloc.slice.Slice.to_vec Slice.clone
  rw [list_clone_u8_fq]
  simp only [bind_tc_eq, bind_ok]
  refine ⟨alloc.vec.Vec.from s.val s.property, rfl, alloc.vec.Vec.from_val s.val s.property⟩

private theorem vec_extend_from_slice_u8_fq (v : alloc.vec.Vec U8) (s : Slice U8)
    (hlen : v.length + s.length ≤ Usize.max) :
    ∃ out : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok out ∧
      out.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [hlen, ↓reduceDIte]
  have hclone : List.clone core.clone.CloneU8.clone s.val = ok ⟨s.val, rfl⟩ :=
    list_clone_u8_fq s.val
  have hlen' : (v.val ++ s.val).length ≤ Usize.max := by
    rw [List.length_append]
    exact hlen
  refine ⟨alloc.vec.Vec.from (v.val ++ s.val) hlen', ?_, alloc.vec.Vec.from_val _ hlen'⟩
  change (do let s' ← List.clone core.clone.CloneU8.clone s.val
             ok (alloc.vec.Vec.from (v.val ++ s'.val) _)) = _
  rw [hclone]
  simp only [bind_tc_eq, bind_ok]

/-- `RealR1_client.publication.frame_for_publication` prepends the 688-byte encoded
`candidate_afterstate` prefix to the packed proof `body`. -/
theorem frame_for_publication_prefix_688
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (body : Slice U8) (pre : Array U8 688#usize)
    (henc : aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      afterstate = ok (.Ok pre))
    (hlen : pre.val.length + body.length ≤ Usize.max) :
    ∃ framed : alloc.vec.Vec U8,
      RealR1_client.publication.frame_for_publication afterstate body = ok (.Ok framed) ∧
      framed.val = pre.val ++ body.val ∧
      vecToBytes framed = pre.val.map Asm.sourceByte ++ body.val.map Asm.sourceByte := by
  obtain ⟨v, hv_eq, hv_val⟩ := slice_to_vec_u8_fq (Array.to_slice pre)
  have hvalPre : v.val = pre.val := by
    rw [hv_val]
    exact alloc.vec.Vec.from_val pre.val (Nat.le_trans (Nat.le_add_right _ _) hlen)
  have hlen' : v.length + body.length ≤ Usize.max := by
    change v.val.length + body.length ≤ Usize.max
    rw [hvalPre]
    exact hlen
  obtain ⟨out, hout, hval⟩ := vec_extend_from_slice_u8_fq v body hlen'
  have hv : out.val = pre.val ++ body.val := by
    rw [hval, hvalPre]
  refine ⟨out, ?_, hv, ?_⟩
  · unfold RealR1_client.publication.frame_for_publication
    rw [henc]
    simp only [bind_ok, Aeneas.Std.lift, hv_eq, hout]
  · simp only [vecToBytes, hv, List.map_append]

/-! ## 3. Unconditional Retry Invariants (`entered = attempts` and `1 ≤ attempts ≤ 8`) -/

private theorem pub_secrets_step_entered_fq {E : Type}
    (entInst : EntropySource E)
    (self : RealR1_client.publication.PublicationSecrets E) (k : Usize)
    (r : core.result.Result StateOnlyAttemptSecrets verifier.Error)
    (self' : RealR1_client.publication.PublicationSecrets E)
    (hstep :
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        entInst).attempt_secrets self k = ok (r, self')) :
    self.entered = k ∧ self'.entered = Usize.wrapping_add k 1#usize := by
  unfold RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
    RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider.attempt_secrets
    at hstep
  dsimp only at hstep
  by_cases hkeq : k = self.entered
  · rw [if_pos hkeq] at hstep
    obtain ⟨nonce, _, hstep1⟩ := result_bind_eq_ok _ _ _ hstep
    simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok] at hstep1
    obtain ⟨⟨rgen, t⟩, _, hstep2⟩ := result_bind_eq_ok _ _ _ hstep1
    cases rgen with
    | Ok val =>
      have hinj := Result.ok_injective hstep2
      have hs' : self' = { self with entered := Usize.wrapping_add self.entered 1#usize, entropy := t } :=
        (Prod.mk.inj hinj).2.symm
      exact ⟨hkeq.symm, by rw [hs', ← hkeq]⟩
    | Err err =>
      have hinj := Result.ok_injective hstep2
      have hs' : self' = { self with entered := Usize.wrapping_add self.entered 1#usize, entropy := t } :=
        (Prod.mk.inj hinj).2.symm
      exact ⟨hkeq.symm, by rw [hs', ← hkeq]⟩
  · rw [if_neg hkeq] at hstep
    obtain ⟨_, _, hstep1⟩ := result_bind_eq_ok _ _ _ hstep
    exact False.elim (fail_not_ok hstep1)

private theorem wrapping_add_one_val_lt8 (_platform : I1.PlatformWord64)
    (k : Usize) (hk : k.val < 8) :
    (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
  PlatformWord.usize_wrapping_add_one k (by omega)

private theorem retrySpec_pub_entered_and_bounds {E S C : Type}
    (platform : I1.PlatformWord64)
    (entInst : EntropySource E)
    (att : StateOnlyAttemptSecrets → S → C →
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
    have hinj := Prod.mk.inj (Result.ok_injective h)
    cases hinj.1
  | succ n ih =>
    intro k ns p c rp ns' p' c' hkf h
    simp only [retrySpec] at h
    obtain ⟨⟨r, p1⟩, hstep, h1⟩ := result_bind_eq_ok _ _ _ h
    have ⟨_, hp1_ent⟩ := pub_secrets_step_entered_fq entInst p k r p1 hstep
    have hadd : (Usize.wrapping_add k 1#usize).val = k.val + 1 :=
      wrapping_add_one_val_lt8 platform k (by omega)
    cases r with
    | Err e =>
      have hinj := Prod.mk.inj (Result.ok_injective h1)
      cases hinj.1
    | Ok secret =>
      obtain ⟨⟨r', ns1, c1⟩, _, h2⟩ := result_bind_eq_ok _ _ _ h1
      cases r' with
      | Ok pair' =>
        rcases pair' with ⟨proof, audit⟩
        simp! only [] at h2
        have hinj := Prod.mk.inj (Result.ok_injective h2)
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
          have hinj := Prod.mk.inj (Result.ok_injective h2)
          cases hinj.1

/-- Unconditional invariant on `prover.prove_masked_retrying_from_timed_with_digest` with
`PublicationSecrets E`: on any `ok (.Ok rp, ns', p', c')`, we have `p'.entered = rp.attempts`,
`1 ≤ rp.attempts.val`, and `rp.attempts.val ≤ 8`. -/
theorem retrying_pub_entered_and_bounds {H E S C : Type}
    (dg : aspis_core.digest.Digest32 H) (entInst : EntropySource E)
    (st : StateOnlyMaskNonceStore S) (chk : prover.AttemptCheck C)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (hash : H) (ns : S) (p : RealR1_client.publication.PublicationSecrets E) (c : C)
    (platform : I1.PlatformWord64)
    (rp : prover.RetriedProof) (ns' : S)
    (p' : RealR1_client.publication.PublicationSecrets E) (c' : C)
    (h : prover.prove_masked_retrying_from_timed_with_digest dg
      (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
        entInst) st chk pub compiled transport.Variant.S2 hash ns p c = ok (.Ok rp, ns', p', c')) :
    p'.entered = rp.attempts ∧ 1 ≤ rp.attempts.val ∧ rp.attempts.val ≤ 8 := by
  rw [retrying_eq _ _ _ _ _ _ _ _ _ _ _ platform] at h
  simp only [↓reduceIte] at h
  have h0 : (0#usize).val = 0 := by decide
  have ⟨he, hlo, hhi⟩ := retrySpec_pub_entered_and_bounds platform entInst _ 8 0#usize ns p c
    rp ns' p' c' (by omega) h
  exact ⟨he, by omega, by omega⟩

/-! ## 4. Named Digest Idealisations & Public Post-Processing (`pack` + `verify_unobserved` + 688 B prefix) -/

/-- Digest idealisation on a single `client-quick` (`NonDegenerateCheck`) attempt:
`HostSha256` produces the same result as `Asm.oracleDigest H`. -/
def HostSha256AttemptIdealQuick (H : Hash) {S : Type} (st : StateOnlyMaskNonceStore S)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1) : Prop :=
  ∀ (val : StateOnlyAttemptSecrets) (s : S),
    prover.prove_masked_attempt_timed_with_digest
      prover.HostSha256.Insts.Aspis_coreDigestDigest32 st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled transport.Variant.S2 () val s () =
    prover.prove_masked_attempt_timed_with_digest
      Asm.oracleDigest st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled transport.Variant.S2 H val s ()

/-- Digest idealisation on `verifier.candidate.one_tx.pack`: `HostSha256` equals `Asm.oracleDigest H`. -/
def HostSha256PackIdealQuick (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (rawProof : Slice U8) : Prop :=
  verifier.candidate.one_tx.pack prover.HostSha256.Insts.Aspis_coreDigestDigest32 pub rawProof () =
    verifier.candidate.one_tx.pack Asm.oracleDigest pub rawProof H

/-- Digest idealisation on `verifier.candidate.one_tx.verify_unobserved`: `HostSha256` equals `Asm.oracleDigest H`. -/
def HostSha256VerifyIdealQuick (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (body : Slice U8) : Prop :=
  verifier.candidate.one_tx.verify_unobserved
      prover.HostSha256.Insts.Aspis_coreDigestDigest32 pub body () =
    verifier.candidate.one_tx.verify_unobserved Asm.oracleDigest pub body H

theorem retrying_digest_congr_quick {P S : Type}
    (pr : prover.AttemptSecretsProvider P)
    (st : StateOnlyMaskNonceStore S)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (H : Hash) (store : S) (p : P) (platform : I1.PlatformWord64)
    (hdig : HostSha256AttemptIdealQuick H st pub compiled) :
    prover.prove_masked_retrying_from_timed_with_digest
      prover.HostSha256.Insts.Aspis_coreDigestDigest32 pr st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled transport.Variant.S2 () store p () =
    prover.prove_masked_retrying_from_timed_with_digest
      Asm.oracleDigest pr st
      prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
      pub compiled transport.Variant.S2 H store p () := by
  rw [retrying_eq _ _ _ _ _ _ _ _ _ _ _ platform,
      retrying_eq _ _ _ _ _ _ _ _ _ _ _ platform]
  simp only [↓reduceIte]
  have hatt :
      prover.prove_masked_attempt_timed_with_digest
        prover.HostSha256.Insts.Aspis_coreDigestDigest32 st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled transport.Variant.S2 () =
      prover.prove_masked_attempt_timed_with_digest
        Asm.oracleDigest st
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled transport.Variant.S2 H := by
    funext val s c
    cases c
    exact hdig val s
  rw [hatt]

/-- The pure public byte-transformation stage of `RealR1_client.publication.finish_publication`,
parameterized by digest `(dg, d)`: runs `one_tx::pack` → `one_tx::verify_unobserved` →
`body.len == PROOF_BYTES` → `frame_for_publication` (688-byte `candidate_afterstate` prefix).
Reads NO witness, NO secret, NO entropy, and NO nonce store. -/
def pubFinishBytesWith {D : Type}
    (dg : aspis_core.digest.Digest32 D) (d : D)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (rawProof : Slice U8) :
    Result (core.result.Result (alloc.vec.Vec U8) RealR1_client.publication.PublicationError) := do
  let r ← verifier.candidate.one_tx.pack dg pub rawProof d
  match r with
  | .Ok body =>
    let s1 := alloc.vec.Vec.deref body
    let r1 ← verifier.candidate.one_tx.verify_unobserved dg pub s1 d
    match r1 with
    | .Ok _ =>
      let i := alloc.vec.Vec.len body
      let i1 ← verifier.candidate.one_tx.format.PROOF_BYTES
      if i != i1 then
        ok (.Err .PackedLength)
      else
        let s2 := alloc.vec.Vec.deref body
        let r2 ← RealR1_client.publication.frame_for_publication afterstate s2
        match r2 with
        | .Ok proof => ok (.Ok proof)
        | .Err error => ok (.Err (.Afterstate error))
    | .Err error => ok (.Err (.Prover error))
  | .Err error => ok (.Err (.Prover error))

/-- Public post-processing function mapping a core `Reply Wire` (57,607 B compact proof) to
the framed packed publication `Reply Wire` (688 B afterstate prefix + 55,815 B packed body). -/
def pubPostProcessWith {D : Type}
    (dg : aspis_core.digest.Digest32 D) (d : D)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (coreReply : Reply Wire) : Reply Wire :=
  match coreReply with
  | none => none
  | some (⟨x, rawBytes, key⟩, k) =>
    match bytesToSlice rawBytes with
    | none => none
    | some rawSlice =>
      extractOk (pubFinishBytesWith dg d pub afterstate rawSlice)
        (fun res =>
          match res with
          | .Ok framed => some (⟨x, vecToBytes framed, key⟩, k)
          | .Err _ => none)
        none

/-- Exact byte shape when `pubFinishBytesWith` succeeds with `ok (.Ok framed)`:
`framed` equals `pre ++ body` where `body` is the `one_tx::pack` output verified by
`one_tx::verify_unobserved` with `body.len = one_tx::format::PROOF_BYTES` and `pre` is
the 688-byte encoded `candidate_afterstate`. -/
theorem pubFinishBytesWith_ok_shape {D : Type}
    (dg : aspis_core.digest.Digest32 D) (d : D)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (rawProof : Slice U8) (framed : alloc.vec.Vec U8)
    (hok : pubFinishBytesWith dg d pub afterstate rawProof = ok (.Ok framed)) :
    ∃ (body : alloc.vec.Vec U8) (proofBytes : Usize),
      verifier.candidate.one_tx.pack dg pub rawProof d = ok (.Ok body) ∧
      verifier.candidate.one_tx.verify_unobserved dg pub (alloc.vec.Vec.deref body) d = ok (.Ok ()) ∧
      verifier.candidate.one_tx.format.PROOF_BYTES = ok proofBytes ∧
      alloc.vec.Vec.len body = proofBytes ∧
      RealR1_client.publication.frame_for_publication afterstate (alloc.vec.Vec.deref body) =
        ok (.Ok framed) := by
  unfold pubFinishBytesWith at hok
  obtain ⟨r, hr, h1⟩ := result_bind_eq_ok _ _ _ hok
  cases r with
  | Err e =>
    have hinj := Result.ok_injective h1
    cases hinj
  | Ok body =>
    obtain ⟨r1, hr1, h2⟩ := result_bind_eq_ok _ _ _ h1
    cases r1 with
    | Err e =>
      have hinj := Result.ok_injective h2
      cases hinj
    | Ok u =>
      cases u
      obtain ⟨i1, hi1, h3⟩ := result_bind_eq_ok _ _ _ h2
      by_cases hne : (alloc.vec.Vec.len body != i1) = true
      · rw [if_pos hne] at h3
        have hinj := Result.ok_injective h3
        cases hinj
      · rw [if_neg hne] at h3
        have hlen : alloc.vec.Vec.len body = i1 := by
          apply UScalar.eq_of_val_eq
          simpa [bne_iff_ne] using hne
        obtain ⟨r2, hr2, h4⟩ := result_bind_eq_ok _ _ _ h3
        cases r2 with
        | Err e =>
          have hinj := Result.ok_injective h4
          cases hinj
        | Ok proof =>
          have hpeq : proof = framed := core.result.Result.Ok.inj (Result.ok_injective h4)
          subst hpeq
          exact ⟨body, i1, hr, hr1, hi1, hlen, hr2⟩

/-- Under `HostSha256PackIdealQuick` and `HostSha256VerifyIdealQuick`, `pubFinishBytesWith`
with `HostSha256` equals `pubFinishBytesWith` with `Asm.oracleDigest H`. -/
theorem pubFinishBytesWith_host_eq_oracle
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (rawProof : Slice U8)
    (hpack : HostSha256PackIdealQuick H pub rawProof)
    (hver : ∀ body : Slice U8, HostSha256VerifyIdealQuick H pub body) :
    pubFinishBytesWith prover.HostSha256.Insts.Aspis_coreDigestDigest32 () pub afterstate rawProof =
      pubFinishBytesWith Asm.oracleDigest H pub afterstate rawProof := by
  unfold pubFinishBytesWith
  rw [hpack]
  congr 1
  funext r
  cases r with
  | Err e => rfl
  | Ok body =>
    dsimp only
    rw [hver (alloc.vec.Vec.deref body)]

/-- Exact relationship between `RealR1_client.publication.finish_publication` and
`pubFinishBytesWith HostSha256 ()` whenever `1 ≤ result.attempts.val ≤ 8` and
`entered = result.attempts`: `finish_publication` maps `.Ok proof` of `pubFinishBytesWith`
to `.Ok { proof, selected_account_index := wrapping_sub attempts 1, attempts, audit }` and
propagates `.Err` and non-`ok` identically. -/
theorem finish_publication_eq_map_pubFinishBytes
    (platform : I1.PlatformWord64)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (result : prover.RetriedProof) (entered : Usize)
    (hlo : 1 ≤ result.attempts.val) (hhi : result.attempts.val ≤ 8)
    (hent : entered = result.attempts) :
    RealR1_client.publication.finish_publication pub compiled result entered =
      (do
        let res ← pubFinishBytesWith prover.HostSha256.Insts.Aspis_coreDigestDigest32 ()
          pub compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref result.proof)
        match res with
        | .Ok proof =>
          ok (.Ok {
            proof,
            selected_account_index := Usize.wrapping_sub result.attempts 1#usize,
            attempts := result.attempts,
            audit := result.audit
          })
        | .Err e => ok (.Err e)) := by
  have hk : result.attempts.val - 1 < 8 := by omega
  have hatt_eq : result.attempts = count (result.attempts.val - 1 + 1) := by
    have hcv := count_val platform (result.attempts.val - 1 + 1) (by omega)
    apply UScalar.eq_of_val_eq
    omega
  obtain ⟨hne0, hle8, _⟩ := finish_publication_count_guards platform (result.attempts.val - 1) hk
  rw [← hatt_eq] at hne0 hle8
  have hne_ent : (result.attempts != entered) = false := by simp [hent]
  unfold RealR1_client.publication.finish_publication pubFinishBytesWith
  rw [if_neg hne0, if_neg hle8, if_neg (by simp [hne_ent])]
  simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc]
  congr 1
  funext r
  cases r with
  | Err e => simp only [bind_tc_eq, bind_ok]
  | Ok body =>
    simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
    congr 1
    funext r1
    cases r1 with
    | Err e => simp only [bind_tc_eq, bind_ok]
    | Ok u =>
      simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
      congr 1
      funext i1
      by_cases hneq : (alloc.vec.Vec.len body != i1) = true
      · simp only [hneq, ite_true, bind_tc_eq, bind_ok]
      · simp only [hneq, Bool.false_eq_true, ite_false, bind_tc_eq, Aeneas.Std.bind_assoc]
        congr 1
        funext r2
        cases r2 with
        | Ok proof => simp only [bind_tc_eq, bind_ok]
        | Err e => simp only [bind_tc_eq, bind_ok]

/-! ## 5. Per-Call Observation of `client-quick` `RealR1_client.publication.prove_for_publication` -/

/-- Wire reply and next nonce store of the `client-quick` emitted publication entry
`RealR1_client.publication.prove_for_publication`. On `.Ok pubOut`, exposes the framed packed
proof bytes `vecToBytes pubOut.proof`, selected key `(publicCoins pc idx).1`, and
`idx = pubOut.selected_account_index.val`; on every `.Err _`, collapses to `none`. -/
def emittedPubReplyAndStore
    (stStore : StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (pc : PC50) (store : Store) :
    Reply Wire × Store :=
  extractOk
    (RealR1_client.publication.prove_for_publication stStore (Asm.callEntropy available failure)
      pub compiled store (Asm.initialCallEntropy pc) (Asm.sourceCallerKeys pc))
    (fun ((res, _, _), nextStore) =>
      (match res with
       | .Ok pubOut =>
           let k := pubOut.selected_account_index.val
           some (⟨x, vecToBytes pubOut.proof, (publicCoins pc k).1⟩, k)
       | .Err _ => none,
       nextStore))
    (none, store)

/-- **Per-call wire observation of `client-quick` `RealR1_client.publication.prove_for_publication`
equals `pubPostProcessWith HostSha256 ()` applied to the core theorem's reply** — with ZERO
`FinishCompleteness` assumption (holds identically on `Ok`, `Err`, and non-`ok` branches of
`pack` / `verify_unobserved` / `frame_for_publication`). -/
theorem prove_for_publication_wire_reply_eq_postprocess
    (platform : I1.PlatformWord64)
    (stStore : StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store)
    (hdigAtt : HostSha256AttemptIdealQuick H stStore pub compiled) :
    (emittedPubReplyAndStore stStore pub compiled available failure x pc store).1 =
      pubPostProcessWith prover.HostSha256.Insts.Aspis_coreDigestDigest32 ()
        pub compiled.public_statement.candidate_afterstate
        (emittedClientQuickRetryReplyAndStore stStore pub compiled available failure x H pc store).1 := by
  unfold emittedPubReplyAndStore emittedClientQuickRetryReplyAndStore emittedRetryReplyAndStore
  rw [prove_for_publication_clientQuick_unfold]
  change (extractOk
    (do
      let q ←
        prover.prove_masked_retrying_from_timed_with_digest
          prover.HostSha256.Insts.Aspis_coreDigestDigest32
          (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (Asm.callEntropy available failure))
          stStore
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          pub compiled transport.Variant.S2 () store (Asm.initPublicationSecrets pc) ()
      match q.1 with
      | .Ok result1 =>
        let publication ←
          RealR1_client.publication.finish_publication pub compiled result1 q.2.2.1.entered
        ok ((publication, q.2.2.1.entropy, q.2.2.1.entered), q.2.1)
      | .Err error =>
        ok ((.Err (.Prover error), q.2.2.1.entropy, q.2.2.1.entered), q.2.1))
    _ (none, store)).1 = _
  rw [retrying_digest_congr_quick _ _ _ _ H _ _ platform hdigAtt]
  cases hcore :
      prover.prove_masked_retrying_from_timed_with_digest
        Asm.oracleDigest
        (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
          (Asm.callEntropy available failure))
        stStore
        prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
        pub compiled transport.Variant.S2 H store (Asm.initPublicationSecrets pc) () with
  | vis e k =>
    simp only [bind_tc_eq, bind_vis]
    rw [extractOk_not_ok _ _ _ (fun _ h => vis_not_ok h),
        extractOk_not_ok _ _ _ (fun _ h => vis_not_ok h)]
    rfl
  | div =>
    simp only [bind_tc_eq, bind_div]
    rw [extractOk_not_ok _ _ _ (fun _ h => div_not_ok h),
        extractOk_not_ok _ _ _ (fun _ h => div_not_ok h)]
    rfl
  | ret quad =>
    rcases quad with ⟨res, store1, provider, c1⟩
    simp only [bind_tc_eq, bind_ok]
    rw [extractOk_ok]
    cases res with
    | Err err =>
      simp only []
      rw [extractOk_ok]
      rfl
    | Ok rp =>
      simp only []
      have ⟨hent, hlo, hhi⟩ := retrying_pub_entered_and_bounds _ _ _ _ _ _ _ _ _ _ platform
        rp store1 provider c1 hcore
      have hfin := finish_publication_eq_map_pubFinishBytes platform pub compiled rp provider.entered
        hlo hhi hent
      rw [hfin]
      simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
      dsimp only [pubPostProcessWith]
      rw [bytesToSlice_vecToBytes rp.proof]
      dsimp only
      have hk : rp.attempts.val - 1 < 8 := by omega
      have hatt_eq : rp.attempts = count (rp.attempts.val - 1 + 1) := by
        have hcv := count_val platform (rp.attempts.val - 1 + 1) (by omega)
        apply UScalar.eq_of_val_eq
        omega
      obtain ⟨_, _, hsub⟩ := finish_publication_count_guards platform (rp.attempts.val - 1) hk
      rw [← hatt_eq] at hsub
      cases hpf : pubFinishBytesWith prover.HostSha256.Insts.Aspis_coreDigestDigest32 ()
          pub compiled.public_statement.candidate_afterstate (alloc.vec.Vec.deref rp.proof) with
      | vis e k =>
        simp only [bind_tc_eq, bind_vis]
        rw [extractOk_not_ok _ _ _ (fun _ h => vis_not_ok h),
            extractOk_not_ok _ _ _ (fun _ h => vis_not_ok h)]
      | div =>
        simp only [bind_tc_eq, bind_div]
        rw [extractOk_not_ok _ _ _ (fun _ h => div_not_ok h),
            extractOk_not_ok _ _ _ (fun _ h => div_not_ok h)]
      | ret pres =>
        simp only [bind_tc_eq, bind_ok]
        rw [extractOk_ok]
        cases pres with
        | Err e =>
          simp only [bind_tc_eq, bind_ok]
          rw [extractOk_ok]
        | Ok framed =>
          simp only [bind_tc_eq, bind_ok]
          rw [extractOk_ok]
          dsimp only
          rw [hsub]

/-- **Per-call `(wireReply, nextStore)` pair of `prove_for_publication`**: whenever
`pubFinishBytesWith` terminates (`ok _`, covering both `.Ok` and every `.Err`), both the wire
reply and the updated persistent nonce store agree with `(pubPostProcessWith ... coreReply, coreNextStore)`. -/
theorem prove_for_publication_pair_eq_postprocess
    (platform : I1.PlatformWord64)
    (stStore : StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store)
    (hdigAtt : HostSha256AttemptIdealQuick H stStore pub compiled)
    (hfinTerm : ∀ rawProof : Slice U8,
      ∃ r, pubFinishBytesWith prover.HostSha256.Insts.Aspis_coreDigestDigest32 ()
        pub compiled.public_statement.candidate_afterstate rawProof = ok r) :
    emittedPubReplyAndStore stStore pub compiled available failure x pc store =
      let core := emittedClientQuickRetryReplyAndStore stStore pub compiled available failure x H pc store
      (pubPostProcessWith prover.HostSha256.Insts.Aspis_coreDigestDigest32 ()
        pub compiled.public_statement.candidate_afterstate core.1, core.2) := by
  apply Prod.ext
  · exact prove_for_publication_wire_reply_eq_postprocess platform stStore pub compiled
      available failure x H pc store hdigAtt
  · unfold emittedPubReplyAndStore emittedClientQuickRetryReplyAndStore emittedRetryReplyAndStore
    rw [prove_for_publication_clientQuick_unfold]
    change (extractOk
      (do
        let q ←
          prover.prove_masked_retrying_from_timed_with_digest
            prover.HostSha256.Insts.Aspis_coreDigestDigest32
            (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
              (Asm.callEntropy available failure))
            stStore
            prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
            pub compiled transport.Variant.S2 () store (Asm.initPublicationSecrets pc) ()
        match q.1 with
        | .Ok result1 =>
          let publication ←
            RealR1_client.publication.finish_publication pub compiled result1 q.2.2.1.entered
          ok ((publication, q.2.2.1.entropy, q.2.2.1.entered), q.2.1)
        | .Err error =>
          ok ((.Err (.Prover error), q.2.2.1.entropy, q.2.2.1.entered), q.2.1))
      _ (none, store)).2 = _
    rw [retrying_digest_congr_quick _ _ _ _ H _ _ platform hdigAtt]
    cases hcore :
        prover.prove_masked_retrying_from_timed_with_digest
          Asm.oracleDigest
          (RealR1_client.publication.PublicationSecrets.Insts.Aspis_r1_cost_probeProverAttemptSecretsProvider
            (Asm.callEntropy available failure))
          stStore
          prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck
          pub compiled transport.Variant.S2 H store (Asm.initPublicationSecrets pc) () with
    | vis e k =>
      simp only [bind_tc_eq, bind_vis]
      rw [extractOk_not_ok _ _ _ (fun _ h => vis_not_ok h),
          extractOk_not_ok _ _ _ (fun _ h => vis_not_ok h)]
    | div =>
      simp only [bind_tc_eq, bind_div]
      rw [extractOk_not_ok _ _ _ (fun _ h => div_not_ok h),
          extractOk_not_ok _ _ _ (fun _ h => div_not_ok h)]
    | ret quad =>
      rcases quad with ⟨res, store1, provider, c1⟩
      simp only [bind_tc_eq, bind_ok]
      rw [extractOk_ok]
      cases res with
      | Err err =>
        simp only []
        rw [extractOk_ok]
      | Ok rp =>
        simp only []
        have ⟨hent, hlo, hhi⟩ := retrying_pub_entered_and_bounds _ _ _ _ _ _ _ _ _ _ platform
          rp store1 provider c1 hcore
        have hfin := finish_publication_eq_map_pubFinishBytes platform pub compiled rp provider.entered
          hlo hhi hent
        rw [hfin]
        simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
        obtain ⟨pres, hpf⟩ := hfinTerm (alloc.vec.Vec.deref rp.proof)
        rw [hpf]
        cases pres with
        | Err e =>
          simp only [bind_tc_eq, bind_ok]
          rw [extractOk_ok]
        | Ok framed =>
          simp only [bind_tc_eq, bind_ok]
          rw [extractOk_ok]

/-- Oracle-parameterized version: under `HostSha256AttemptIdealQuick`, `HostSha256PackIdealQuick`,
and `HostSha256VerifyIdealQuick`, the wire reply of `client-quick` `prove_for_publication`
equals `pubPostProcessWith Asm.oracleDigest H` applied to the core reply — a purely public
oracle-aided function of `(pub, candidate_afterstate, coreReply, H)`. -/
theorem prove_for_publication_wire_reply_eq_oracle_postprocess
    (platform : I1.PlatformWord64)
    (stStore : StateOnlyMaskNonceStore Store)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (available : Fin 8 → Fin 16 → Bool)
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (x : AspisRR.Public) (H : Hash) (pc : PC50) (store : Store)
    (hdigAtt : HostSha256AttemptIdealQuick H stStore pub compiled)
    (hdigPack : ∀ rawProof : Slice U8, HostSha256PackIdealQuick H pub rawProof)
    (hdigVer : ∀ body : Slice U8, HostSha256VerifyIdealQuick H pub body) :
    (emittedPubReplyAndStore stStore pub compiled available failure x pc store).1 =
      pubPostProcessWith Asm.oracleDigest H
        pub compiled.public_statement.candidate_afterstate
        (emittedClientQuickRetryReplyAndStore stStore pub compiled available failure x H pc store).1 := by
  rw [prove_for_publication_wire_reply_eq_postprocess platform stStore pub compiled
    available failure x H pc store hdigAtt]
  generalize (emittedClientQuickRetryReplyAndStore stStore pub compiled available failure x H pc store).1 = cr
  cases cr with
  | none => rfl
  | some wk =>
    rcases wk with ⟨⟨x0, rawBytes, key⟩, k⟩
    dsimp only [pubPostProcessWith]
    cases bytesToSlice rawBytes with
    | none => rfl
    | some rawSlice =>
      dsimp only
      rw [pubFinishBytesWith_host_eq_oracle H pub compiled.public_statement.candidate_afterstate
        rawSlice (hdigPack rawSlice) hdigVer]

/-! ## 6. Campaign-Level Public Post-Processing Corollary -/

/-- Apply `pubPostProcessWith HostSha256 ()` (i.e. `one_tx::pack` + `verify_unobserved` +
`PROOF_BYTES` + 688-byte `frame_for_publication`) to every honest `.reply` in a campaign
transcript, looking up `(pub, candidate_afterstate)` solely from the public input `x`. -/
def postProcessSeen
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (s : Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit) :
    Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit :=
  match s with
  | .reply reply =>
    match reply with
    | none => .reply none
    | some (⟨x, rawBytes, key⟩, k) =>
      let idx := Multi.lookup (compiledRows (anyTable U')) fallback x
      .reply (pubPostProcessWith prover.HostSha256.Insts.Aspis_coreDigestDigest32 ()
        (compiledPubOf U' idx)
        (compiledOfTable U' idx).public_statement.candidate_afterstate
        (some (⟨x, rawBytes, key⟩, k)))
  | other => other

/-- Post-process an entire campaign observation by applying `postProcessSeen` to every visible
transcript event, pairing the core observation with its public `finish_publication` image. -/
def postProcessCampaignObs
    (U' : List CompiledPayment) (fallback : Fin (anyTable U').length)
    (obs : Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit)) :
    (Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit)) ×
    (Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit)) :=
  (obs, (obs.1, obs.2.map (postProcessSeen U' fallback)))

/-- **Campaign-level data-processing corollary**: observing BOTH the core `client-quick`
campaign observation AND its `finish_publication` (`one_tx::pack` + `verify_unobserved` +
688-byte `frame_for_publication` with fixed `HostSha256`) image satisfies the exact same
`≤ ((q + k + n + p : Nat) : ℚ) / 2^100` bound with zero new hypotheses.
(When `HostSha256` inside `pack`/`verify_unobserved` is instead charged against the random
oracle `d.oracle`, the ROM query budget increases by `136n` for `pack` and `1,111` distinct /
`1,247` raw queries per proof for `verify_unobserved` — AUDIT 28 HIGH-2.) -/
theorem privacy_many_payments_emitted_client_quick_with_postprocess
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (hdistinct : U.Pairwise (fun a b => anyPub a ≠ anyPub b))
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (hpair : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (optBranch : PTOP.R2L.C.OptionTryBranchSome)
    (revBits : PTOP.R2L.C.StdU32ReverseBits)
    (hmapQ : ArrayMapQueryWords8)
    (tryReserveContents : PTOP.R2L.C.StdVecTryReserveExactContents)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (intoIter : StdVecIntoIterU16)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (htry_arr : StdTryFromSliceArrayRow)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hopt64 : StdOptionEqU64)
    (hunwrap : StdResultUnwrapOrElseCircle)
    (zRow : ZeroizingArray32Row)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (wrap64 : Array U8 64#usize → zeroize.Zeroizing (Array U8 64#usize))
    (row32 : Asm.ZeroizingArrayRow 32#usize wrap32)
    (row64 : Asm.ZeroizingArrayRow 64#usize wrap64)
    (hasref32 : ZeroizingAsRef32Row wrap32)
    (stStore : StateOnlyMaskNonceStore Store)
    (hres_agree : ∀ (store : Store) (digest nonce : State),
      match reserve digest nonce store with
      | none => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (false, store)
      | some ns => stStore.reserve store (sourceState digest) (sourceState nonce) = ok (true, ns))
    (hAlloc57 : NativeAllocationSuccess Stage57AllocationRequirements)
    (halloc : Stage4AllocSuccess)
    (havail8 : NativeAllocationSuccess Stage8AllocationRequirements)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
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
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder) (q k n p : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hstore : st0.nonces.length ≤ 2^80)
    (outside : Bytes → State)
    (tailSeed : WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 realModelNonDegenerateCheck)))))
    (failure : Fin 8 → Fin 16 → getrandom_1.error.Error)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hclass : ManySpend.CampOwn.Class C q k n p)
    (test :
      (Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit)) ×
      (Bool × List (Seen AspisRR.Public ManySpend.Request Wire Bytes State Unit)) → Prop) :
    let U' := U.map (withCombinedGuard4 realModelNonDegenerateCheck)
    let c0' := withCombinedGuard4 realModelNonDegenerateCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U'
    let serialize := payloadSerializer compactProofVecOfPublication
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform (i2_tryReserveContents_of_c tryReserveContents) htz
      (fun i => returned_withCombinedGuard4 U realModelNonDegenerateCheck returned _ (anyTable_mem U' i))
      (fun i => weights_withCombinedGuard4 U realModelNonDegenerateCheck weights_total _ (anyTable_mem U' i))
      (fun i => evaluation_withCombinedGuard4 U realModelNonDegenerateCheck evaluation_total _ (anyTable_mem U' i))
      mu nu
      (fun i => hmu_withCombinedGuard4 U realModelNonDegenerateCheck mu hmu _ (anyTable_mem U' i))
      (fun i => hnu_withCombinedGuard4 U realModelNonDegenerateCheck nu hnu _ (anyTable_mem U' i))
      walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RPq := ManySpend.Quick.AllSlots.quickProviderAllSlots rows fallback entry side rel st0 blankStore A
      realModelTraceGuard realModelGuard4 realModelNonDegenerateCheck cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    let ownLaw := ManySpend.PublicSampler.tapeLaw (PublicCampaign.walletLaw mu nu side.keys) p
    let L := randCampaignLaw attAdapter rows fallback entry st0 blankStore cost charges serialize exposed
      env n p outside tailSeed C side rel ownLaw
    distributionDistance
      (L.mass (fun d => test (postProcessCampaignObs U' fallback
        (emittedClientQuickCampaignObs U' fallback entry rel st0 stStore A failure env C d))))
      (L.mass (fun d => test (postProcessCampaignObs U' fallback
        (pobservation (pexecution RPq env .simulated () C d))))) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  privacy_many_payments_emitted_client_quick
    U c0 h0 hdistinct platform mapRow reserve72
    hco htz hrange hpair sortAdopted dedupAdopted optBranch revBits hmapQ
    tryReserveContents sortTotal dedupTotal intoIter mt1 mt2 mt3 htry_arr
    hmap hclone hopt64 hunwrap zRow wrap32 wrap64 row32 row64 hasref32
    stStore hres_agree hAlloc57 halloc havail8 weights_total evaluation_total
    returned A hA heg htg hg4 mu nu hmu hnu walletKeys
    st0 ownWallet ownEffects cost charges exposed D q k n p hn1 hn hstore
    outside tailSeed failure C hclass (fun obs => test (postProcessCampaignObs (U.map (withCombinedGuard4 realModelNonDegenerateCheck))
      (anyFallback (U.map (withCombinedGuard4 realModelNonDegenerateCheck))
        (withCombinedGuard4 realModelNonDegenerateCheck c0) (List.mem_map_of_mem h0)) obs))

#print axioms frame_for_publication_prefix_688
#print axioms pubFinishBytesWith_ok_shape
#print axioms retrying_pub_entered_and_bounds
#print axioms prove_for_publication_wire_reply_eq_postprocess
#print axioms prove_for_publication_pair_eq_postprocess
#print axioms prove_for_publication_wire_reply_eq_oracle_postprocess
#print axioms privacy_many_payments_emitted_client_quick_with_postprocess

end PTOP.R2L.FixQuick
end
