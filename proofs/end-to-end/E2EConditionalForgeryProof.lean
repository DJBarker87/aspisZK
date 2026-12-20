import AspisHonestStoredAlignment
import AspisSemanticSumcheckInitial
import AspisSemanticSumcheckRound
import AspisSemanticCarriedFields
import AspisAcceptanceSemanticCut
import AspisAcceptanceParserCut
import AspisBlitzRustAllocLeaf

/-!
# E2EConditionalForgeryProof — Concrete 55,815-Byte Protocol-Consistency Forgery Proof & Valid-Shape Proof (B12-2, B12-4)

Lightweight verifier-only module (no Pool/Campaign imports) defining:
1. `forgedProof55815`: concrete 55,815-byte forged proof (Variant::S2, valid packed framing and
   canonical field encodings, inconsistent round-0 sumcheck boundary equation `p_0(0) + p_0(1) =
   0 ≠ 1`), proving:
   - `forgedProof55815_len`: length `= 55815`,
   - `forgedProof55815_tag`: Variant::S2 tag byte `[8]? = some 2#u8`,
   - `forgedProof55815_parse_and_scan`: under `ContractReserve` and `VerifierSevenAllocsOK`,
     BOTH `parse_packed_shape forgedProof55815 = .ok (.Ok ())` AND
     `canonical_scan forgedProof55815 = .ok (.Ok ())`,
   - **`forgedProof55815_verify_never_ok_any_digest`**: for **EVERY** `Digest32` instance `d`
     (including BOTH `dig H` for every SHA-256 oracle `H` AND `AspisX1.SolanaDigest` used by
     `process_r1_cost_probe_instruction`!) and EVERY public statement `pub`,
     `verify_unobserved d pub forgedProof55815 () ≠ .ok (.Ok ())`.
2. `validShapeProof55815`: concrete non-zero 55,815-byte Variant::S2 packed proof (with consistent
   round-0 sumcheck boundary `0 + 0 = 0`, tag byte `[8]? = some 2#u8`, passing `parse_packed_shape`
   and `canonical_scan`) used to populate `mkConcreteVerifierInfraDeploy.proofData` (B12-4).

**Honest classification (Audit B11/B12)**: `forgedProof55815`'s rejection is a deterministic,
oracle-independent **protocol-consistency rejection** at sumcheck round 0 (`Error::Boundary 0`:
row-15 polynomial sum `p_0(0) + p_0(1) = 0 ≠ 1` against row-14 `maskSum = 1`), occurring before
`semantic_rounds` queries the hash oracle, squeezes `alpha[0]`, reads `challenges`/`pub`, or
checks Merkle/FRI openings. It is NOT a cryptographic (hash-oracle-dependent) rejection.

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AspisE2E.ConditionalForgery

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisRefine
open AspisR1
open AspisR1.OraclePortCompactDraft
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)

def forgedZeroLow : SemanticCoefficientCodec.LowWide := ⟨0, rfl⟩

def forgedOneLow : SemanticCoefficientCodec.LowWide := ⟨1, rfl⟩

def forgedZeroCoeffs : SemanticCoefficientCodec.Coefficients := fun _ => forgedZeroLow

/-- Semantic prefix with initial sumcheck claim `1` (row `14`) and zero round polynomials
(rows `15..24`), violating the round-0 sumcheck equation `p_0(0) + p_0(1) = claim` (`0 ≠ 1`). -/
def forgedSemFull : SemanticPrefixCodec.Full := fun i =>
  if h2 : i.val = 2 then
    ⟨.c2Root (fun _ => 0), by simpa [SemanticRecordCodec.validRow] using h2⟩
  else if h14 : i.val = 14 then
    ⟨.maskSum forgedOneLow, by simpa [SemanticRecordCodec.validRow] using h14⟩
  else if hpoly : 15 ≤ i.val then
    ⟨.polynomial forgedZeroCoeffs, by simpa [SemanticRecordCodec.validRow] using hpoly⟩
  else
    ⟨.empty, by simp only [SemanticRecordCodec.validRow]; omega⟩

private def forgedR0 : State := fun _ => 0
private def forgedR2 : State := fun _ => 0
private def forgedA : Fin 116 → SemanticCoefficientCodec.LowWide := fun _ => forgedZeroLow
private def forgedB : Fin 29 → SemanticCoefficientCodec.LowWide := fun _ => forgedZeroLow
private def forgedY1 : Fin 29 → SemanticCoefficientCodec.LowWide := fun _ => forgedZeroLow
private def forgedInactive : Fin 8 → AspisWideTower.WideExact := fun _ => 0
private def forgedPolys : Fin 71 → AspisWideTower.WideExact := fun _ => 0
private def forgedC1 : Nat → MixedLeafEncoding.C1 := fun _ _ => (fun _ => 0, 0)
private def forgedC2 : Nat → MixedLeafEncoding.C2 := fun _ _ _ => 0
private def forgedV : Nat → FoldedLeafCodec.Folded := fun _ _ => 0
private def forgedS : Nat → Nat → State := fun _ _ _ => 0
private def forgedN0 : Fin (32 * 296) → Fin 256 := fun _ => 0
private def forgedN1 : Fin (32 * 296) → Fin 256 := fun _ => 0
private def forgedN2 : Fin (32 * 254) → Fin 256 := fun _ => 0
private def forgedPairs : Fin 6 → HonestCertificate.Pair := fun _ => (0, 0)

def forgedWire : Bytes :=
  HonestStoredRun.stored forgedR0 forgedR2 forgedSemFull forgedA forgedB forgedY1
    forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs

def forgedParsed : Parsed :=
  HonestStoredRun.parsed forgedR0 forgedR2 forgedSemFull forgedA forgedB forgedY1
    forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs

theorem forgedWire_len : forgedWire.length = 55815 := by
  simp only [forgedWire, HonestStoredRun.stored, List.length_append,
    HonestStoredRun.preCertificate_length, HonestCertificate.certificate_length]

private def u8OfByte (b : Fin 256) : U8 :=
  UScalar.ofNat b.val (by change b.val ≤ 255; omega)

/-- Concrete 55,815-byte forged proof slice (Variant::S2, valid packed framing and canonical field
encodings, inconsistent round-0 sumcheck equation `0 + 0 = 1`). -/
def forgedProof55815 : Slice U8 :=
  Slice.from (forgedWire.map u8OfByte) (by rw [List.length_map, forgedWire_len]; scalar_tac)

theorem forgedProof55815_len : forgedProof55815.val.length = 55815 := by
  simp only [forgedProof55815, Slice.from_val, List.length_map, forgedWire_len]

theorem forgedProof55815_tag : forgedProof55815.val[8]? = some 2#u8 := by
  have h8 : forgedWire[8]? = some 2 :=
    (HonestStoredAlignment.physical forgedR0 forgedR2 forgedSemFull forgedA forgedB forgedY1
      forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs).2
  simp only [forgedProof55815, Slice.from_val, List.getElem?_map, h8, Option.map_some]
  rfl

theorem forgedProof55815_codecModelBytes :
    AspisRefine.codecModelBytes forgedProof55815 = forgedWire := by
  simp only [AspisRefine.codecModelBytes, forgedProof55815, Slice.from_val, List.map_map]
  have hfun : (fun x : Fin 256 =>
      (⟨(u8OfByte x).val, by have hb := U8.le_max (u8OfByte x); change (u8OfByte x).val ≤ 255 at hb; omega⟩ :
        AspisR1.RetainedFieldByteCodec.Byte)) = id := by
    funext x
    apply Fin.ext
    rfl
  simpa [Function.comp_def] using congrArg (fun f => forgedWire.map f) hfun

theorem forgedProof55815_parseSummed :
    AspisOneTx.parseSummed (AspisRefine.codecModelBytes forgedProof55815) = some forgedParsed := by
  rw [forgedProof55815_codecModelBytes]
  exact HonestStoredRun.stored_parse forgedR0 forgedR2 forgedSemFull forgedA forgedB forgedY1
    forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs

/-- Under `ContractReserve` and `VerifierSevenAllocsOK` (derived from `cWdr` with zero completeness
rows), `forgedProof55815` passes BOTH `parse_packed_shape` and `canonical_scan`. -/
theorem forgedProof55815_parse_and_scan
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape forgedProof55815 = .ok (.Ok ()) ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan forgedProof55815 = .ok (.Ok ()) := by
  have h := AspisBlitzRustAlloc.parseSummed_source_cut_alloc ContractReserve hAlloc
    forgedProof55815 forgedParsed forgedProof55815_parseSummed
  exact ⟨h.1, h.2.1⟩

private theorem forgedZeroPoly_eq_zero :
    SemanticCoefficientCodec.polynomial forgedZeroCoeffs = 0 := by
  unfold SemanticCoefficientCodec.polynomial forgedZeroCoeffs forgedZeroLow
  simp

private theorem semanticAfterPrefix_ok_implies_verify_finish_any
    (d : AspisX1.aspis_core.digest.Digest32 Unit) (pub : AspisRefine.Join.Public)
    (p : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix)
    (sem : AspisX1.aspis_r1_cost_probe.r1_semantic.Verified Unit)
    (h : Parser.semanticAfterPrefix d pub () p = .ok (.Ok sem)) :
    ∃ t challenges,
      AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved d pub p t challenges =
        .ok (.Ok sem) := by
  unfold Parser.semanticAfterPrefix at h
  obtain ⟨r1, _, h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r1 with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at h
    obtain ⟨⟨r2, val1⟩, _, h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r2 with
    | Err _ =>
      simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok val2 =>
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at h
      exact ⟨val1, val2, h⟩

private theorem verify_finish_ok_implies_semantic_rounds_any
    (d : AspisX1.aspis_core.digest.Digest32 Unit) (pub : AspisRefine.Join.Public)
    (p : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix)
    (t : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
    (challenges : AspisX1.aspis_core.state_only_prefix.r0.Challenges)
    (sem : AspisX1.aspis_r1_cost_probe.r1_semantic.Verified Unit)
    (h : AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved d pub p t challenges = .ok (.Ok sem)) :
    ∃ running alpha t1,
      AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_rounds d p t = .ok (.Ok (running, alpha, t1)) := by
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.verify_finish_unobserved at h
  obtain ⟨r0, hs, h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r0 with
  | Err _ =>
    simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok st =>
    rcases st with ⟨running, alpha, t1⟩
    exact ⟨running, alpha, t1, hs⟩

private theorem semantic_rounds_ok_implies_round0_eq_any
    (d : AspisX1.aspis_core.digest.Digest32 Unit)
    (p : AspisX1.aspis_r1_cost_probe.r1_wire.Prefix)
    (t : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
    (running : AspisX1.aspis_core.field.QM31)
    (alpha : Array AspisX1.aspis_core.field.QM31 10#usize)
    (t1 : AspisX1.aspis_r1_cost_probe.r1_wire.SemanticTranscript Unit)
    (h14 : SemanticRecordCodec.decode 14
      (AspisRefine.codecModelBytes (SemanticTranscript.recordAt p 14#u8)) =
      some ⟨.maskSum forgedOneLow, by simp [SemanticRecordCodec.validRow]⟩)
    (h15 : SemanticRecordCodec.decode 15
      (AspisRefine.codecModelBytes (SemanticTranscript.recordAt p 15#u8)) =
      some ⟨.polynomial forgedZeroCoeffs, by simp [SemanticRecordCodec.validRow]⟩)
    (hRounds : AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_rounds d p t = .ok (.Ok (running, alpha, t1))) :
    False := by
  unfold AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_rounds at hRounds
  obtain ⟨r14, hvr14, hRounds⟩ := Relation.bind_ok_inv _ _ _ hRounds
  cases r14 with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at hRounds
  | Ok vr14 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hRounds
    obtain ⟨r14d, hd14, hRounds⟩ := Relation.bind_ok_inv _ _ _ hRounds
    cases r14d with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at hRounds
    | Ok a14 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hRounds
      obtain ⟨claim, hi14, hRounds⟩ := Relation.bind_ok_inv _ _ _ hRounds
      obtain ⟨r0, hR0, hRounds⟩ := Relation.bind_ok_inv _ _ _ hRounds
      cases r0 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at hRounds
      | Ok _ =>
        have hRow15 : U8.wrapping_add 15#u8 (UScalar.cast .U8 0#usize) = 15#u8 := by
          apply UScalar.eq_of_val_eq
          simp only [U8.wrapping_add_val_eq, UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by scalar_tac)
        unfold AspisX1.aspis_r1_cost_probe.r1_semantic.semantic_round at hR0
        simp only [lift, bind_ok, hRow15] at hR0
        obtain ⟨r15, hvr15, hR0⟩ := Relation.bind_ok_inv _ _ _ hR0
        cases r15 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at hR0
        | Ok vr15 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hR0
          obtain ⟨r15d, hd15, hR0⟩ := Relation.bind_ok_inv _ _ _ hR0
          cases r15d with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame] at hR0
          | Ok a15 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at hR0
            obtain ⟨b0, hBnd, _, hBndAbs⟩ := AspisRefine.Semantic.semantic_boundary_polynomial a15
            have hClaim := AspisRefine.Messages.semantic_initial_claim_values p vr14 a14 claim forgedOneLow
              hvr14 hd14 hi14 h14
            have hVr15Eq := AspisRefine.SemanticTranscript.validated_record_success p 15#u8 vr15 hvr15
            obtain ⟨hl15, hx15⟩ := AspisRefine.Messages.semantic_polynomial_low_sequence ⟨15, by decide⟩ (by decide)
              (AspisRefine.SemanticTranscript.recordAt p 15#u8) forgedZeroCoeffs h15
            have hDec15 := AspisRefine.Messages.decode_k_low28 ⟨15#u8, AspisRefine.SemanticTranscript.recordAt p 15#u8⟩
              28 (by decide) hl15 forgedZeroCoeffs hx15 0#usize (by scalar_tac) a15 (hVr15Eq ▸ hd15)
            have hPolyMap := AspisRefine.Semantic.semanticPolynomial_map a15 forgedZeroCoeffs (fun j => (hDec15 j).2)
            have hNe : b0 ≠ claim := by
              intro hEq; subst hEq
              have h0 : AspisRefine.Semantic.maskEmbed (AspisRefine.absQM31 b0) = 0 := by
                rw [hBndAbs]; unfold AspisRefine.Semantic.maskEmbed; rw [map_add]
                have hEv : ∀ x : AspisV8R15.ExactTowerBase.QM31Exact,
                    (algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact)
                      ((AspisRefine.Semantic.semanticPolynomial a15).eval x) =
                    (SemanticCoefficientCodec.polynomial forgedZeroCoeffs).eval
                      ((algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact) x) := by
                  intro x; rw [← hPolyMap, Polynomial.eval_map_apply]
                rw [hEv 0, hEv 1, forgedZeroPoly_eq_zero]; simp
              have h1 : AspisRefine.Semantic.maskEmbed (AspisRefine.absQM31 b0) = 1 := hClaim.2
              rw [h0] at h1; exact zero_ne_one h1
            rw [hBnd, bind_ok, Parser.qm31_ne_result, decide_eq_true hNe, bind_ok] at hR0
            simp only [↓reduceIte] at hR0
            cases Result.ok_injective hR0

/-- **Universal Protocol-Consistency Rejection for ANY `Digest32` Instance (Round-0 Sumcheck Boundary)**:
For **EVERY** `Digest32` instance `d` (including `dig H` for every SHA-256 oracle `H` AND
`AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32` used by `process_r1_cost_probe_instruction`)
and EVERY public statement `pub`, `verify_unobserved d pub forgedProof55815 ()` rejects at the
first sumcheck boundary check (`p_0(0) + p_0(1) = 0 ≠ 1`, `Error::Boundary 0`) with zero hash calls.
This is an oracle-independent algebraic consistency rejection, not a cryptographic rejection. -/
theorem forgedProof55815_verify_never_ok_any_digest
    (d : AspisX1.aspis_core.digest.Digest32 Unit) (pub : AspisRefine.Join.Public) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      d pub forgedProof55815 () ≠ .ok (.Ok ()) := by
  intro hOk
  have hHooked : AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_hooked
      d pub forgedProof55815 () .NONE = .ok (.Ok ()) := hOk
  obtain ⟨_, _, _, _, parsed, source, _, hParse, _, hAbs, hCont, _⟩ :=
    Parser.verify_success_parser_cut d pub forgedProof55815 () .NONE hHooked
  have hParsedEq : parsed = forgedParsed :=
    Option.some.inj (hParse.symm.trans forgedProof55815_parseSummed)
  subst hParsedEq
  obtain ⟨sem, hSemAfter, _⟩ :=
    Parser.prepare_prefix_success d pub () .NONE
      (Array.repeat 29#usize AspisX1.aspis_core.field.wide_exact.WideExact.ZERO) _ source _ hCont
  obtain ⟨t, challenges, hFinish⟩ := semanticAfterPrefix_ok_implies_verify_finish_any d pub source.2 sem hSemAfter
  obtain ⟨running, alpha, t1, hRounds⟩ := verify_finish_ok_implies_semantic_rounds_any d pub source.2 t challenges sem hFinish
  have recbytes (row : U8) (hr : row.val < 27) :
      AspisRefine.codecModelBytes (SemanticTranscript.recordAt source.2 row) =
        rowBytes forgedParsed row.val := by
    rw [← hAbs]
    generalize forgedProof55815 = pf
    simp only [SemanticTranscript.recordAt_bytes, Parser.abstractPackedParsed, rowBytes, ite_eq_left hr]
    rfl
  have hRowEnc (i : Fin 25) :
      rowBytes forgedParsed i.val = SemanticRecordCodec.encode (forgedSemFull i) :=
    HonestStoredAlignment.semantic_row forgedR0 forgedR2 forgedSemFull forgedA forgedB forgedY1
      forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs i
  have h14 : SemanticRecordCodec.decode 14
      (AspisRefine.codecModelBytes (SemanticTranscript.recordAt source.2 14#u8)) =
      some ⟨.maskSum forgedOneLow, by simp [SemanticRecordCodec.validRow]⟩ := by
    rw [recbytes 14#u8 (by scalar_tac)]
    have h14v : (14#u8 : U8).val = (14 : Fin 25).val := rfl
    rw [h14v, hRowEnc 14, SemanticRecordCodec.decode_encode]
    rfl
  have h15 : SemanticRecordCodec.decode 15
      (AspisRefine.codecModelBytes (SemanticTranscript.recordAt source.2 15#u8)) =
      some ⟨.polynomial forgedZeroCoeffs, by simp [SemanticRecordCodec.validRow]⟩ := by
    rw [recbytes 15#u8 (by scalar_tac)]
    have h15v : (15#u8 : U8).val = (15 : Fin 25).val := rfl
    rw [h15v, hRowEnc 15, SemanticRecordCodec.decode_encode]
    simp [forgedSemFull]
  exact semantic_rounds_ok_implies_round0_eq_any d source.2 t running alpha t1 h14 h15 hRounds

/-- Specialization of `forgedProof55815_verify_never_ok_any_digest` to `dig H` for every SHA-256 oracle `H`. -/
theorem forgedProof55815_verify_never_ok
    (H : Bytes → State) (pub : AspisRefine.Join.Public) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      (dig H) pub forgedProof55815 () ≠ .ok (.Ok ()) :=
  forgedProof55815_verify_never_ok_any_digest (dig H) pub

/-- Specialization of `forgedProof55815_verify_never_ok_any_digest` to the emitted Solana SDK digest
`AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32`. -/
theorem forgedProof55815_verify_never_ok_solana
    (pub : AspisRefine.Join.Public) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub forgedProof55815 () ≠ .ok (.Ok ()) :=
  forgedProof55815_verify_never_ok_any_digest AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub

/-! ## Non-Zero Valid-Shape 55,815-Byte Proof (For `mkConcreteVerifierInfraDeploy.proofData`, B12-4) -/

/-- Semantic prefix with consistent round-0 sumcheck equation `0 + 0 = 0` (`maskSum = 0`, zero
round polynomials) for the non-zero valid-shape proof buffer witness in `mkConcreteVerifierInfraDeploy`. -/
def validShapeSemFull : SemanticPrefixCodec.Full := fun i =>
  if h2 : i.val = 2 then
    ⟨.c2Root (fun _ => 0), by simpa [SemanticRecordCodec.validRow] using h2⟩
  else if h14 : i.val = 14 then
    ⟨.maskSum forgedZeroLow, by simpa [SemanticRecordCodec.validRow] using h14⟩
  else if hpoly : 15 ≤ i.val then
    ⟨.polynomial forgedZeroCoeffs, by simpa [SemanticRecordCodec.validRow] using hpoly⟩
  else
    ⟨.empty, by simp only [SemanticRecordCodec.validRow]; omega⟩

def validShapeWire : Bytes :=
  HonestStoredRun.stored forgedR0 forgedR2 validShapeSemFull forgedA forgedB forgedY1
    forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs

def validShapeParsed : Parsed :=
  HonestStoredRun.parsed forgedR0 forgedR2 validShapeSemFull forgedA forgedB forgedY1
    forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs

theorem validShapeWire_len : validShapeWire.length = 55815 := by
  simp only [validShapeWire, HonestStoredRun.stored, List.length_append,
    HonestStoredRun.preCertificate_length, HonestCertificate.certificate_length]

/-- Concrete non-zero 55,815-byte Variant::S2 packed proof (tag byte `[8]? = some 2#u8`, passing
`parse_packed_shape` and `canonical_scan`, with consistent round-0 sumcheck `0 + 0 = 0`). -/
def validShapeProof55815 : Slice U8 :=
  Slice.from (validShapeWire.map u8OfByte) (by rw [List.length_map, validShapeWire_len]; scalar_tac)

theorem validShapeProof55815_len : validShapeProof55815.val.length = 55815 := by
  simp only [validShapeProof55815, Slice.from_val, List.length_map, validShapeWire_len]

theorem validShapeProof55815_tag : validShapeProof55815.val[8]? = some 2#u8 := by
  have h8 : validShapeWire[8]? = some 2 :=
    (HonestStoredAlignment.physical forgedR0 forgedR2 validShapeSemFull forgedA forgedB forgedY1
      forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs).2
  simp only [validShapeProof55815, Slice.from_val, List.getElem?_map, h8, Option.map_some]
  rfl

theorem validShapeProof55815_codecModelBytes :
    AspisRefine.codecModelBytes validShapeProof55815 = validShapeWire := by
  simp only [AspisRefine.codecModelBytes, validShapeProof55815, Slice.from_val, List.map_map]
  have hfun : (fun x : Fin 256 =>
      (⟨(u8OfByte x).val, by have hb := U8.le_max (u8OfByte x); change (u8OfByte x).val ≤ 255 at hb; omega⟩ :
        AspisR1.RetainedFieldByteCodec.Byte)) = id := by
    funext x; apply Fin.ext; rfl
  simpa [Function.comp_def] using congrArg (fun f => validShapeWire.map f) hfun

theorem validShapeProof55815_parseSummed :
    AspisOneTx.parseSummed (AspisRefine.codecModelBytes validShapeProof55815) = some validShapeParsed := by
  rw [validShapeProof55815_codecModelBytes]
  exact HonestStoredRun.stored_parse forgedR0 forgedR2 validShapeSemFull forgedA forgedB forgedY1
    forgedInactive forgedPolys forgedC1 forgedC2 forgedV forgedS forgedN0 forgedN1 forgedN2 forgedPairs

theorem validShapeProof55815_parse_and_scan
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK) :
    AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.parse_packed_shape validShapeProof55815 = .ok (.Ok ()) ∧
    AspisX1.aspis_r1_cost_probe.verifier.candidate.canonical_scan validShapeProof55815 = .ok (.Ok ()) := by
  have h := AspisBlitzRustAlloc.parseSummed_source_cut_alloc ContractReserve hAlloc
    validShapeProof55815 validShapeParsed validShapeProof55815_parseSummed
  exact ⟨h.1, h.2.1⟩

#print axioms forgedProof55815_len
#print axioms forgedProof55815_tag
#print axioms forgedProof55815_parse_and_scan
#print axioms forgedProof55815_verify_never_ok_any_digest
#print axioms forgedProof55815_verify_never_ok
#print axioms forgedProof55815_verify_never_ok_solana
#print axioms validShapeProof55815_len
#print axioms validShapeProof55815_tag
#print axioms validShapeProof55815_parse_and_scan

end AspisE2E.ConditionalForgery
