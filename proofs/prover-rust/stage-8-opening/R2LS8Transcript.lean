import R2LS8PrefixSetup
import Pin3ConTranscriptTotal

/-!
# Stage 8 Transcript Value-Level Equivalence (`R2LS8Transcript`)

Connects the emitted Stage 8 transcript steps inside `Stage8PrefixWitness` directly to
the model's `OpeningFrame5` / `blockAnswers5`:
1. `query_error_transcript`: `prover.query_error .Transcript = ok .Rejected`
2. `transcript_new_eq_model`: `w8.t0 = { state := sourceState s0, hash := H }`
3. `transcript_block_eq_model`: `PTOP.R2L.Gm.transcriptBlockProgram` returns
   `(sourceState b.squeezed, { state := sourceState b.advanced, hash := H })`
4. `transcript_scalar_eq_model`: `transcriptScalarProgram` returns `(val, t')` with
   `t' = { state := sourceState b.advanced, hash := H }`,
   `transcript.Transcript.scalar oracleDigest tr row payload nonzero = ok (val, t')`, and
   `val` equal to `gamma_sample`/`ordinary_sample` of `sourceState b.squeezed`
5. `transcript_queries_eq_source`: `transcript.Transcript.queries oracleDigest t4 31#u8 fbytes = ok (qres, t5)`
6. `transcript_scalar_k_row32_const`: discharges the row-32 continuation invariance `hrho`
   unconditionally via `Pin3Con.qm31_sample_total`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- On `verifier.Error.Transcript` (query exhaustion), `prover.query_error` returns `.Rejected`. -/
theorem query_error_transcript :
    prover.query_error verifier.Error.Transcript = ok verifier.Error.Rejected := by
  unfold prover.query_error verifier.Error.Insts.CoreCmpPartialEqError.eq
  simp [verifier.Error.read_discriminant, bind_ok]

/-- `transcriptNewProgram H (sourceState semState) .S2` produces the exact model start state
`s0 = H (OpeningFrame5.start 2 semState).address`. -/
theorem transcript_new_eq_model
    (H : Hash) (semState : State) (t0 : transcript.Transcript Hash)
    (ht0 : (eval H (transcriptNewProgram H (sourceState semState) .S2
      (fun out => .done (ok out)))).2 = ok t0) :
    t0 = { state := sourceState (H (OpeningFrame5.start 2 semState).address), hash := H } := by
  have haddr : digestAddress (transcriptNewParts 2#u8 (sourceState semState)) =
      (OpeningFrame5.start 2 semState).address := by
    have h1 := stage8_transcript_new_queries_eq H semState (fun _ => .done (ok ()))
    unfold transcriptNewProgram at h1
    have htag : transport.Variant.tag .S2 = ok 2#u8 := rfl
    rw [htag, result_program_ok] at h1
    simp only [eval, List.cons.injEq, Prod.mk.injEq] at h1
    exact h1.1.1
  unfold transcriptNewProgram at ht0
  have htag : transport.Variant.tag .S2 = ok 2#u8 := rfl
  rw [eval_resultProgram_ok_x8 H htag] at ht0
  simp only [eval, haddr] at ht0
  exact (Result.ok_injective ht0).symm

/-- `PTOP.R2L.Gm.transcriptBlockProgram` at state `sourceState s` evaluates `blockAnswers5 H s row payload`. -/
theorem transcript_block_eq_model {A : Type}
    (_platform : I1.PlatformWord64)
    (H : Hash) (s : State) (row : U8) (payload : Slice U8)
    (hlen : payload.val.length < 2 ^ 32)
    (_hrow_lt : row.val < 96)
    (k : (Array U8 32#usize) × transcript.Transcript Hash → Program Bytes State (Result A)) :
    let b := blockAnswers5 H s row.val (payload.val.map sourceByte)
    (eval H (PTOP.R2L.Gm.transcriptBlockProgram { state := sourceState s, hash := H } row payload k)).2 =
      (eval H (k (sourceState b.squeezed, { state := sourceState b.advanced, hash := H }))).2 := by
  have hcast : (UScalar.cast .U32 (Slice.len payload)).val = payload.val.length := by
    simp only [UScalar.cast, Slice.len, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hlen
  have hrow : sourceByte (U8.wrapping_add 160#u8 row) = ⟨(0xa0 + row.val) % 256, by omega⟩ := by
    apply Fin.ext
    change (U8.wrapping_add 160#u8 row).val % 256 = (160 + row.val) % 256
    simp only [U8.wrapping_add, UScalar.wrapping_add, UScalar.val, UScalarTy.numBits, BitVec.toNat_add]
    have h160 : (160#u8).bv.toNat = 160 := rfl
    rw [h160]
    omega
  have habsorb : digestAddress (transcriptAbsorbParts (sourceState s) row payload) =
      (OpeningFrame5.absorb s row.val (payload.val.map sourceByte)).address := by
    rw [transcript_absorb_model_address, u32_le_bytes, hcast, hrow]
    simp only [AspisV8R19.DuplexFrames.absorb, OpeningFrame5.address, List.length_map,
      List.append_assoc]
  unfold PTOP.R2L.Gm.transcriptBlockProgram
  simp only [eval, habsorb, blockAnswers5, OpeningFrame5.address,
    AspisV8R19.DuplexFrames.squeeze, AspisV8R19.DuplexFrames.advance]

/-- `transcriptScalarProgram` at state `sourceState s` returns `(val, t')` where:
1. `t' = { state := sourceState b.advanced, hash := H }`,
2. `transcript.Transcript.scalar oracleDigest tr row payload nonzero = ok (val, t')`,
3. `gamma_sample`/`ordinary_sample` of `sourceState b.squeezed` returns `ok val`. -/
theorem transcript_scalar_eq_model
    (platform : I1.PlatformWord64)
    (H : Hash) (s : State) (row : U8) (payload : Slice U8) (nonzero : Bool)
    (hlen : payload.val.length < 2 ^ 32)
    (hrow_lt : row.val < 96)
    (val : aspis_core.field.wide_exact.WideExact) (t' : transcript.Transcript Hash)
    (ht : (eval H (transcriptScalarProgram { state := sourceState s, hash := H } row payload nonzero
      (fun out => .done (ok out)))).2 = ok (val, t')) :
    let b := blockAnswers5 H s row.val (payload.val.map sourceByte)
    t' = { state := sourceState b.advanced, hash := H } ∧
    transcript.Transcript.scalar oracleDigest { state := sourceState s, hash := H }
      row payload nonzero = ok (val, t') ∧
    (if nonzero then sampler.gamma_sample (sourceState b.squeezed)
      else sampler.ordinary_sample (sourceState b.squeezed)) = ok val := by
  have hsrc :
      transcript.Transcript.scalar oracleDigest { state := sourceState s, hash := H }
        row payload nonzero = ok (val, t') := by
    have hsp := transcript_scalar_source_program H { state := sourceState s, hash := H } rfl
      row payload nonzero (fun out => .done (ok out))
    have hbind : Aeneas.Std.bind
        (transcript.Transcript.scalar oracleDigest { state := sourceState s, hash := H }
          row payload nonzero)
        (fun out => (eval H (.done (ok out))).2) =
        transcript.Transcript.scalar oracleDigest { state := sourceState s, hash := H }
          row payload nonzero := by
      simp [eval]
    rw [← hbind, hsp, ht]
  unfold transcriptScalarProgram at ht
  rw [transcript_block_eq_model platform H s row payload hlen hrow_lt] at ht
  dsimp only at ht
  cases nonzero with
  | true =>
    obtain ⟨w, hw⟩ := gamma_sample_total platform
      (sourceState (blockAnswers5 H s row.val (payload.val.map sourceByte)).squeezed)
    simp only [↓reduceIte] at ht ⊢
    rw [eval_resultProgram_ok_x8 H hw] at ht
    simp only [eval] at ht
    have heq := Result.ok_injective ht
    have hw_eq : w = val := congrArg Prod.fst heq
    have ht_eq := congrArg Prod.snd heq
    exact ⟨ht_eq.symm, hsrc, hw_eq ▸ hw⟩
  | false =>
    obtain ⟨w, hw⟩ := ordinary_sample_total platform
      (sourceState (blockAnswers5 H s row.val (payload.val.map sourceByte)).squeezed)
    simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
    rw [eval_resultProgram_ok_x8 H hw] at ht
    simp only [eval] at ht
    have heq := Result.ok_injective ht
    have hw_eq : w = val := congrArg Prod.fst heq
    have ht_eq := congrArg Prod.snd heq
    exact ⟨ht_eq.symm, hsrc, hw_eq ▸ hw⟩

/-- Direct bridge from `transcriptQueriesProgram` returning `ok (qres, t5)` to
`transcript.Transcript.queries oracleDigest t4 31#u8 fbytes = ok (qres, t5)`. -/
theorem transcript_queries_eq_source
    (H : Hash) (t4 : transcript.Transcript Hash) (ht4_hash : t4.hash = H)
    (fbytes : Slice U8)
    (qres : core.result.Result (Array U32 22#usize) verifier.Error)
    (t5 : transcript.Transcript Hash)
    (ht5 : (eval H (transcriptQueriesProgram t4 31#u8 fbytes
      (fun out => .done (ok out)))).2 = ok (qres, t5)) :
    transcript.Transcript.queries oracleDigest t4 31#u8 fbytes = ok (qres, t5) := by
  have hsp := transcript_queries_source_program H t4 ht4_hash 31#u8 fbytes
    (fun out => .done (ok out))
  have hbind : Aeneas.Std.bind (transcript.Transcript.queries oracleDigest t4 31#u8 fbytes)
      (fun out => (eval H (.done (ok out))).2) =
      transcript.Transcript.queries oracleDigest t4 31#u8 fbytes := by
    simp [eval]
  rw [← hbind, hsp, ht5]

/-- Unconditional row-32 continuation invariance (`hrho` for `suffix_*` lemmas):
`transcriptScalarKProgram t5 32#u8 [] k` always succeeds and passes its result to `k`. -/
theorem transcript_scalar_k_row32_const {A : Type}
    (H : Hash) (t5 : transcript.Transcript Hash)
    (k : aspis_core.field.QM31 × transcript.Transcript Hash → Program Bytes State (Result A))
    (res : Result A) (hk : ∀ x, (eval H (k x)).2 = res) :
    (eval H (transcriptScalarKProgram t5 32#u8 (Array.to_slice (Std.Array.empty U8)) k)).2 =
      res := by
  unfold transcriptScalarKProgram PTOP.R2L.Gm.transcriptBlockProgram
  simp only [eval]
  obtain ⟨q, hq, _⟩ := qm31_sample_total _
  rw [eval_resultProgram_ok_x8 H hq]
  obtain ⟨we, hwe⟩ := wide_exact_from_qm31_total q
  rw [eval_resultProgram_ok_x8 H hwe]
  exact hk _

#print axioms query_error_transcript
#print axioms transcript_new_eq_model
#print axioms transcript_block_eq_model
#print axioms transcript_scalar_eq_model
#print axioms transcript_queries_eq_source
#print axioms transcript_scalar_k_row32_const

end PTOP.R2L.S8
end
