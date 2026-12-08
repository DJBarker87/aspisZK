import R2LExitsStagesNoTransport

noncomputable section
namespace PTOP.R2L.Exits
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm
set_option autoImplicit false

/-! ## Stage 2 & Stage 3: Mask/D seed & expander block query equality (no arithmetic transport) -/

/-- Stage 2 expander block: `mask_expand_model_address` matches `ExtraFrame.expand false`. -/
theorem stage2_mask_block_queries_eq (H : Hash) (seed : State) (counter : U64) :
    let addr := digestAddress (expanderParts MASK_EXPAND_DOMAIN (sourceState seed) counter)
    (eval H (.ask addr fun block => .done (ok block))).1 =
      reads H [ExtraFrame.expand false seed counter.val] := by
  simp only [mask_expand_model_address, eval, reads, answer, List.map_cons, List.map_nil]

/-- Stage 3 `dSeed` prefix: `privateBindingProgram` + `dSeedParts` emits the exact two queries
`[bindingFrame ctx, ExtraFrame.dSeed (answer H (bindingFrame ctx)) srcSeed]`. -/
theorem stage3_d_seed_queries_eq {A : Type} (H : Hash) (ctx : Context) (srcSeed : State)
    (next : State → Program Bytes State (Result A)) :
    let af := bindingFrame ctx
    let df := ExtraFrame.dSeed (answer H af) srcSeed
    (eval H (privateBindingProgram (sourceState ctx.binding)
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) fun binding =>
        .ask (digestAddress (dSeedParts binding (Array.to_slice (sourceState srcSeed))))
          fun dseed => next dseed)).1 =
      reads H [af, df] ++ (eval H (next (answer H df))).1 := by
  unfold privateBindingProgram
  rw [context_encode_source, result_program_ok,
    source_private_binding_address ctx.binding ctx.digest ctx.nonce]
  simp only [eval]
  rw [source_d_seed_address (H (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address)
    srcSeed]
  rfl

/-- Stage 3 expander block: `source_expand_model_address` matches `ExtraFrame.expand true`. -/
theorem stage3_d_block_queries_eq (H : Hash) (seed : State) (counter : U64) :
    let addr := digestAddress (expanderParts PROFILE21_SOURCE_EXPAND_DOMAIN (sourceState seed) counter)
    (eval H (.ask addr fun block => .done (ok block))).1 =
      reads H [ExtraFrame.expand true seed counter.val] := by
  simp only [source_expand_model_address, eval, reads, answer, List.map_cons, List.map_nil]

/-! ## Stage 5 (and C2 / Stage 8 folded tree): Merkle leaf & parent node query equality -/

/-- Stage 5 / C2 / Stage 8 leaf hash: `privateLeafHashProgram` emits the exact model leaf query
`frameAddress x (.leaf (sourceByte tag) (value.val.map sourceByte) salt)`.
Arithmetic transport needed only to equate `value.val.map sourceByte` with the model's encoded
fibre payload (`Encoder` / `Arith5`). -/
theorem stage5_leaf_hash_queries_eq {A : Type} (H : Hash) (x : Public)
    (tag : U8) (value : Slice U8) (salt : State)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    let addr := frameAddress x (.leaf (sourceByte tag) (value.val.map sourceByte) salt)
    (eval H (privateLeafHashProgram tag value (sourceState salt) next)).1 =
      (addr, H addr) :: (eval H (next (sourceState (H addr)))).1 := by
  unfold privateLeafHashProgram
  have haddr : digestAddress (privateLeafParts tag value (sourceState salt)) =
      frameAddress x (.leaf (sourceByte tag) (value.val.map sourceByte) salt) := by
    rw [private_leaf_hash_address]
    rfl
  simp only [eval, haddr]

/-- Stage 5 / C2 / Stage 8 internal Merkle node: `binaryParentProgram` emits the exact model node
query `frameAddress x (.node l r)` with zero arithmetic transport. -/
theorem stage5_parent_hash_queries_eq {A : Type} (H : Hash) (x : Public) (l r : State)
    (next : Array U8 32#usize → Program Bytes State (Result A)) :
    let addr := frameAddress x (.node l r)
    (eval H (binaryParentProgram (sourceState l) (sourceState r) next)).1 =
      (addr, H addr) :: (eval H (next (sourceState (H addr)))).1 := by
  unfold binaryParentProgram
  have haddr : digestAddress (binaryParentParts (sourceState l) (sourceState r)) =
      frameAddress x (.node l r) := by
    rw [binary_parent_address]
    rfl
  simp only [eval, haddr]

/-! ## Stage 6 & Stage 7: Semantic transcript init & row framing (rows 0..1, 2..14, 25..26) -/

theorem semantic_transcript_new_model_address (x : Public) (pubBytes : Slice U8) (root : State)
    (lenU32 : U32) (hpub : pubBytes.val.map sourceByte = x.pubBytes)
    (hlen : lenU32.val = x.pubBytes.length) :
    digestAddress (semanticTranscriptNewParts (core.num.U32.to_le_bytes lenU32)
      pubBytes (sourceState root)) = frameAddress x (.start root) := by
  have hdom : r1_wire.DOMAIN.val.map sourceByte =
      AspisR1.RawTranscriptFrameBytes.semanticDomain := by
    simp only [r1_wire.DOMAIN, Array.to_slice, Slice.from_val, Array.make_val,
      AspisR1.RawTranscriptFrameBytes.semanticDomain]
    decide
  have hle : le x.pubBytes.length 4 =
      AspisR1.RawTranscriptFrameBytes.lengthBytes x.pubBytes.length := by
    simp only [le, AspisR1.RawTranscriptFrameBytes.lengthBytes, List.ofFn_succ, List.ofFn_zero]
    rfl
  simp only [digestAddress, semanticTranscriptNewParts, Array.to_slice, Array.make_val,
    Slice.from_val, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
    List.map_nil, hdom, u32_le_bytes, hlen, hle, hpub, sourceState_bytes]
  have h0 : sourceByte 0#u8 = 0 := rfl
  rw [h0]
  simp only [frameAddress, AspisRR.Fixed.semanticStartAddress,
    AspisR1.RawTranscriptFrameBytes.publicInit, List.append_assoc]

/-- Stage 6 init: `semanticTranscriptNewProgram` emits the exact model start query
`frameAddress x (.start root)`. -/
theorem stage6_semantic_new_queries_eq {A : Type} (H : Hash) (x : Public)
    (pubBytes : Slice U8) (root : State) (lenU32 : U32)
    (htry : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from (Slice.len pubBytes) =
      ok (.Ok lenU32))
    (hpub : pubBytes.val.map sourceByte = x.pubBytes)
    (hlen : lenU32.val = x.pubBytes.length)
    (next : core.result.Result (r1_wire.SemanticTranscript Hash) r1_wire.Error →
      Program Bytes State (Result A)) :
    let addr := frameAddress x (.start root)
    (eval H (semanticTranscriptNewProgram H pubBytes (sourceState root) next)).1 =
      (addr, H addr) :: (eval H (next (.Ok
        { state := sourceState (H addr), hash := H, next_row := 0#u8 }))).1 := by
  unfold semanticTranscriptNewProgram
  simp only [htry, core.result.Result.map_err, result_program_ok,
    semantic_transcript_new_model_address x pubBytes root lenU32 hpub hlen, eval]

/-- Stage 6 (rows 0..1, 2..14) & Stage 7 (rows 25..26): for every oracle `H`, every state `s`,
every `row : U8`, and every framed record `framed : Slice U8` whose bytes equal `framed4 tag p`,
`semanticSampleBlockValidatedProgram` emits the EXACT 3 duplex oracle queries of
`PVSim.Causal.rowCode4 x s row.val tag p`. -/
theorem stage6_7_semantic_row_queries_eq {A : Type} (H : Hash) (x : Public)
    (s : State) (row : U8) (tag : Fin 256) (p : Bytes) (framed : Slice U8)
    (hframed : framed.val.map sourceByte = framed4 tag p)
    (next : (core.result.Result (Array U8 32#usize) r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    let z := rowAnswers4 x H s row.val tag p
    (eval H (semanticSampleBlockValidatedProgram
      { state := sourceState s, hash := H, next_row := row } row framed next)).1 =
      (eval H (rowCode4 x s row.val tag p)).1 ++
        (eval H (next (.Ok (sourceState z.squeezed),
          { state := sourceState z.advanced, hash := H,
            next_row := U8.wrapping_add row 1#u8 }))).1 := by
  have hrow : sourceByte (U8.wrapping_add 160#u8 row) =
      ⟨(0xa0 + row.val) % 256, by omega⟩ := by
    apply Fin.ext
    simp only [sourceByte, U8.wrapping_add, UScalar.wrapping_add, UScalar.val, UScalarTy.numBits,
      BitVec.toNat_add]
    have h160 : (160#u8).bv.toNat = 160 := rfl
    rw [h160]
    omega
  have habsorb : digestAddress (semanticAbsorbParts (sourceState s) row framed) =
      frameAddress x (.semantic s row.val tag p) := by
    simp only [digestAddress, semanticAbsorbParts, Array.to_slice, Array.make_val, Slice.from_val,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      sourceState_bytes, hframed, List.append_assoc]
    change bytes s ++ ([sourceByte 0#u8, sourceByte (U8.wrapping_add 160#u8 row)] ++ framed4 tag p) =
      frameAddress x (.semantic s row.val tag p)
    rw [hrow]
    rfl
  have hsq : ∀ a : State, duplexSqueezeAddr (sourceState a) = frameAddress x (.challenge a) := by
    intro a
    simp only [duplexSqueezeAddr, sourceState_bytes]
    rfl
  have hadv : ∀ a : State, duplexAdvanceAddr (sourceState a) = frameAddress x (.advance a) := by
    intro a
    simp only [duplexAdvanceAddr, sourceState_bytes]
    rfl
  unfold semanticSampleBlockValidatedProgram
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, eval, habsorb, hsq, hadv]
  rw [rowCode4_eval]
  rfl

#print axioms stage2_mask_block_queries_eq
#print axioms stage3_d_seed_queries_eq
#print axioms stage3_d_block_queries_eq
#print axioms stage5_leaf_hash_queries_eq
#print axioms stage5_parent_hash_queries_eq
#print axioms semantic_transcript_new_model_address
#print axioms stage6_semantic_new_queries_eq
#print axioms stage6_7_semantic_row_queries_eq
end PTOP.R2L.Exits
end
