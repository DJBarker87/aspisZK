import R2LExitsInactiveBalance

noncomputable section
namespace PTOP.R2L.Exits
open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm
set_option autoImplicit false

/-! ## Stage 1: Prelude (`[statement, precommit]`) — zero arithmetic transport -/

/-- Stage 1: for every oracle `H`, `modelPreludeProgram` (which equals `timedPreludeProgram` for
every `CompileReturn32` via `compiled_prelude_model_program`) issues the exact same two prelude
oracle queries as `PVSim.Prelude.prelude` / `PVSim.Causal.preludeCode` on `.S2`. -/
theorem stage1_prelude_queries_eq {A : Type} (H : Hash) (pub : AspisRR.Public) (nonce : State)
    (next : StateOnlyHidingContext → Array U8 32#usize → Program Bytes State (Result A)) :
    let pf := ExtraFrame.statement pub.pubBytes
    let digest := answer H pf
    let bf := ExtraFrame.precommit pub.pubBytes 2 digest nonce
    let binding := answer H bf
    (eval H (modelPreludeProgram pub nonce next)).1 =
      reads H [pf, bf] ++
        (eval H (next (timedSourceContext (sourceState digest) (sourceState nonce))
          (sourceState binding))).1 := by
  simp only [modelPreludeProgram, eval, reads, answer, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]

/-! ## Stage 4: Private salts (`saltTrace(0x71)`, `saltTrace(0xf1)`, and Stage 8's `0x72`) — zero arithmetic transport -/

/-- Single step of `derivePrivateSaltsLoopProgram`: on a valid context and `Zeroizing` `as_ref`
returning `sourceState seed`, `leafSaltProgram` issues the exact 2 queries
`[bindingFrame ctx, saltFrame H ctx seed (sourceByte tag) index.val]`. -/
theorem stage4_leaf_salt_queries_eq {A : Type} (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context)
    (tag : U8) (index : U32) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed)))
    (next : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
      Program Bytes State (Result A)) :
    (eval H (leafSaltProgram reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) tag index next)).1 =
      reads H [bindingFrame ctx, saltFrame H ctx seed (sourceByte tag) index.val] ++
        (eval H (next (.Ok (sourceState
          (answer H (saltFrame H ctx seed (sourceByte tag) index.val)))))).1 := by
  unfold leafSaltProgram privateBindingProgram
  rw [hval, result_program_ok, context_encode_source, result_program_ok, hbind, hnonce]
  rw [source_private_binding_address ctx.binding ctx.digest ctx.nonce]
  simp only [eval, hseed, result_program_ok]
  rw [source_leaf_salt_address (H (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address)
    ctx.nonce tag index seed]
  rfl

/-- Full salt loop: for every oracle `H`, every tag (`0x71`, `0xf1`, `0x72`), and every `n`
(`index.val + n ≤ 2^18`), `derivePrivateSaltsLoopProgram` (assuming `Vec.push` succeeds on each
step, guaranteed by `PlatformWord64` for `2^18 < 2^64`) emits the EXACT same oracle query list
as `PVSim.Causal.saltsCode ctx seed (sourceByte tag) (List.range' index.val n)`. -/
theorem stage4_salts_loop_queries_eq {A : Type} (_platform : I1.PlatformWord64) (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context)
    (tag : U8) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed))) :
    ∀ (n : Nat) (index : Usize) (salts : alloc.vec.Vec (Array U8 32#usize))
      (next : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error →
        Program Bytes State (Result A)),
      index.val + n ≤ 2 ^ 18 →
      salts.val.length + n ≤ 2 ^ 18 →
      (∀ res, (eval H (next res)).1 = []) →
      (eval H (derivePrivateSaltsLoopProgram reserved
        (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
        tag n index (.Ok salts) next)).1 =
        (eval H (saltsCode ctx seed (sourceByte tag) (List.range' index.val n))).1 := by
  intro n
  induction n with
  | zero =>
    intro index salts next _ _ hnext
    simp [derivePrivateSaltsLoopProgram, saltsCode, eval, hnext]
  | succ m ih =>
    intro index salts next hidx hlen hnext
    unfold derivePrivateSaltsLoopProgram derivePrivateSaltStepProgram
    rw [stage4_leaf_salt_queries_eq H reserved ctx tag (UScalar.cast .U32 index) seed hbind hnonce hval hseed]
    have hcast : (UScalar.cast .U32 index).val = index.val := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by change index.val < 2 ^ 32; omega)
    have hpush : ∃ salts1, alloc.vec.Vec.push salts
        (sourceState (answer H (saltFrame H ctx seed (sourceByte tag) (UScalar.cast .U32 index).val))) =
        ok salts1 ∧ salts1.val.length = salts.val.length + 1 := by
      have hlt : salts.val.length < Usize.max := by
        have hmax := PlatformWord.usize_max_ge
        omega
      obtain ⟨salts1, h1, hval1⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec salts _ hlt)
      exact ⟨salts1, h1, by simp [hval1]⟩
    obtain ⟨salts1, hpush_eq, hlen1⟩ := hpush
    have hstep : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      PlatformWord.usize_wrapping_add_one index (by omega)
    simp only [core.result.Result.map_err, result_program_ok, hpush_eq]
    rw [ih (Std.Usize.wrapping_add index 1#usize) salts1 next (by omega) (by omega) hnext]
    rw [hstep, hcast, saltsCode_eval, saltsCode_eval]
    simp [List.range'_succ, reads]

/-! ## Stage 8 Transcript framing: `Transcript.new` and `blockCode5` (rows 27..30, 32) — zero arithmetic transport -/

private theorem transcript_new_domain_ascii :
    "UNPROVED:R1:PRIVATE-SALTED:P3".toUTF8.toList =
      ([85, 78, 80, 82, 79, 86, 69, 68, 58, 82, 49, 58, 80, 82, 73, 86, 65, 84, 69, 45,
        83, 65, 76, 84, 69, 68, 58, 80, 51] : List UInt8) := by
  have size : "UNPROVED:R1:PRIVATE-SALTED:P3".toUTF8.size = 29 := rfl
  simp only [ByteArray.toList]
  repeat' (rw [ByteArray.toList.loop]; simp only [size, Nat.reduceLT, Nat.reduceAdd, ite_true, ite_false])
  decide

theorem transcript_new_model_address (s : State) :
    digestAddress (transcriptNewParts 2#u8 (sourceState s)) =
      (OpeningFrame5.start 2 s).address := by
  have hdom : transcriptNewDomain.val.map sourceByte = ascii "UNPROVED:R1:PRIVATE-SALTED:P3" := by
    simp only [transcriptNewDomain, Array.to_slice, Slice.from_val, Array.make_val, ascii,
      transcript_new_domain_ascii]
    decide
  simp only [digestAddress, transcriptNewParts, OpeningFrame5.address, Array.to_slice,
    Array.make_val, Slice.from_val, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, sourceState_bytes, hdom, List.append_assoc]
  rfl

/-- Stage 8 start: `transcriptNewProgram` on `.S2` emits the exact same single oracle query as
`OpeningFrame5.start 2 semState` in `PVSim.Causal.openingCode`. -/
theorem stage8_transcript_new_queries_eq {A : Type} (H : Hash) (semState : State)
    (next : transcript.Transcript Hash → Program Bytes State (Result A)) :
    let addr := (OpeningFrame5.start 2 semState).address
    (eval H (transcriptNewProgram H (sourceState semState) .S2 next)).1 =
      (addr, H addr) :: (eval H (next { state := sourceState (H addr), hash := H })).1 := by
  unfold transcriptNewProgram
  simp only [transport.Variant.tag, result_program_ok, transcript_new_model_address, eval]

/-- Stage 8 block framing (rows 27, 28, 29, 30, 32): for every oracle `H`, every state `s`,
every `row : U8`, and every payload `payload : Slice U8` with length `< 2^32`,
`transcriptBlockProgram` emits the EXACT same 3 duplex oracle queries as `PVSim.Causal.blockCode5`. -/
theorem stage8_transcript_block_queries_eq {A : Type} (_platform : I1.PlatformWord64)
    (H : Hash) (s : State) (row : U8) (payload : Slice U8)
    (hlen : payload.val.length < 2 ^ 32)
    (next : (Array U8 32#usize) × transcript.Transcript Hash → Program Bytes State (Result A)) :
    let b := blockAnswers5 H s row.val (payload.val.map sourceByte)
    (eval H (transcriptBlockProgram { state := sourceState s, hash := H } row payload next)).1 =
      (eval H (blockCode5 s row.val (payload.val.map sourceByte))).1 ++
        (eval H (next (sourceState b.squeezed, { state := sourceState b.advanced, hash := H }))).1 := by
  have hcast : (UScalar.cast .U32 (Slice.len payload)).val = payload.val.length := by
    simpa [Slice.len] using PlatformWord.cast_usize_to_u32_val (Slice.len payload) (by simpa [Slice.len] using hlen)
  have hrow : sourceByte (U8.wrapping_add 160#u8 row) =
      ⟨(0xa0 + row.val) % 256, by omega⟩ := by
    apply Fin.ext
    simp only [sourceByte, U8.wrapping_add, UScalar.wrapping_add, UScalar.val, UScalarTy.numBits,
      BitVec.toNat_add]
    have h160 : (160#u8).bv.toNat = 160 := rfl
    rw [h160]
    omega
  have habsorb : digestAddress (transcriptAbsorbParts (sourceState s) row payload) =
      (OpeningFrame5.absorb s row.val (payload.val.map sourceByte)).address := by
    rw [transcript_absorb_model_address, u32_le_bytes, hcast, hrow]
    simp only [AspisV8R19.DuplexFrames.absorb, OpeningFrame5.address, List.length_map,
      List.append_assoc]
  unfold transcriptBlockProgram
  rw [blockCode5_eval]
  simp only [eval, habsorb, blockAnswers5, Block5.reads, OpeningFrame5.address,
    AspisV8R19.DuplexFrames.squeeze, AspisV8R19.DuplexFrames.advance,
    List.cons_append, List.nil_append]

/-- Stage 8 final row 32 (`rho`, empty payload `[]`): needs ZERO arithmetic transport at all. -/
theorem stage8_row32_queries_eq (platform : I1.PlatformWord64) (H : Hash) (s : State) :
    (eval H (transcriptScalarKProgram { state := sourceState s, hash := H }
      32#u8 (Array.to_slice (Std.Array.empty U8)) (fun _ => .done (ok ())))).1 =
    (eval H (blockCode5 s 32 [])).1 := by
  unfold transcriptScalarKProgram
  have hlen : (Array.to_slice (Std.Array.empty U8)).val.length < 2 ^ 32 := by decide
  rw [stage8_transcript_block_queries_eq platform H s 32#u8 _ hlen]
  have htail : ∀ (x : Array U8 32#usize),
      (eval H (resultProgram (sampler.qm31_sample x)
        fun out => resultProgram (aspis_core.field.wide_exact.WideExact.from_qm31 out)
          fun _ => Program.done (ok ()))).1 = [] := by
    intro _
    apply resultProgram_queries_nil; intro _
    apply resultProgram_queries_nil; intro _
    rfl
  rw [htail, List.append_nil]
  rfl

#print axioms stage1_prelude_queries_eq
#print axioms stage4_leaf_salt_queries_eq
#print axioms stage4_salts_loop_queries_eq
#print axioms transcript_new_model_address
#print axioms stage8_transcript_new_queries_eq
#print axioms stage8_transcript_block_queries_eq
#print axioms stage8_row32_queries_eq
end PTOP.R2L.Exits
end
