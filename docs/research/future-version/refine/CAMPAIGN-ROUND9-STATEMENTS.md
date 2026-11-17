# Round 9 full statement and axioms audit

Exact stdout from `CAMPAIGN-r9-audit-2` (exit 0, X20).

```lean
AspisCampaign.SourceObservations.error_log_exact : ∀ (e : AspisX1.aspis_r1_cost_probe.verifier.Error),
  Eq.{1} (AspisX1.error_log e) (Aeneas.Std.Result.ok.{0} (AspisCampaign.SourceObservations.errorText e))
'AspisCampaign.SourceObservations.error_log_exact' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AspisCampaign.SourceObservations.error_exact : ∀ (e : AspisX1.aspis_r1_cost_probe.verifier.Error),
  Eq.{1} (AspisX1.error e) do
    AspisX1.solana_msg.sol_log (AspisCampaign.SourceObservations.errorText e)
    Aeneas.Std.Result.ok.{0} AspisX1.solana_program_error.ProgramError.InvalidInstructionData
'AspisCampaign.SourceObservations.error_exact' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.solana_msg.sol_log]
AspisCampaign.SourceObservations.finish_rejected : ∀ (inst : AspisX1.aspis_core.digest.Digest32.{0} Unit)
  (s : AspisRefine.Stage2.Statement) (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (e : AspisX1.aspis_r1_cost_probe.verifier.Error),
  Eq.{1} (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved inst pub proof ())
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} e)) →
    Eq.{1} (AspisRefine.Stage2.finish inst s pub proof) do
      let pe ← AspisX1.error e
      Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} pe)
'AspisCampaign.SourceObservations.finish_rejected' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 AspisX1.solana_msg.sol_log,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SourceObservations.instruction_not_admitted : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice.{0} AspisX1.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice.{0} Aeneas.Std.U8),
  Eq.{1} (AspisX1.pool_route.admitted data) (Aeneas.Std.Result.ok.{0} Bool.false) →
    Eq.{1} (AspisX1.process_r1_cost_probe_instruction program accounts data)
      (Aeneas.Std.Result.ok.{0}
        (Aeneas.Std.core.result.Result.Err.{0, 0} AspisX1.solana_program_error.ProgramError.InvalidInstructionData))
'AspisCampaign.SourceObservations.instruction_not_admitted' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisCampaign.SourceObservations.instruction_adapter_rejected : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice.{0} AspisX1.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (e : AspisX1.solana_program_error.ProgramError),
  Eq.{1} (AspisX1.pool_route.admitted data) (Aeneas.Std.Result.ok.{0} Bool.true) →
    Eq.{1} (AspisX1.r1_pool_adapter.process program accounts data)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} e)) →
      Eq.{1} (AspisX1.process_r1_cost_probe_instruction program accounts data)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Err.{0, 0} e))
'AspisCampaign.SourceObservations.instruction_adapter_rejected' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisRefine.Stage2.entry_emitted : ∀ (program_id : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice.{0} AspisX1.r1_pool_adapter.owned.OwnedAccount)
  (data : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (slot : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.U64 AspisX1.solana_program_error.ProgramError),
  Eq.{1}
    (AspisRefine.Stage2.entry (AspisRefine.Stage2.finish AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32) program_id
      accounts data slot)
    (AspisX1.r1_pool_adapter.owned.stage2_owned program_id accounts data slot)
'AspisRefine.Stage2.entry_emitted' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.str.Str.as_bytes,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisRefine.Stage2.observed_runtime_iff : ∀ (c : AspisRefine.Stage2.EntryContext)
  (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
  AspisContracts.RuntimeSha256Value.digest H →
    ((∃ o,
        Eq.{1} (AspisRefine.Stage2.observed (AspisRefine.dig H) c)
          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} o))) ↔
      ∃ out,
        Eq.{1} (AspisX1.r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot)
          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} out)))
'AspisRefine.Stage2.observed_runtime_iff' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.str.Str.as_bytes,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisRefine.Stage2.rust_failure_bound_oca_lib : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor),
  AspisContracts.CoreArraySliceOps.sliceArrayNe →
    AspisContracts.CoreArraySliceOps.arrayMap →
      AspisContracts.CoreIteratorAny.chunksExactU8 →
        AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
          AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
            AspisContracts.TrustedStd.rangeClone →
              ∀ (P : AspisR1.OraclePortStoredExperimentC4.Prover) (Q : ℕ),
                (∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    LE.le.{0} (List.length.{0} (AspisV8R19.MemoizedProgramLaw.eval H P).1) Q) →
                  ∀ (c : AspisRefine.Stage2.EntryContext)
                    (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
                    LE.le.{0}
                      (HAdd.hAdd.{0, 0, 0}
                        (AspisV8R19.OracleResampling.mean.{0} fun H =>
                          AspisRefine.Transport.rustFailureMass AspisRefine.Stage2.RustAccepts c D P
                            (AspisRefine.Extension.extendWith
                              (AspisRefine.LengthDomain.domain (AspisRefine.LengthDomain.lengthLimit P)) H g))
                        (AspisR1.QueryScanModelFailure.failureProbability (HPow.hPow.{0, 0, 0} 2 18)))
                      (HAdd.hAdd.{0, 0, 0}
                        (HAdd.hAdd.{0, 0, 0}
                          (HAdd.hAdd.{0, 0, 0} (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q 1111))
                            (HAdd.hAdd.{0, 0, 0} (HMul.hMul.{0, 0, 0} (↑Q) AspisPerStep.RowStarts.capMax)
                              AspisRowStarts40.verifierCharge40))
                          (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                        (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454)))
'AspisRefine.Stage2.rust_failure_bound_oca_lib' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_pubkey.Pubkey,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.str.Str.as_bytes,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisRefine.Adapter.stage2_owned_success : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice.{0} AspisX1.r1_pool_adapter.owned.OwnedAccount)
  (data : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (slot : Aeneas.Std.core.result.Result.{0, 0} Aeneas.Std.U64 AspisX1.solana_program_error.ProgramError)
  (bytes : Aeneas.Std.Array.{0} Aeneas.Std.U8 792#usize),
  Eq.{1} (AspisX1.r1_pool_adapter.owned.stage2_owned program accounts data slot)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) →
    ∃ validated pub proofData proofSlice,
      Eq.{1} (AspisX1.r1_pool_adapter.owned.validate_asq8 program accounts data slot)
          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} validated)) ∧
        Eq.{1} validated.statement.semantic_public (Aeneas.Std.Result.ok.{0} pub) ∧
          Eq.{1}
              (Aeneas.Std.core.slice.index.Slice.index.{0, 0, 0}
                (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.{0} Aeneas.Std.U8) proofData
                (Aeneas.Std.core.ops.range.Range.mk.{0} 688#usize 56503#usize))
              (Aeneas.Std.Result.ok.{0} proofSlice) ∧
            Eq.{1}
                (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
                  AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice ())
                (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
              Eq.{1} (AspisX1.r1_pool_adapter.emit_result validated.statement)
                (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes))
'AspisRefine.Adapter.stage2_owned_success' depends on axioms: [propext,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.str.Str.as_bytes,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
AspisRefine.Adapter.returned_statement_result : ∀ (program : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice.{0} AspisX1.solana_account_info.AccountInfo) (data : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
  (bytes : Aeneas.Std.Array.{0} Aeneas.Std.U8 792#usize),
  Eq.{1} (AspisX1.r1_pool_adapter.process program accounts data)
      (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} (Option.some.{0} bytes))) →
    Eq.{1} (AspisX1.process_r1_cost_probe_instruction program accounts data)
        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) →
      ∃ owned slot request validated pub proofData proofSlice,
        Eq.{1} (AspisX1.r1_pool_adapter.owned.stage2_owned program owned data slot)
            (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
          Eq.{1}
              (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 data)
              (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} request)) ∧
            Eq.{1} (AspisX1.r1_pool_adapter.owned.validate_asq8 program owned data slot)
                (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} validated)) ∧
              Eq.{1} validated.statement.semantic_public (Aeneas.Std.Result.ok.{0} pub) ∧
                Eq.{1} (AspisRefine.Adapter.semanticPayout pub) (AspisRefine.Adapter.requestStatement request) ∧
                  Eq.{1}
                      (Aeneas.Std.core.slice.index.Slice.index.{0, 0, 0}
                        (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.{0} Aeneas.Std.U8) proofData
                        (Aeneas.Std.core.ops.range.Range.mk.{0} 688#usize 56503#usize))
                      (Aeneas.Std.Result.ok.{0} proofSlice) ∧
                    Eq.{1}
                        (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
                          AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice ())
                        (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} ())) ∧
                      Eq.{1}
                          (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1
                            (AspisRefine.Adapter.statementResult validated.statement))
                          (Aeneas.Std.Result.ok.{0} (Aeneas.Std.core.result.Result.Ok.{0, 0} bytes)) ∧
                        Eq.{1} (AspisX1.set_return_data_v1 (Aeneas.Std.Array.to_slice.{0} bytes))
                            (Aeneas.Std.Result.ok.{0} ()) ∧
                          Eq.{1} (List.length.{0} ↑bytes) 792
'AspisRefine.Adapter.returned_statement_result' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice.{u},
 Quot.sound.{u},
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc.{u_1},
 AspisX1.core.cell.Ref.{u_1},
 AspisX1.core.cell.RefCell.{u_1},
 AspisX1.core.hint.black_box.{u_1},
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from.{u_1},
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq.{u_1, u_2},
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne.{u_1, u_2},
 AspisX1.alloc.vec.Vec.into_boxed_slice.{u_1, u_2},
 AspisX1.alloc.vec.Vec.try_reserve_exact.{u_1, u_2},
 AspisX1.core.array.Array.map.{u_1, u_2, u_3},
 AspisX1.core.option.OptionShared0T.copied.{u_1},
 AspisX1.core.result.Result.unwrap_or_else.{u_1, u_2, u_3},
 AspisX1.core.slice.Slice.first.{u_1},
 AspisX1.core.slice.Slice.starts_with.{u_1},
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref.{u_1},
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq.{u_1},
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone.{u_1, u_2},
 AspisX1.core.iter.traits.iterator.Iterator.any.default.{u_1, u_2, u_3},
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone.{u_1}]
@AspisCampaign.Observed.submitObserved : {O : Type} →
  AspisR1.OraclePortStoredExperimentC4.Input →
    (AspisCampaign.Observed.VerifierRun → O) → (O → AspisCampaign.Observed.Strategy) → AspisCampaign.Observed.Strategy
AspisCampaign.SourceObservations.VerifierResultFactorisation : AspisR1.LiteralByteProtocol.Decoder → Prop
def AspisCampaign.SourceObservations.VerifierResultFactorisation : AspisR1.LiteralByteProtocol.Decoder → Prop :=
fun D =>
  ∀ (pub : AspisRefine.Join.Public) (proof : Aeneas.Std.Slice.{0} Aeneas.Std.U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input),
    AspisRefine.Stage2.InputImage pub proof input →
      ∃ observe,
        ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
          Eq.{1}
            (AspisX1.aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (AspisRefine.dig H) pub proof ())
            (observe (AspisCampaign.SourceObservations.modelRun D input H))
AspisCampaign.SourceObservations.EntryResultFactorisation : AspisR1.LiteralByteProtocol.Decoder →
  AspisRefine.Stage2.EntryContext → AspisR1.OraclePortStoredExperimentC4.Input → Prop
def AspisCampaign.SourceObservations.EntryResultFactorisation : AspisR1.LiteralByteProtocol.Decoder →
  AspisRefine.Stage2.EntryContext → AspisR1.OraclePortStoredExperimentC4.Input → Prop :=
fun D c input =>
  ∃ observe,
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      Eq.{1}
        (AspisRefine.Stage2.entry (AspisRefine.Stage2.finish (AspisRefine.dig H)) c.program_id c.accounts c.data
          c.current_slot)
        (observe (AspisCampaign.SourceObservations.modelRun D input H))
AspisCampaign.Observed.campaign : ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (s : AspisCampaign.Observed.Strategy)
  (Q_tot k : ℕ),
  AspisCampaign.Observed.Budget D s Q_tot k →
    LE.le.{0} (AspisCampaign.Observed.failureProbability D s k)
        (Min.min.{0} 1
          (HAdd.hAdd.{0, 0, 0}
            (HAdd.hAdd.{0, 0, 0}
              (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q_tot (HMul.hMul.{0, 0, 0} 1111 k)))
              (HMul.hMul.{0, 0, 0} (↑Q_tot) AspisPerStep.RowStarts.capMax))
            (HMul.hMul.{0, 0, 0} (↑k)
              (HAdd.hAdd.{0, 0, 0}
                (HAdd.hAdd.{0, 0, 0}
                  (HAdd.hAdd.{0, 0, 0} AspisRowStarts40.verifierCharge40
                    (HMul.hMul.{0, 0, 0} 975 (HMul.hMul.{0, 0, 0} 21 AspisCampaign.Terminal.circleCeiling)))
                  (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454)))))) ∧
      LE.le.{0}
          (Min.min.{0} 1
            (HAdd.hAdd.{0, 0, 0}
              (HAdd.hAdd.{0, 0, 0}
                (AspisR1.BinCombinedMerkleCollision.kappa (HAdd.hAdd.{0, 0, 0} Q_tot (HMul.hMul.{0, 0, 0} 1111 k)))
                (HMul.hMul.{0, 0, 0} (↑Q_tot) AspisPerStep.RowStarts.capMax))
              (HMul.hMul.{0, 0, 0} (↑k)
                (HAdd.hAdd.{0, 0, 0}
                  (HAdd.hAdd.{0, 0, 0}
                    (HAdd.hAdd.{0, 0, 0} AspisRowStarts40.verifierCharge40
                      (HMul.hMul.{0, 0, 0} 975 (HMul.hMul.{0, 0, 0} 21 AspisCampaign.Terminal.circleCeiling)))
                    (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 126)))
                  (HDiv.hDiv.{0, 0, 0} 1 (HPow.hPow.{0, 0, 0} 2 454))))))
          (HDiv.hDiv.{0, 0, 0} (HAdd.hAdd.{0, 0, 0} ↑Q_tot ↑k) (HPow.hPow.{0, 0, 0} 2 100)) ∧
        LE.le.{0} (AspisCampaign.Observed.failureProbability D s k) 1
'AspisCampaign.Observed.campaign' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```
