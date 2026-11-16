# Round 6 complete elaborated theorem statements

Only successful, final-hash compiles are included. Source definitions remain explicit in the linked files.

## AspisRRProgrammedReadback

[Source](../lean/refine/AspisRRProgrammedReadback.lean), SHA-256 `f5e49d3e41039eeaa42b6ce652864de2b4f84a5b4cbc5a89557aab287d17a928`.

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRProgrammedReadback.lean:76:17: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRProgrammedReadback.lean:83:10: warning: This simp argument is unused:
  uninstalled

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
leaf_readback_or_collision : ∀ (log : Log) (tag : BinMerkle32Path.Byte) (width : ℕ)
  (packed salt : List BinMerkle32Path.Byte) (label : BinMerkle32Path.Digest),
  packed.length = width →
    salt.length = 32 →
      (leafInput tag packed salt, label) ∈ log →
        lookupLeaf (leaves tag width log) label = some (packed, salt) ∨ LabelCollision log
'AspisRR.ProgrammedReadback.leaf_readback_or_collision' depends on axioms: [propext, Quot.sound]
S2_combined_readback : ∀ (S : Simulator) (spec : Public → History → Law (List (Bytes × State))),
  S2 S spec →
    ∀ (x : Public) (h : History),
      ∀ ow ∈ S x h,
        0 < ow.2 →
          ∀ (tag : BinMerkle32Path.Byte) (width : ℕ) (packed salt : Bytes) (label : State),
            List.length packed = width →
              List.length salt = 32 →
                (leafInput tag packed salt, label) ∈ ow.1.programmed →
                  ∀ (suffix : Log),
                    lookupLeaf (leaves tag width (h.log ++ ow.1.log ++ suffix)) label = some (packed, salt) ∨
                      LabelCollision (h.log ++ ow.1.log ++ suffix)
'AspisRR.ProgrammedReadback.S2_combined_readback' depends on axioms: [propext, Classical.choice, Quot.sound]
S2_does_not_install : ∀ (a : Bytes) (label : State),
  S2 (uninstalled a label) (uninstalledSpec a label) ∧
    ∀ (x : Public),
      ∃ ow ∈ uninstalled a label x { table := fun x => none, log := [], replies := [] },
        0 < ow.2 ∧ (a, label) ∈ ow.1.programmed ∧ ow.1.conflict = false ∧ ow.1.table a = none
'AspisRR.ProgrammedReadback.S2_does_not_install' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## AspisRRReadbackCharge

[Source](../lean/refine/AspisRRReadbackCharge.lean), SHA-256 `6c2bfe5586a6b04c58c1e2ff5c50c0c5892a87b6020dd10e96d1115dd6fc408b`.

```text
late_leaf_missing_at_cut : ∀ (frame : Bytes) (answer label : State) (tag : BinMerkle32Path.Byte) (width : ℕ)
  (packed salt : Bytes),
  (leafInput tag packed salt, label) ∈ [(frame, answer), (leafInput tag packed salt, label)] ∧
    lookupLeaf
        (leaves tag width (BinRawByteCutRecovery.cut [(frame, answer), (leafInput tag packed salt, label)] frame))
        label =
      none
'AspisRR.ProgrammedReadback.late_leaf_missing_at_cut' depends on axioms: [propext, Quot.sound]
@eval_consistent : ∀ {O : Type} (H : Bytes → State) (P : Program Bytes State O), ∀ av ∈ (eval H P).1, av.2 = H av.1
'AspisRR.ProgrammedReadback.eval_consistent' depends on axioms: [propext, Quot.sound]
@ordinary_readback_and_charge : ∀ {O : Type} (iv : State) (Q : ℕ) (P : Program Bytes State O),
  (∀ (H : Bytes → State), firstReads emptyTable (eval H P).1 ≤ Q) →
    (∀ (H : Bytes → State),
        ¬BinCombinedMerkleCollision.Coll iv Q (eval H P) →
          ∀ (tag : BinMerkle32Path.Byte) (width : ℕ) (packed salt : Bytes) (label : State),
            List.length packed = width →
              List.length salt = 32 →
                (leafInput tag packed salt, label) ∈ (eval H P).1 →
                  lookupLeaf (leaves tag width (eval H P).1) label = some (packed, salt)) ∧
      (lazyMean P emptyTable fun v => indicator (BinCombinedMerkleCollision.Coll iv Q v)) ≤ 6 * ↑Q ^ 2 / 256 ^ 32
'AspisRR.ProgrammedReadback.ordinary_readback_and_charge' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## AspisRRPublicErasureCut

[Source](../lean/refine/AspisRRPublicErasureCut.lean), SHA-256 `50836562058b576b7a9ad6f6ca7e0b53bee548d892c2cee3215cf97ba8147ecc`.

```text
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRPublicErasureCut.lean:66:15: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
/home/dombarker/project-offloads/future-version-20261111/p0/rr/src/AspisRRPublicErasureCut.lean:68:15: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
@adaptive_erasure : ∀ {I A O : Type} [inst : DecidableEq I] (hidden : List I) (H replacement : I → A)
  (P : Program I A O), ¬Hit hidden H P → eval (erase hidden H replacement) P = eval H P
'AspisRR.PublicErasureCut.adaptive_erasure' depends on axioms: [propext]
@public_erasure : ∀ {I A O : Type} [inst : DecidableEq I] (hidden : List I) (H replacement : I → A) (P : Program I A O),
  ¬Hit hidden H P → (eval (erase hidden H replacement) P).2 = (eval H P).2
'AspisRR.PublicErasureCut.public_erasure' depends on axioms: [propext]
@cut_submeasure : ∀ {A : Type} [inst : Fintype A] (μ f : A → ℚ) (pole : A → Prop),
  ∀ δ < 1, (∀ (a : A), 0 ≤ μ a) → (∀ (a : A), 0 ≤ f a) → survivor μ pole f ≤ poleFactor δ * coinSurvivor μ f δ
'AspisRR.PublicErasureCut.cut_submeasure' depends on axioms: [propext, Classical.choice, Quot.sound]
@fresh_chi_pole_mass : ∀ {A : Type} [Fintype A] (μ : A → ℚ) (poles : Finset A) (atom : ℚ),
  0 ≤ atom → (∀ (a : A), μ a ≤ atom) → poles.card ≤ 856 → ∑ a ∈ poles, μ a ≤ 856 * atom
'AspisRR.PublicErasureCut.fresh_chi_pole_mass' depends on axioms: [propext, Classical.choice, Quot.sound]

```

## AspisRRCostedKS

[Source](../lean/refine/AspisRRCostedKS.lean), SHA-256 `5457469b79676256dc1eb82c77b53d5373b5d04c6a5d1453dafcde863ba1e9c8`.

```text
rust_KS_at_transported_budget : ∀ (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor),
  (∀ (pub : Semantic.EmittedPublic) (proof : Slice U8) (H : Bytes → State) (mpub : Semantic.ModelPublic)
      (parsed : Parsed),
      Semantic.absPublic pub = Result.ok (some mpub) →
        AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
          SemEndpoint pub proof H (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40) parsed) →
    AspisContracts.CoreArraySliceOps.sliceArrayNe →
      AspisContracts.CoreArraySliceOps.arrayMap →
        AspisContracts.CoreIteratorAny.chunksExactU8 →
          AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
            AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
              ∀ (P : Prover) (Q_H Q_P c_P c_S : ℕ),
                (∀ (H : Bytes → State), (eval H P).1.length ≤ transportedBudget Q_H Q_P c_P c_S) →
                  ∀ (c : EntryContext) (g : Bytes → State),
                    (mean fun H =>
                          Transport.rustFailureMass RustAccepts c D P
                            (Extension.extendWith (LengthDomain.domain (LengthDomain.lengthLimit P)) H g)) +
                        QueryScanModelFailure.failureProbability (2 ^ 18) ≤
                      epsilonKS (transportedBudget Q_H Q_P c_P c_S)
'AspisRefine.Stage2.RRKS.rust_KS_at_transported_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_msg.sol_log,
 solana_pubkey.Pubkey,
 alloc.collections.TryReserveError,
 core.hint.black_box,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 alloc.vec.Vec.try_reserve_exact,
 core.array.Array.map,
 core.result.Result.unwrap_or_else,
 core.slice.Slice.first,
 core.str.Str.as_bytes,
 solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.result.Result.Insts.CoreCloneClone.clone,
 core.iter.traits.iterator.Iterator.any.default,
 core.ops.range.Range.Insts.CoreCloneClone.clone]

```

## AspisRRCostedPreimage

[Source](../lean/refine/AspisRRCostedPreimage.lean), SHA-256 `93adab64efaf7a465b89d752df65bc55e69acf5e6f384d8b7b7b4a9f0a645e53`.

```text
extracted_preimage : ∀ (x : Public) (w : Witness) (n : Key),
  NullifierKey x w →
    (∀ (p : R0P.Public SemanticPublicWire.M31), SemanticPublicWire.parsePublic x.pubBytes = some p → p.nullifier = n) →
      ∀ (work budget : ℕ), work ≤ budget → success n budget { preimage := some (w.sk, w.salt), work := work }
'AspisRR.CostedPreimage.extracted_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]

```
