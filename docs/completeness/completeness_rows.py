#!/usr/bin/env python3
"""Generates and quote-checks docs/completeness/COMPLETENESS-ROWS.md.

  completeness_rows.py write   -> rewrites COMPLETENESS-ROWS.body.md next to this script
  completeness_rows.py check   -> re-extracts every quoted Lean text from its source file in this
                                  tree and (for prover rows on the owner approval list) from
                                  docs/privacy/real-prover/OWNER-APPROVAL-LIST.md, and compares
                                  after whitespace normalisation; exit 1 on any mismatch.
Run from anywhere inside the worktree.
"""
import re, subprocess, sys, pathlib

HERE = pathlib.Path(__file__).resolve().parent
ROOT = pathlib.Path(subprocess.check_output(['git', '-C', str(HERE), 'rev-parse', '--show-toplevel']).decode().strip())
OAL_PATH = 'docs/privacy/real-prover/OWNER-APPROVAL-LIST.md'
LC = 'proofs/completeness/real-prover-link/'
CT = 'proofs/soundness/verifier-and-pool/refine/contracts/'
RF = 'proofs/soundness/verifier-and-pool/refine/'
RV = 'proofs/soundness/rust-verifier/src/'

def read_src(path):
    return (ROOT / path).read_text(encoding='utf-8').splitlines()

def extract(path, name):
    """Return (first_line_number, text) of the declaration `def ...name` (docstrings excluded)."""
    lines = read_src(path)
    pat = re.compile(r'^(?:private\s+)?(?:def|structure|abbrev|class)\s+(?:_root_\.)?(?:[\w.]*\.)?' + re.escape(name) + r'\b')
    for i, l in enumerate(lines):
        if pat.match(l):
            j = i + 1
            while j < len(lines) and lines[j].strip() != '' and (lines[j][0] in ' \t'):
                j += 1
            return i + 1, '\n'.join(lines[i:j])
    raise SystemExit(f'not found: {name} in {path}')

def norm(s):
    return re.sub(r'\s+', ' ', s).strip()

def oal_block(key):
    lines = (ROOT / OAL_PATH).read_text(encoding='utf-8').splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith('### ' + key + '.'))
    i = start + 1
    while not lines[i].startswith('```lean'):
        i += 1
    j = i + 1
    while not lines[j].startswith('```'):
        j += 1
    return '\n'.join(lines[i + 1:j])

ROWS = []
def row(**k): ROWS.append(k)

# ---------------------------------------------------------------- ADOPTED, prover package
row(key='hco', hyp='hco', src=('proofs/prover-rust/trace-and-checks/lean/CompilerRowInactive26a.lean', 'StdU16CountOnesAdopted16Nov'),
    cls='ADOPTED', oal='A-3',
    reading='`u16::count_ones` always succeeds and returns the popcount as a u32.',
    doc='core/src/num/uint_macros.rs:84 (OWNER-APPROVAL-LIST A-3).',
    sites='crates/aspis-core/src/sumcheck.rs:142 and :204 (`mask.count_ones() > 8`).', rewrite='n/a (adopted).')
row(key='htz', hyp='htz', src=('proofs/prover-rust/trace-and-checks/lean/CompilerRowInactive26a.lean', 'StdU16TrailingZerosAdopted16Nov'),
    cls='ADOPTED', oal='A-4',
    reading='`u16::trailing_zeros` always succeeds and returns the number of trailing zero bits (16 iff the input is 0).',
    doc='core/src/num/uint_macros.rs:177 (A-4).',
    sites='crates/aspis-core/src/sumcheck.rs:510, :1005; v6_onefold.rs:759; state_only_masked_switch.rs:299.', rewrite='n/a (adopted).')
row(key='hResPA', hyp='hResPA (was `hResPA : PATryReserveExactContents`)', src=('proofs/prover-rust/attempt-core/R2LGuardsRows.lean', 'StdVecTryReserveExactContents'),
    cls='ADOPTED', oal='A7-2',
    reading='Whenever `Vec::try_reserve_exact` returns (Ok or Err), the vector contents are unchanged; success is not claimed.',
    doc='alloc/src/vec/mod.rs:1578 (A7-2).',
    sites='crates/aspis-core/src/r0/heap.rs:7 (`filled`) and :15 (`uninit`), called from one_tx.rs, candidate.rs, weights.rs, verifier.rs, r1_semantic.rs and others.',
    rewrite='n/a (adopted). The old `PATryReserveExactContents` is DERIVED from this row: `CpRows.paTryReserveExactContents_of_adopted`.')
row(key='hUnwrapPA', hyp='hUnwrapPA (was `PAUnwrapOrElse`)', src=('proofs/prover-rust/stage-5-7/R2LS57Sampler.lean', 'StdResultUnwrapOrElseCircle'),
    cls='ADOPTED', oal='A7-4',
    reading='For the one type and closure of `sampler::circle_sample`, `Result::unwrap_or_else` returns the Ok value, or calls the fallback closure on the error.',
    doc='core/src/result.rs:1613 (A7-4).',
    sites='crates/aspis-r1-cost-probe/src/sampler.rs:145 (`circle_sample`).',
    rewrite='n/a (adopted). The old general `PAUnwrapOrElse` is replaced by this narrower row; the circle lemmas were re-proved from it (`CpRowsCircle`).')
row(key='hMapPA', hyp='hMapPA (was `PAArrayMap`)', src=('proofs/privacy/one-payment-relayer/lean/I3ArrayMapLawS7.lean', 'arrayMapProver'),
    cls='ADOPTED', oal='A-1',
    reading='`[T; N]::map` equals the left-to-right monadic traversal of the array by the closure.',
    doc='core/src/array/mod.rs:609 (A-1).',
    sites='crates/aspis-core/src/r0_transcript.rs:187; crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:489, :1810; pair_forest_copy_terminal.rs:313.',
    rewrite='n/a (adopted). `PAArrayMap` is DERIVED: `CpRows.paArrayMap_of_adopted`.')
row(key='hClonePA', hyp='hClonePA (was `PARangeClone`)', src=('proofs/prover-rust/folded-sumcheck/surrounding-contracts/Pin3ConFieldTotal.lean', 'StdRangeCloneUsizeTotal'),
    cls='ADOPTED', oal='A7-3',
    reading='Cloning a `Range<usize>` always succeeds and returns the same range.',
    doc='core/src/ops/range.rs:84 (A7-3).',
    sites='crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:177 (`sum_high`: `range.clone()`).',
    rewrite='n/a (adopted). `PARangeClone` is DERIVED (identical statement): `CpRows.paRangeClone_of_adopted`.')
row(key='hOptEqPA', hyp='hOptEqPA (was `PAOptionEqU64`)', src=('proofs/prover-rust/stage-8-prelude/R2LX8ValidPublic.lean', 'StdOptionEqU64'),
    cls='ADOPTED', oal='A-19',
    reading='`==` on two `Option<u64>` always succeeds and decides equality.',
    doc='core/src/option.rs:2441 (A-19).',
    sites='crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:206 (`checked_add(1) != Some(..)` in `validate_transition`).',
    rewrite='n/a (adopted). `PAOptionEqU64` is DERIVED (identical statement): `CpRows.paOptionEqU64_of_adopted`.')

# ---------------------------------------------------------------- ADOPTED, verifier package (trust map rows)
def vrow(key, hyp, fname, defname, trust, reading, doc, sites):
    row(key=key, hyp=hyp, src=(CT + fname, defname), cls='ADOPTED (verifier trust map)', oal=None,
        reading=reading, doc=doc, sites=sites, rewrite='n/a (adopted by trust-map row ' + trust + ').')
vrow('hNeX1', 'hNeX1 / ContractNe', 'CoreArraySliceOps_sliceArrayNe.lean', 'sliceArrayNe', 'CoreArraySliceOps (HM-D)',
     'Comparing a byte slice with a byte array by `!=` always succeeds and says whether their contents differ.',
     'core::array::equality, `impl PartialEq<[U; N]> for [T]`, method `ne`.',
     'crates/aspis-r1-cost-probe/src/one_tx.rs:863 (`&proof[..8] != format::MAGIC`) and :865 (`proof[9..16] != [0u8; 7]`) in `parse_packed_shape`.')
vrow('hAnyX1', 'hAnyX1 / ContractAny', 'CoreIteratorAny_chunksExactU8.lean', 'chunksExactU8', 'CoreIteratorAny',
     'For the library `ChunksExact` iterator over 8-byte chunks, `Iterator::any` with a closure that is total on every chunk returns whether some chunk satisfies the predicate (the returned iterator state is left existential).',
     'core/src/iter/traits/iterator.rs:2897-2910 at rustc 923c95cdf (cited in the contract file).',
     'crates/aspis-r1-cost-probe/src/candidate.rs:355 (`merkle_verdict`).')
vrow('hResX1', 'hResX1 / ContractReserve', 'AllocatorABICompilerSourceToELF_tryReserveExact.lean', 'tryReserveExact', 'AllocatorABICompilerSourceToELF + TrustedStd',
     'A returned `try_reserve_exact` (Ok or Err) leaves the vector contents unchanged; success is not claimed.',
     'alloc/src/vec/mod.rs `Vec::try_reserve_exact`.',
     'crates/aspis-core/src/r0/heap.rs:7 and :15.')
vrow('hUnwrapX1', 'hUnwrapX1 / ContractUnwrap', 'CoreOptionResultCombinators_unwrapOrElse.lean', 'unwrapOrElse', 'CoreOptionResultCombinators (HM-C)',
     '`Result::unwrap_or_else` returns the Ok value or calls the closure on the error.',
     'core/src/result.rs `Result::unwrap_or_else`.',
     'crates/aspis-r1-cost-probe/src/sampler.rs:145.')
vrow('hMapX1', 'hMapX1 / ContractMap', 'CoreArraySliceOps_arrayMap.lean', 'arrayMap', 'CoreArraySliceOps (HM-D)',
     '`[T; N]::map` equals the left-to-right monadic traversal of the array by the closure.',
     'core/src/array/mod.rs `<[T; N]>::map`.',
     'sites as for hMapPA.')
vrow('hCloneX1', 'hCloneX1 / ContractClone', 'TrustedStd_rangeClone.lean', 'rangeClone', 'TrustedStd',
     'Cloning a `Range<usize>` always succeeds and returns the same range.',
     'core/src/ops/range.rs (derived Clone).',
     'pair_forest_semantic_terminal.rs:177.')

# ---------------------------------------------------------------- ADOPTED BY OWNER ON 7 DECEMBER 2026
row(key='hNePA', hyp='hNePA', src=(LC + 'CpVerifMain.lean', 'PASliceArrayNe'),
    cls='ADOPTED (owner adopted as written on 7 December 2026)', oal=None,
    reading='In the prover package, comparing a byte slice with a byte array by `!=` always succeeds and says whether their contents differ. It is the text of adopted `sliceArrayNe` with the prover package\'s constant `Slice.Insts.CoreCmpPartialEqArray.ne` (an opaque external; no body to prove from). Adopted by the owner as written on 7 December 2026.',
    doc='core::array::equality, `impl PartialEq<[U; N]> for [T]`, method `ne` (the adopted verifier row cites the same function).',
    sites='Same Rust source lines as hNeX1: crates/aspis-r1-cost-probe/src/one_tx.rs:863 and :865, `parse_packed_shape`. The file is the verifier crate itself; the prover package translates it again.',
    rewrite='A behaviour-identical rewrite exists (compare `proof[..8]` with `MAGIC` as two slices, or byte by byte, so that no slice-versus-array `!=` remains). It edits one_tx.rs, which is compiled into the on-chain program: it changes program bytes and is NOT available now.')
row(key='hAnyPA', hyp='hAnyPA (replaces `hAny`)', src=(LC + 'CpRowsDerivations.lean', 'PAIteratorAnyChunksExactU8'),
    cls='ADOPTED (owner adopted as written on 7 December 2026)', oal=None,
    reading='Character-identical text of adopted `chunksExactU8` for the prover package\'s constant `core.iter.traits.iterator.Iterator.any.default`. It replaces `hAny` (a cross-emission equation), which could not be proved: the two closure instances ARE equal by `rfl` (`CpRows.merkle_verdict_closure_eq`), but `Iterator.any.default` is two different opaque axioms (one in ProverAspis, one in AspisX1), so the equation between them has nothing to unfold. The new text mentions no Aspis closure and no verifier behaviour. Adopted by the owner as written on 7 December 2026.',
    doc='core/src/iter/traits/iterator.rs:2897-2910 at rustc 923c95cdf (as cited in the adopted verifier contract).',
    sites='crates/aspis-r1-cost-probe/src/candidate.rs:355 (`merkle_verdict`), the same line as hAnyX1.',
    rewrite='A rewrite exists (a `for chunk in nodes[used..].chunks_exact(8) { if .. { return Err(..) } }` loop). It edits candidate.rs, compiled into the on-chain program: changes program bytes, NOT available now.')
row(key='hOptEqX1', hyp='hOptEqX1', src=(LC + 'CpVerifTerminal.lean', 'X1OptionEqU64'),
    cls='ADOPTED (owner adopted as written on 7 December 2026)', oal=None,
    reading='`==` on two `Option<u64>` always succeeds and decides equality, for the verifier package\'s constant `AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq`. The trust-map family (HM-C) lists `Option::eq`, and the owner adopted this exact text for the `AspisX1` constant on 7 December 2026. It cannot be proved: the constant is an opaque axiom.',
    doc='core/src/option.rs `impl PartialEq for Option<T>` (A-19 cites :2441).',
    sites='crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:206 (`validate_transition`).',
    rewrite='A rewrite exists (`match source.next_pair_index.checked_add(1) { Some(x) if x == after.next_pair_index => .., _ => return Err(..) }` with `u64 ==`). It edits aspis-statement, compiled into the on-chain program: changes program bytes, NOT available now.')

# ---------------------------------------------------------------- ALLOCATION
row(key='hSmallX1', hyp='hSmallX1 / hSmallPA', src=(LC + 'CpLinkVerifyCoeffs.lean', 'SmallTryReserveOkX1'),
    cls='ALLOCATION (hypothesis about the environment)', oal=None,
    reading='A `try_reserve_exact` of at most 416 elements succeeds. (`SmallTryReserveOkPA`, same text for the prover package\'s constant, is in `proofs/completeness/real-prover-link/CpVerifReverseFold.lean:43`.)',
    doc='alloc/src/vec/mod.rs `Vec::try_reserve_exact`: returns Err on capacity overflow or allocator failure; success is a fact about the heap, not about the library.',
    sites='aspis_core::r0::heap::filled with n = 22 (coefficients) and 26 and 416 (base_lanes_tight): crates/aspis-r1-cost-probe/src/one_tx.rs:484, :492 and others.',
    rewrite='Not a row; cannot be removed by a rewrite. On chain the heap is 256 KiB (programs/r1-cost-probe/src/lib.rs, `BumpAllocator`); a named heap-budget argument is the only discharge.')
row(key='hBufX1', hyp='hBufX1 / hBufPA', src=(LC + 'CpLinkVerifyPrepare.lean', 'BufTryReserveOkX1'),
    cls='ALLOCATION (hypothesis about the environment)', oal=None,
    reading='A `try_reserve_exact` of at most 14759 bytes succeeds (13831 + 928). (`BufTryReserveOkPA`: `proofs/completeness/real-prover-link/CpVerifReversePrepare.lean:36`.)',
    doc='as hSmallX1.',
    sites='crates/aspis-r1-cost-probe/src/one_tx.rs:977 and candidate.rs:414 (`filled(LOGICAL_SEMANTIC + LOGICAL_Y1, 0u8)`).',
    rewrite='Not a row; see hSmallX1.')
row(key='hBoxX1', hyp='hBoxX1 / hBoxPA', src=(LC + 'CpLinkVerifySemantic.lean', 'X1BoxClaims3Ok'),
    cls='ALLOCATION (hypothesis about the environment); second conjunct contains a library fact, see note', oal=None,
    reading='For any 3-element vector of claim arrays, `into_boxed_slice` succeeds and then `Box<[T]>` to `Box<[T; 3]>` conversion returns Ok. (`PABoxClaims3Ok`: `proofs/completeness/real-prover-link/CpVerifReverseWire.lean:30`.) NOTE FOR THE OWNER: `into_boxed_slice` after `try_reserve_exact(3)` allocates nothing (length equals capacity), and the `try_from` conjunct is a std fact (Ok iff the length is 3) with no allocation; only the first conjunct depends on the environment. Splitting it into a NEW library row for `TryFrom<Box<[T]>> for Box<[T; N]>` plus an allocation hypothesis is possible; it is not done here.',
    doc='alloc/src/boxed/convert.rs `impl TryFrom<Box<[T]>> for Box<[T; N]>`; alloc/src/vec/mod.rs `into_boxed_slice`.',
    sites='crates/aspis-r1-cost-probe/src/r1_semantic.rs:44-50 (`claims`).',
    rewrite='A rewrite exists (build `[[QM31; 29]; 3]` into a `Box` via `heap::uninit`, already used at r1_semantic.rs:63). It edits r1_semantic.rs, compiled into the on-chain program: NOT available now.')
row(key='hAlloc', hyp='hAlloc', src=(RV + 'AspisBlitzRustAllocFilter.lean', 'VerifierSevenAllocsOK'),
    cls='ALLOCATION (hypothesis about the environment)', oal=None,
    reading='The seven static `try_reserve_exact` calls of the on-chain verifier (14759 bytes; 3, 22, 22, 22 and 26 vectors of field elements; 416 u64s) each succeed on a fresh empty vector. The module `AspisBlitzRustAlloc` proves that an accepting run implies it.',
    doc='see hSmallX1.', sites='the seven `heap::filled` calls of the AspisX1 verifier.', rewrite='Not a row.')
row(key='hBox', hyp='hBox', src=(RV + 'AspisBlitzRustCleanFilter.lean', 'ClaimsBoxOK'),
    cls='ALLOCATION (hypothesis about the environment); same note as hBoxX1', oal=None,
    reading='The zero-filled 3-vector of `r1_semantic.claims` goes through `filled`, `into_boxed_slice` and `try_from` successfully. `claims_box_of_ok` shows a successful `claims` implies it.',
    doc='see hBoxX1.', sites='crates/aspis-r1-cost-probe/src/r1_semantic.rs:44-50.', rewrite='see hBoxX1.')

# ---------------------------------------------------------------- MODEL PREMISES
def mrow(key, hyp, path, defname, reading):
    row(key=key, hyp=hyp, src=(path, defname), cls='MODEL PREMISE', oal=None, reading=reading, doc='-', sites='not Rust: statement about the model experiment', rewrite='n/a')
mrow('hpre', 'hpre : PublicPre (trPublic pub)', RF + 'AspisJoinInterface.lean', 'PublicPre',
     'The public statement passes the verifier\'s public precheck (a premise of the converse theorem; for a payment built by the wallet it is the output of `validate_transition`-level checks).')
mrow('himg', 'himg : InputImage (trPublic pub) proof input', RF + 'AspisStage2Observed.lean', 'InputImage',
     'The abstract model input is the image of the concrete public statement and proof bytes.')
mrow('hnbad', 'hnbad : not Bad D X c H input', RF + 'AspisJoinCollisionImage.lean', 'Bad',
     'The oracle H and input avoid the model\'s bad event (oracle collisions and decoder/extractor failure); it is a probability event of the model experiment, not an assumption about Rust.')
mrow('hmodel', 'hmodel : ModelAccepts D H input', RF + 'AspisDigTransport.lean', 'ModelAccepts',
     'The model verifier accepts the input under oracle H: the hypothesis of the liveness (completeness) direction.')
mrow('hcons', 'hcons : forall sp, semantic (trPublic pub) = ok sp -> TransitionConsistent sp', RV + 'AspisBlitzRustConvW14Step1.lean', 'TransitionConsistent',
     'Whenever the public statement\'s semantic view exists, its transition has sequence = next_pair_index, next_pair_index < 1048576 and a consistent frontier: the facts `validate_transition` checks. Whether a later theorem (the wallet-honest completeness lane) discharges it for honest wallet inputs was NOT checked here.')
mrow('hncoinc', 'hncoinc : forall source, packedBufferedParsePath proof source -> not CirclePointsCoincideAt H (trPublic pub) source.2', RV + 'AspisBlitzRustConvW15Semantic.lean', 'CirclePointsCoincideAt',
     'The two circle sample points derived from the transcript do not coincide under oracle H (an oracle event of probability about 2^-100-scale; not an assumption about Rust). Whether it is folded into `Bad` by a later theorem was not checked.')

# ================================================================ PART TWO: the composed completeness theorem
P2_FILE = LC + 'CpAlignFinalAdopted.lean'
P2_THM = 'emitted_freshWallet_complete_and_x1_verifies_transfer_adopted'
P2_MARK = '# Part two: The composed completeness theorem'
PR = 'proofs/prover-rust/'
PV = 'proofs/privacy/'
C_I = '(i) LIBRARY ROW, ADOPTED'
C_II = '(ii) ALLOCATION SUCCESS (named hypothesis, not a row)'
C_IV = '(iv) SOURCE FACT OUTSIDE THE TRANSLATION'
C_V = '(v) SCOPE AND EXECUTION PREMISE'
C_NO = 'NOT ON ANY ADOPTED LIST'
P2 = []
def h2(name, cls, where, src=None, oal=None):
    P2.append(dict(name=name, cls=cls, where=where, src=src, oal=oal))
OAL_ = 'docs/privacy/real-prover/OWNER-APPROVAL-LIST.md'
# data binders and execution premises
for n, why in [('D', 'the byte-protocol decoder of the model experiment (an object, not a Prop)'),
               ('X', 'the extractor of the model experiment (an object, not a Prop)'),
               ('c', 'the compiled payment (data)'), ('st', 'the wallet state-only store (data)'),
               ('p', 'the public statement of the payment (data)'), ('w_rust', 'the witness (data)'),
               ('ctx', 'the payment-relation context (data)'), ('s', 'the live snapshot (data)'),
               ('wrap32', 'the `Zeroizing` wrapper function for 32-byte arrays (data)'),
               ('wrap64', 'the `Zeroizing` wrapper function for 64-byte arrays (data)'),
               ('failure', 'the entropy failure pattern (data)'), ('fallback', 'the fallback field pair (data)'),
               ('pc', 'the coin assignment (data)'),
               ('entryCtx', 'the stage-2 entry context (a structure; data of the model, see the definition)')]:
    h2(n, C_V, 'data binder: ' + why)
h2('hpay', C_V, 'the payment is the private transfer `p` (execution premise: which payment is meant)')
h2('hcompile', C_V, 'the compiler returns the compiled payment `c.compiled` (execution premise: the translated compiler `compile_pool_v1_pair_forest_private_transfer_merged_c1_v1` ran and produced it)')
h2('hwallet', C_IV, 'input condition about the wallet constructor (see the paragraph below); not proved in Lean')
h2('hEnv', C_V, 'first call from a fresh wallet: entropy available on all 8 attempts and 16 slots, non-zero coins, 8 distinct nonces', src=(LC + 'CpAlignPrecheck.lean', 'FreshCallEnvOk'))
h2('htg', C_V, 'the payment record\'s `traceGuard` callback is the model\'s `realModelTraceGuard` (a property of the payment object `c`; the privacy page theorem builds it by definition, OWNER-APPROVAL-LIST section 1 item 2; here it is a premise)', src=(PV + 'many-payments-guards/lean/QuickRealSatisfier.lean', 'realModelTraceGuard'))
h2('hres_agree', C_V, 'agreement between the wallet store\'s `reserve` and the model\'s `reserve` (a callback premise of the execution, stated in the binder)')
# adopted: prover package (privacy list)
def pr(n, path, d, key): h2(n, C_I, 'privacy list ' + key + ' (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), adopted before 7 December 2026' if key.startswith('A-') else 'privacy list ' + key + ' (adopted 7 December 2026)', src=(path, d), oal=key)
pr('hco', PR + 'trace-and-checks/lean/CompilerRowInactive26a.lean', 'StdU16CountOnesAdopted16Nov', 'A-3')
pr('htz', PR + 'trace-and-checks/lean/CompilerRowInactive26a.lean', 'StdU16TrailingZerosAdopted16Nov', 'A-4')
pr('hrange', PV + 'one-payment-relayer/lean/PartialCellLawsS7.lean', 'rangeUsizeProver', 'A-8')
pr('hpair', PV + 'one-payment-relayer/lean/PartialCellLawsS7.lean', 'pairUsizeEqProver', 'A-9')
pr('sortAdopted', PR + 'trace-and-checks/lean/CompilerRowPadActive26e.lean', 'StdSortUnstableU16Adopted16Nov', 'A-10')
pr('dedupAdopted', PR + 'trace-and-checks/lean/CompilerRowPadActive26e.lean', 'StdVecDedupU16Adopted16Nov', 'A-11')
pr('dedupTotal', PR + 'attempt-glue/R2LGlueActiveRowsList.lean', 'GlueVecDedupU16Total', 'A-15')
pr('mt1', PR + 'attempt-glue/R2LGlueApplyTotal.lean', 'StdMemTakeVecM31Total', 'A-16')
pr('mt2', PR + 'attempt-glue/R2LGlueApplyTotal.lean', 'StdMemTakeArrVecM31Total', 'A-17')
pr('mt3', PR + 'attempt-glue/R2LGlueApplyTotal.lean', 'StdMemTakeVecQM31Total', 'A-18')
pr('hopt64', PR + 'stage-8-prelude/R2LX8ValidPublic.lean', 'StdOptionEqU64', 'A-19')
pr('hclone', PR + 'folded-sumcheck/surrounding-contracts/Pin3ConFieldTotal.lean', 'StdRangeCloneUsizeTotal', 'A7-3')
pr('hunwrap', PR + 'stage-5-7/R2LS57Sampler.lean', 'StdResultUnwrapOrElseCircle', 'A7-4')
pr('sortTotal', PR + 'attempt-glue/R2LGlueActiveRowsList.lean', 'GlueSortUnstableU16Total', 'A7-5')
h2('zRow', C_I, 'privacy list A7-9 (the list adopts `ZeroizingArray32Row` as B-12 on 7 December 2026 and projects its second field as A7-9)', src=(PR + 'attempt-glue/R2LGlueStage13Exit.lean', 'ZeroizingArray32Row'), oal='A7-9')
h2('row32', C_I, 'privacy list A7-10 (adopted 7 December 2026; the list quotes the row at the instance `wrap32`)', src=(PV + 'real-prover/assembly/R2LAsmEntropy.lean', 'ZeroizingArrayRow'))
h2('row64', C_I, 'privacy list A7-11 (adopted 7 December 2026; same definition as row32 at `wrap64`)', src=(PV + 'real-prover/assembly/R2LAsmEntropy.lean', 'ZeroizingArrayRow'))
h2('hasref32', C_I, 'privacy list A7-12 (adopted 7 December 2026)', src=(PR + 'stage-8-opening/R2LS8PrefixSetup.lean', 'ZeroizingAsRef32Row'))
# adopted: verifier trust map (part one)
for n, f, d in [('ContractNe', 'CoreArraySliceOps_sliceArrayNe.lean', 'sliceArrayNe'), ('ContractMap', 'CoreArraySliceOps_arrayMap.lean', 'arrayMap'),
                ('ContractAny', 'CoreIteratorAny_chunksExactU8.lean', 'chunksExactU8'), ('ContractUnwrap', 'CoreOptionResultCombinators_unwrapOrElse.lean', 'unwrapOrElse'),
                ('ContractReserve', 'AllocatorABICompilerSourceToELF_tryReserveExact.lean', 'tryReserveExact'), ('ContractClone', 'TrustedStd_rangeClone.lean', 'rangeClone')]:
    h2(n, C_I, 'part one of this document (verifier trust-map row, section ' + {'ContractNe':'hNeX1 / ContractNe','ContractMap':'hMapX1 / ContractMap','ContractAny':'hAnyX1 / ContractAny','ContractUnwrap':'hUnwrapX1 / ContractUnwrap','ContractReserve':'hResX1 / ContractReserve','ContractClone':'hCloneX1 / ContractClone'}[n] + ')', src=(CT + f, d))
h2('hNePA', C_I, 'part one: adopted by the owner as written on 7 December 2026 (section hNePA, `PASliceArrayNe`)', src=(LC + 'CpVerifMain.lean', 'PASliceArrayNe'))
h2('hOptEqX1', C_I, 'part one: adopted by the owner as written on 7 December 2026 (section hOptEqX1, `X1OptionEqU64`)', src=(LC + 'CpVerifTerminal.lean', 'X1OptionEqU64'))
h2('hPairNe', C_I, 'adopted by the owner as written, 8 December 2026. Plain reading: `!=` on pairs of 32-bit numbers is true exactly when the pairs differ.', src=(LC + 'CpLinkPackEmitted.lean', 'StdPairNeU32'))
h2('hSort', C_I, 'adopted by the owner as written, 8 December 2026. Plain reading: `sort_unstable` on a slice of 32-bit numbers always succeeds and returns the same elements in non-decreasing order. Accuracy note: the row bundles totality with the functional property.', src=(LC + 'CpLinkPackEmitted2.lean', 'StdSortUnstableU32'))
h2('hDedup', C_I, 'adopted by the owner as written, 8 December 2026. Plain reading: on sorted input `Vec<u32>::dedup` always succeeds and returns the same values, strictly increasing, no longer than the input. Accuracy notes: the row bundles totality with the functional property; it is for sorted input only.', src=(LC + 'CpLinkPackEmitted2.lean', 'StdVecDedupU32'))
# allocation
h2('reserve72', C_II, 'privacy list section 4 item 1 (allocation success, "not a library row"; not adopted as a library row)', src=(PR + 'merkle-and-storage/lean/StdReserveSuccess10.lean', 'StdVecTryReserveExactRows72Success'))
h2('hAlloc57', C_II, 'privacy list section 4 item 2', src=(PR + 'stage-5-7/R2LS57ModelDef.lean', 'Stage57AllocationRequirements'))
h2('halloc', C_II, 'privacy list section 4 item 3', src=(PV + 'real-prover/publication-fixes/FixClosureDomainNew.lean', 'Stage4AllocSuccess'))
h2('havail8', C_II, 'privacy list section 4 item 4', src=(PR + 'stage-8-prelude/R2LX8Settled.lean', 'Stage8AllocationRequirements'))
h2('haw', C_II, 'privacy list section 4 item 5 (model-level allocation success, `weights_total`)')
h2('hae', C_II, 'privacy list section 4 item 6 (model-level allocation success, `evaluation_total`)')
h2('hAlloc', C_II, 'part one: ALLOCATION (hypothesis about the environment)', src=(RV + 'AspisBlitzRustAllocFilter.lean', 'VerifierSevenAllocsOK'))
h2('hBox', C_II, 'part one: ALLOCATION (hypothesis about the environment)', src=(RV + 'AspisBlitzRustCleanFilter.lean', 'ClaimsBoxOK'))
h2('hSmallPA', C_II, 'part one: ALLOCATION', src=(LC + 'CpVerifReverseFold.lean', 'SmallTryReserveOkPA'))
h2('hSmallX1', C_II, 'part one: ALLOCATION', src=(LC + 'CpLinkVerifyCoeffs.lean', 'SmallTryReserveOkX1'))
h2('hBufPA', C_II, 'part one: ALLOCATION', src=(LC + 'CpVerifReversePrepare.lean', 'BufTryReserveOkPA'))
h2('hBoxPA', C_II, 'part one: ALLOCATION', src=(LC + 'CpVerifReverseWire.lean', 'PABoxClaims3Ok'))
# not on any list
h2('mapRow', C_NO, 'privacy list: not listed. `OWNER-ROWS-S7.md` calls `StdArrayMapPointwise19` "the generic pointwise map row that is itself not adopted". It is proved from the adopted `arrayMapProver` (A-1) by `stdArrayMapPointwise19_of_arrayMapProver` (proofs/privacy/real-prover/release/Fix32RowDerivations.lean:119), but `arrayMapProver` is not a hypothesis of this theorem.', src=(PR + 'trace-and-checks/lean/I3StdMapPointwise.lean', 'StdArrayMapPointwise19'))
h2('contents_exact', C_NO, 'not listed under this name. The adopted A7-2 row `PTOP.R2L.C.StdVecTryReserveExactContents` (covers Ok and Err) implies this weaker statement (Ok case only), but this text is not the adopted text.', src=(PV + 'many-payments/lean-emcarry/R2LInterfaces.lean', 'StdTryReserveExactContents'))
h2('intoIter', C_NO, 'privacy list section 3: "DISCHARGED (no longer a binder)": proved from `Aeneas.Std` alone by `stdVecIntoIterU16_of_aeneas` (proofs/privacy/real-prover/release/Rel2Defs.lean:303); still a hypothesis here, not an adopted row.', src=(PR + 'attempt-glue/R2LGlueActiveRowMasks.lean', 'StdVecIntoIterU16'))
h2('htry_arr', C_NO, 'privacy list section 3: "DISCHARGED (no longer a binder)": `stdTryFromSliceArrayRow_of_aeneas` (Rel2Defs.lean:293); still a hypothesis here, not an adopted row.', src=(PR + 'attempt-glue/R2LGlueC1Write.lean', 'StdTryFromSliceArrayRow'))
h2('hrev', C_NO, 'not listed. The adopted A-13 is a different text (`PTOP.R2L.C.StdU32ReverseBits`: `reverse_bits x = ok (reverseWord32 x)`).', src=(PR + 'attempt-glue/R2LGlueDomainPt.lean', 'StdU32ReverseBitsRow'))
h2('hmap', C_NO, 'not listed as stated. Proved from the adopted `arrayMapProver` (A-1) by `stdArrayMapTotal_of_arrayMapProver` (Fix32RowDerivations.lean:99); `arrayMapProver` is not a hypothesis of this theorem.', src=(PR + 'folded-sumcheck/surrounding-contracts/Pin3ConFieldTotal.lean', 'StdArrayMapTotal'))
h2('guard2', C_NO, 'not listed (a structure of library rows of the guard stage).', src=(PR + 'attempt-core/R2LGuards2Rows.lean', 'GuardLibraryRows2'))
h2('hmapQ', C_NO, 'not listed as stated. Proved from the adopted `arrayMapProver` (A-1) by `arrayMapQueryWords8_of_arrayMapProver` (Fix32RowDerivations.lean:147); `arrayMapProver` is not a hypothesis of this theorem.', src=(PR + 'attempt-effects/R2LFacts2Queries.lean', 'ArrayMapQueryWords8'))
h2('hRevSpec', C_NO, 'not listed. The adopted A-13 is `PTOP.R2L.C.StdU32ReverseBits`; this is `PTOP.QuickPin3.StdU32ReverseBits`, a different text (`y.val = rev32 x.val`).', src=(PR + 'quick-check-tables/QuickPin3FibreBridge.lean', 'StdU32ReverseBits'))
h2('hAny', C_NO, 'not listed. Part one: "hAny is unprovable" (two unrelated `Iterator.any.default` constants); the adopted replacement is `hAnyPA` plus `ContractAny`, which the composed theorem does not use (see CPPORT2-RESULT.md, fourth step, part B).')
h2('hResPA', C_NO, 'not listed as stated. Part one: derivable from the adopted A7-2 by `CpRows.paTryReserveExactContents_of_adopted` (CpRowsDerivations.lean:61), but A7-2 is not a hypothesis of this theorem.', src=(LC + 'CpLinkVerifyCoeffs.lean', 'PATryReserveExactContents'))
h2('hUnwrapPA', C_NO, 'not listed. The adopted A7-4 is the narrower `StdResultUnwrapOrElseCircle`; `PAUnwrapOrElse` is the general statement over all types and closures.', src=(LC + 'CpLinkVerifySemantic.lean', 'PAUnwrapOrElse'))
h2('hMapPA', C_NO, 'not listed as stated. Part one: derivable from the adopted `arrayMapProver` (A-1) by `CpRows.paArrayMap_of_adopted` (CpRowsDerivations.lean:87), which is not a hypothesis of this theorem.', src=(LC + 'CpLinkVerifyPrepare.lean', 'PAArrayMap'))

def binder_of(name):
    """(line, text) of the top-level binder `(name : ...)` of the part-two theorem in P2_FILE."""
    txt = (ROOT / P2_FILE).read_text(encoding='utf-8')
    i = txt.index('theorem ' + P2_THM + '\n')
    j = txt.index(':\n    (∀ (H : Hash)', i)
    depth = 0; start = None
    for k in range(i + len('theorem ' + P2_THM), j):
        ch = txt[k]
        if ch == '(':
            if depth == 0: start = k
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth == 0:
                g = txt[start:k + 1]
                if re.match(r'\(' + re.escape(name) + r' :', g):
                    return txt.count('\n', 0, start) + 1, g
    raise SystemExit('binder not found: ' + name)

def build2():
    out = []
    for r in P2:
        r = dict(r)
        r['bline'], r['btext'] = binder_of(r['name'])
        if r['src']:
            path, d = r['src']
            r['dline'], r['dtext'] = extract(path, d)
            r['dloc'] = f'`{path}:{r["dline"]}`'
            if r['oal']:
                r['oal_equal'] = norm(oal_block(r['oal'])) == norm(r['dtext'])
        out.append(r)
    return out


def build():
    out = []
    for r in ROWS:
        path, name = r['src']
        ln, txt = extract(path, name)
        r['line'], r['text'] = ln, txt
        r['loc'] = f'`{path}:{ln}`'
        if r['oal']:
            o = oal_block(r['oal'])
            r['oal_equal'] = norm(o) == norm(r['text'])
        out.append(r)
    return out

def write():
    rows = build()
    L = []
    L.append('# The hypotheses\n')
    L.append('Generated by `docs/completeness/completeness_rows.py write`; verified by `docs/completeness/completeness_rows.py check` (re-extracts every quoted text from its source file in this tree and, for prover rows on the owner approval list, from `' + OAL_PATH + '`, and compares after whitespace normalisation).\n')
    for r in rows:
        L.append(f'## {r["hyp"]}\n')
        L.append(f'- **Class**: {r["cls"]}' + (f' (list entry {r["oal"]}; text identical to the list after whitespace: **{r["oal_equal"]}**)' if r['oal'] else ''))
        L.append(f'- **Source**: {r["loc"]}')
        L.append(f'- **Plain reading**: {r["reading"]}')
        L.append(f'- **Rust documentation**: {r["doc"]}')
        L.append(f'- **Call sites**: {r["sites"]}')
        L.append(f'- **Rust rewrite / on-chain effect**: {r["rewrite"]}')
        L.append(f'\n<!-- ROW {r["key"]} -->\n```lean\n{r["text"]}\n```\n')
    (HERE / 'COMPLETENESS-ROWS.body.md').write_text('\n'.join(L), encoding='utf-8')
    return rows

HWALLET = ('Input condition, not proved in Lean: the payment is one the wallet constructor accepts. '
           'The wallet refuses a transfer whose recipient commitment has limb 7 equal to zero, and a withdrawal whose change commitment has limb 7 equal to zero '
           '(crates/aspis-wallet/src/spend.rs, Error::InvalidCommitment), and its note builder samples the salt again until the commitment passes '
           '(crates/aspis-wallet/src/notes.rs, salt_with). These functions are not in the translated code, so this is a fact about the source that the proof takes as given. '
           'It is not a library row and not an allocation hypothesis.')

P2_INTRO = """# Part two: The composed completeness theorem

Generated by `docs/completeness/completeness_rows.py write2`; verified by `docs/completeness/completeness_rows.py check` (which re-extracts every quoted binder and definition below from its source file and compares after whitespace, and compares the texts that the privacy list quotes with the list).

## The theorem

`CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer_adopted` (`proofs/completeness/real-prover-link/CpAlignFinalAdopted.lean`) restates `CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer` (`CpAlignFinalComposed.lean`). Same conclusion; four hypotheses of the original are removed because an existing lemma derives them from other hypotheses: `ContractOpt` (from `hOptEqX1`, `contractOptEqU64_of_x1OptionEqU64`), `hClonePA` (from `hclone`, `CpRows.paRangeClone_of_adopted`), `hOptEqPA` (from `hopt64`, `CpRows.paOptionEqU64_of_adopted`) and `platform` (unconditional, `platformWord_holds`). It has **74 hypotheses**: the 74 entries below, one class each.

**Conclusion, in plain words** (numbers from the statement): the call is the first call of a fresh wallet (`hEnv`). It ends without a publication with probability at most `eightAttemptG36Exact (7 * 3552902)`, which is at most 33/10000 (both bounds are conjuncts: `lazyMean ... (ind (outcome = .exhausted)) ≤ eightAttemptG36Exact (7 * 3552902)` and `≤ 33/10000`); for every oracle on which the call does not publish, the model outcome is `.exhausted`. For every oracle `H` with `DigestAgree` (the prover's host SHA-256 digest equals the model digest `dig H`) on which the call publishes: the emitted function returns a published proof of 688 + 55,815 = 56,503 bytes (`preBytes` 688, `packed` 55,815, `published.proof.val.length = 56503`), the prover's verifier `ProverAspis...one_tx.verify_unobserved` accepts `packed`, and the `AspisX1` verifier `AspisX1...one_tx.verify_unobserved` accepts `packed`.

**Withdrawal twin** (`..._withdrawal_adopted`): the same 74 hypothesis names; five types differ: `p : PoolV1WithdrawalPublicV1`, `w_rust : PoolV1PairForestWithdrawalWitnessV1`, `hpay : c.payment = .Withdrawal p`, `hcompile` over `compile_pool_v1_pair_forest_withdrawal_merged_c1_v1`, and `hwallet : (p.change_commitment[7]!).val ≠ 0`. **`prove_for_publication` form** (`prove_for_publication_freshWallet_complete_and_x1_verifies_{transfer,withdrawal}_adopted`): the same 74 hypotheses as the emitted form of the same direction (checked by script); the conclusion is stated over `RealR1_client.publication.prove_for_publication` and carries one more antecedent, `HostCoreAttemptAgree` (below).

**`DigestAgree`** is not a binder: it is the antecedent of the first conjunct of the conclusion. Class (iii), two implementations of one function, as in part one (section hd).

**`HostCoreAttemptAgree`** (`CpAlignFinalComposed.lean`, quoted below) is a premise of the `prove_for_publication` form only, as an antecedent in the conclusion next to `DigestAgree`; the emitted form does not have it. It states that one attempt of the prover, `prove_masked_attempt_timed_with_digest` run with the host SHA-256 digest and the core non-degeneracy check (`HostSha256`, `CoreCheck`), equals the same attempt run with the oracle digest `Asm.oracleDigest` and `nonDegenerateCheckInst`, for every secrets value and state. The emitted form is stated over `prover.prove_masked_retrying_from_timed_with_digest Asm.oracleDigest ... PTOP.R2L.Asm3.nonDegenerateCheckInst`, the object that the privacy and redirect page theorems are stated over; the `prove_for_publication` form is about the host-digest function and needs `HostCoreAttemptAgree` to transfer. No theorem in this repository proves `HostCoreAttemptAgree` and it is on no adoption list: it is neither proved nor adopted.

## `hwallet` (class iv)

""" + HWALLET + """

"""

def write2():
    rows = build2()
    L = [P2_INTRO]
    order = [C_I, C_II, C_IV, C_V, C_NO]
    titles = {C_I: '## Class (i): library rows, adopted', C_II: '## Class (ii): allocation success (named hypotheses, not rows)',
              C_IV: '## Class (iv): source facts outside the translation', C_V: '## Class (v): scope and execution premises (including data binders)',
              C_NO: '## NOT ON ANY ADOPTED LIST'}
    for c in order:
        rs = [r for r in rows if r['cls'] == c]
        L.append(titles[c] + f' ({len(rs)})\n')
        if c == C_NO:
            L.append('Each of these is a hypothesis of the theorem that is not the text of any entry of the privacy list (docs/privacy/real-prover/OWNER-APPROVAL-LIST.md), of part one of this document, or of the three rows adopted on 8 December 2026. The note says what was found.\n')
        for r in rows:
            if r['cls'] != c: continue
            L.append(f'### {r["name"]}\n')
            L.append(f'- **Class**: {r["cls"]}')
            L.append(f'- **Where adopted / why this class**: {r["where"]}')
            if r['name'] == 'hwallet': L.append(f'- **Statement of the source fact**: {HWALLET}')
            L.append(f'- **Binder** (`{P2_FILE}:{r["bline"]}`):\n\n<!-- BIND2 {r["name"]} -->\n```lean\n{r["btext"]}\n```')
            if r['src']:
                extra = (f' (text identical to the privacy list entry {r["oal"]} after whitespace: **{r["oal_equal"]}**)' if r['oal'] else '')
                L.append(f'- **Definition** ({r["dloc"]}){extra}:\n\n<!-- DEF2 {r["name"]} -->\n```lean\n{r["dtext"]}\n```')
            L.append('')
    L.append('## `HostCoreAttemptAgree` (premise of the `prove_for_publication` form only)\n')
    ln, tx = extract(LC + 'CpAlignFinalComposed.lean', 'HostCoreAttemptAgree')
    L.append(f'Definition (`{LC}CpAlignFinalComposed.lean:{ln}`):\n\n<!-- DEF2 HostCoreAttemptAgree -->\n```lean\n{tx}\n```\n')
    return '\n'.join(L)

def splice2():
    md_path = HERE / 'COMPLETENESS-ROWS.md'
    md = md_path.read_text(encoding='utf-8')
    i = md.find(P2_MARK)
    head = md if i < 0 else md[:i]
    if not head.endswith('\n\n'): head = head.rstrip('\n') + '\n\n'
    md_path.write_text(head + write2(), encoding='utf-8')
    print('part two written:', len(P2), 'hypotheses')

def check2():
    rows = build2()
    md = (HERE / 'COMPLETENESS-ROWS.md').read_text(encoding='utf-8')
    bad = 0
    def quoted(tag, key):
        m = re.search(r'<!-- ' + tag + ' ' + re.escape(key) + r' -->\n```lean\n(.*?)\n```', md, re.S)
        return m.group(1) if m else None
    for r in rows:
        q = quoted('BIND2', r['name'])
        if q is None or norm(q) != norm(r['btext']):
            print('PART TWO BINDER MISMATCH', r['name']); bad += 1
        if r['src']:
            q = quoted('DEF2', r['name'])
            if q is None or norm(q) != norm(r['dtext']):
                print('PART TWO DEFINITION MISMATCH', r['name']); bad += 1
            if r['oal'] and not r['oal_equal']:
                print('NOT IDENTICAL TO OWNER LIST', r['name'], r['oal']); bad += 1
    ln, tx = extract(LC + 'CpAlignFinalComposed.lean', 'HostCoreAttemptAgree')
    q = quoted('DEF2', 'HostCoreAttemptAgree')
    if q is None or norm(q) != norm(tx):
        print('PART TWO DEFINITION MISMATCH HostCoreAttemptAgree'); bad += 1
    if HWALLET not in md:
        print('hwallet wording missing'); bad += 1
    print(f'part two: {len(rows)} hypotheses checked, mismatches: {bad}')
    return bad

def check():
    rows = build()
    md = (HERE / 'COMPLETENESS-ROWS.md').read_text(encoding='utf-8')
    bad = 0
    for r in rows:
        m = re.search(r'<!-- ROW ' + re.escape(r['key']) + r' -->\n```lean\n(.*?)\n```', md, re.S)
        if not m or norm(m.group(1)) != norm(r['text']):
            print('QUOTE MISMATCH', r['key']); bad += 1
        if r['oal'] and not r['oal_equal']:
            print('NOT IDENTICAL TO OWNER LIST', r['key'], r['oal']); bad += 1
    total = len(rows)
    print(f'rows checked: {total} of {total}, mismatches: {bad}')
    bad += check2()
    sys.exit(1 if bad else 0)

if __name__ == '__main__':
    {'write': write, 'write2': splice2, 'check': check}[sys.argv[1]]()
