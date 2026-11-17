# P2-SEM round 12

Merged origin/future-version first (`fa2cb8d14009888d1982e452f230b00678932cf0`), then refreshed and merged its later head `ff5fa2d47a06152d181d9603b6ef6af735c85a0d` at `d9b8ffe05ec745b51b5f7b719990f13134c2248c` before final validation. Read /Users/dominic/ZK/AGENTS.md completely, the round-11 lead review and host p0/sem/LEAD-NOTES.md. OLD bind-first environment of record retained; no X20 environment is used. `bash W/p0/env/check_env.sh` passed all four pinned emission hashes before the first compile.

## Claims established

All twelve new Lean modules are additions under lean/refine. The landed `AspisDigPreparedAlignment.lean`, `AspisDigRelationInputs.lean`, Context producers, model, contracts, Rust, emission and Aeneas sources are untouched.

- `AspisDigSourceAlignment.source_preparedAlignment` proves the same seven prepared-alignment conclusions as the landed DIG producer, directly on the buffered source guard and exact q/input equations. It derives semantic-alpha/z canonicality and their reader identities, both alpha identities and kappa identity. No Context or prepare_packed allocation success.
- `AspisDigSourceRho.source_rho` and `AspisDigSourceRelation.source_relationInputs` derive canonical/aligned rho and unchanged RelationInputs: actual relation coefficient decodes, canonical alpha0/alpha1/claim, polynomial identities, sampled alphas and the exact JointFunctionalBinding.claimedValue identity. No relation boundary or acceptance result is a premise.
- `AspisSemanticSourcePublic.source_public_parsed` derives public parsed existence from hpub and successful verify_unobserved alone. The accepted serializer supplies canonical public fields. Transfer uses the corrected R-BIND round trip. Withdrawal additionally uses the terminal reached by that semantic verification: the source composition rejects `some 0`, so the canonical native amount has nonzero abstraction. `terminal_present_amount_ne_zero` reduces only this rejecting branch; it does not execute the later wrapping shift. No public-parser success or allocation-success premise is added.
- `AspisSemanticSourceClaims.source_semantic_claims`, `AspisSemanticSourceFinish.source_finish_model`, `AspisSemanticSourceTerminal.source_terminal_values` and `AspisSemanticSourceEquation.source_equation_endpoint` reproduce the accepted round-11 reader/arithmetic composition on the buffered source guard. They derive all required native successes and canonicality. The unchanged EquationEndpoint uses the actual input reader's decoded public and data, and its exact typedRows/take33 expression.
- `AspisSemanticHsem.hsem` proves **the exact family used at AspisAcceptanceJoin.lean:63**, retaining its original hpub/parseSummed guard and SemEndpoint's original buffered-parser/verify_unobserved/Prepared.new guard. Its only other hypotheses are the two named SEM-B facts in their exact round-11 consumer shapes and the four library contracts below.
- `AspisSemanticDigestFact.semantic_digest_fact` instantiates the landed, proved `Semantic.SemBFact_public_digest_packed`, converting membership canonicality to indexed canonicality. It does not strengthen a contract or re-prove the digest kernel.
- `AspisSemanticHsemDigest.hsem_with_library_digest` instantiates that digest fact in the exact hsem. The sole remaining implementation hypothesis is **SemBFact_evaluate_with_selectors**, with exactly that name and the unchanged consumer shape. It is not a library-contracts-only hsem yet.

Every theorem's complete statement, exact file:line, and claim classification is in `P2-SEM-ROUND12-STATEMENTS.md`. The complete `#check @` hypothesis lists, each `#print axioms`, the printed SemEndpoint body and acceptance_join's complete family list are in `P2-SEM-ROUND12-CHECKS.log`. The final audit is `AspisSemanticRound12Audit.lean`.

The exact family conclusion of both hsem theorems is:

```lean
∀ mpub parsed,
  Semantic.absPublic pub = .ok (some mpub) →
  AspisOneTx.parseSummed (codecModelBytes proof) = some parsed →
  Join.SemEndpoint pub proof H
    (transcript D X mpub (codecModelBytes proof) parsed H 40) parsed
```

These are source-to-model refinement/composition results, conditional as stated. They are not a frozen release replay, complete acceptance join instantiation, oracle-law transport, or security bound.

## Every hypothesis and its justification

The data parameters are D/X, native pub/proof, H and, for the producer helpers, actual mpub/parsed/p/g/q/i/source/sem and reader views. D/X are the unchanged decoder/extractor data of the family, not implementation-success assumptions.

The source producer guard is exactly hpub, parseSummed, packedBufferedParsePath, abstractPackedParsed equality, verify_unobserved success, Prepared.new success on the zero scratch array, and the exact queries/input equations on take33 of the same transcript. These are the brief's authorized domain. The opening-view reader success in source_preparedAlignment and source_terminal_values is a local reader domain, derived from the actual input reader by the calling composition. The local terminal_present_amount_ne_zero helper uses actual public-adapter/terminal success; source_public_parsed derives those from verification. None becomes an extra hsem parameter. source_public_parsed needs only hpub and verify_unobserved success. The complete source statements expose all these local domains.

For hsem, the contracts are:

| Contract parameter | Trust row | Relation to existing five |
|---|---|---|
| ContractNe: CoreArraySliceOps.sliceArrayNe | CoreArraySliceOps / HM-D | Existing |
| ContractMap: CoreArraySliceOps.arrayMap | CoreArraySliceOps / HM-D | Existing |
| ContractUnwrap: CoreOptionResultCombinators.unwrapOrElse | CoreOptionResultCombinators / HM-C | Existing |
| ContractClone: TrustedStd.rangeClone | TrustedStd / Range<usize>::clone | **ADDITION** |

The ADDITION is the already named Prop-valued contract `contracts/TrustedStd_rangeClone.lean`, not a new axiom. Pinned rustc 1.100.0-nightly (`923c95cdf`, 2026-09-16), `library/core/src/ops/range.rs:83-93`, derives Clone for Range.start/end; usize Clone is identity. Pinned source SHA256 `5d791bd2ee8997e93ac72c35db831815d9acbb7aed05cd1539799b7677a13d20`. No contract beyond these four, no PlatformWord64, no allocator-success promise and no strengthened library contract is introduced. The existing chunksExactU8 and tryReserveExact contracts are not additional hsem parameters.

The two implementation hypotheses of generic hsem are named SemBFact_public_digest_packed and SemBFact_evaluate_with_selectors. Their complete statements are printed verbatim in STATEMENTS.md and CHECKS.log. The former is instantiated by the landed native digest theorem in hsem_with_library_digest. The latter remains exactly the round-11 copy producer: actual public adapter, canonical lambda/chi, canonical a/h1 and selectors imply compositionCopySource success, canonical residual/active and the unchanged copyEvaluateWithSelectors/copyActiveLiteral identities. It is an open source-refinement obligation, not an added cryptographic assumption. No success, canonicality or model acceptance premise occurs outside these named authorized facts and the original family guard.

## Canonicality and success discharge

The canonical high/low selectors are derived by point_selectors_model inside the reached composition consumer. Canonical z/succ_z/xor12_z come from strict native claim decoding and checked row-selection identities. The seven public array groups (anchor, nullifier, present recipient, change, snapshot frontier, next_root, next_frontier) come from public_semantic_input_canonical on the actual accepted serializer; asset/amount and public projection come from public_semantic_projection using the input reader's public decode. The public parse needed to construct that input is now derived first by source_public_parsed, so this is not circular.

All fifteen initial challenge values/canonicality come from packed_begin_record_values / packed_begin_view_values and begin_challenge_canonical. Strict semantic claim decodes discharge claims, extra and before_z1 canonicality; packed_semantic_values and source_preparedAlignment discharge alpha/z sampling and retention. Actual semantic terminal, mask-selection/mask-evaluation, eta multiply, additions and equality successes are extracted by verify_finish_arithmetic_source / verify_finish_masked_model. semantic_rounds_reader_equations supplies all three equation clauses for the reader's own universally quantified claim and polynomials. These existing source helpers are reused with their exact stated contracts, then composed on the new buffered guard.

## Validation and evidence

Smallest changed modules compiled first, one host capped scope at a time. Every launch checked absence of W/p0/HOLD. Every job used FV_CAP_G=8, MemorySwapMax=0, `lean -j1 -M7000 -DElab.async=false`, with explicit MemoryHigh/MemoryMax. The OLD corrected bind objects precede env/x6. The lane overlay is first; unchanged DIG/ABS/CODEC/PARSE/ACC/WTS and landed SEM-B objects are reused by reference. No object tree is copied. Full LEAN_PATH, launch-parent revision, source hash, exact command, exit, wall, peak RSS, swaps and cgroup receipt are recorded per attempt in COMPILES.json.

All twelve final-source modules have clean exit-0 focused compiles. The single final focused import/check/axiom audit, `P2-SEM-r12-audit-1`, exited 0, wall 0:04.29, peak RSS 4,519,544 KiB, swaps 0. No package-wide or frozen-manifest replay was run. Runtime/SBF/reproducibility suites were not repeated for these Lean-only additions. FINAL.json selects accepted source hashes; VALIDATION.md gives the complete per-target metrics.

The 539 imported local source/object pairs in DEPENDENCIES.json all hash-match, including the landed native digest closure. AXIOMS.json maps every accepted external constant to its pinned declaration and trust row, using the existing trust-map/registry hashes. Accepted output contains only propext, Classical.choice, Quot.sound and pinned TypesExternal/FunsExternal constants. No custom axiom, sorryAx, ofReduceBool or native_decide is accepted.

The first rho attempt lacked an OraclePortSelectedDraft open; adding it fixed name resolution. The first public helper used dependent elimination on Result equality and a reserved local identifier; the replacement uses Result.ok_injective followed by constructor disjointness and renames the local variable. Those failed receipts and their diagnostics are retained in COMPILES.json; they are not evidence. Later final-source compiles of five modules followed comment corrections from Context to the buffered source guard. No memory failure, raised limits or unchanged full regression occurred.

## Remaining work

The latest merged future-version has not landed SemBFact_evaluate_with_selectors. The exact hsem is proved conditional on its exact shape, and the public digest is already instantiated. The next concrete deliverable is to import and instantiate the SEM-B copy theorem once it lands, yielding hsem with only the four named library contracts. No Context/allocation-success surrogate was added while waiting. Complete security and release-artifact closure remain outside this result.

Status: target not yet established.

## Closing landing review

Proof/source commit: `94882d03ab6`. All FINAL.json hashes identify the identical Lean files in that commit; per-attempt launch-parent revisions remain recorded without rewriting history. Maximum accepted final-source peak RSS is 4,531,748 KiB. The focused final audit is the sole final import/axioms audit; no unchanged compile was repeated after recording this review.

From `/Users/dominic/ZK/.worktrees/future-version`, ran `python3 -I /Users/dominic/aspis-lead-infra/review_landing.py 94882d03ab6`: exit 0. Trial merged tree `748ccd99e147`. All twenty changes are additions inside the two permitted directories. All twelve Lean files have recorded hashes, clean exit-0 compiles and bind-first evidence; all “without” lists are empty. No unsound construct, raised limit, co-author line or trial merge conflict. Largest blob 442,985 bytes. The review histogram includes retained failed-attempt diagnostics; FINAL/AXIOMS select only clean accepted evidence, and no exit-zero entry on a committed source shows sorryAx.

Final origin refresh still has no landed declaration of SemBFact_evaluate_with_selectors. Its exact implementation shape is the sole remaining source-refinement hypothesis of hsem_with_library_digest, alongside the four named contracts. Importing and instantiating that theorem is the next deliverable when it lands. This closing record changes no proof or environment.

Status: target not yet established.

## Lead review of round 12 (zk-11, 17 November 2026)

Accepted: the exact hsem family is PROVED. AspisSemanticHsemDigest.hsem_with_library_digest concludes exactly the acceptance-join family (∀ mpub parsed, absPublic pub = .ok (some mpub) → parseSummed (codecModelBytes proof) = some parsed → Join.SemEndpoint pub proof H (transcript D X mpub … H 40) parsed). It does so on new source-guarded DIG producers (the landed Context producers untouched) with public parsed existence from the buffered guard. No allocation-success premise and no strengthened contract. Remaining hypotheses: SemBFact_evaluate_with_selectors (exact shape; P2-SEM-B round 5) and the contracts sliceArrayNe, arrayMap, unwrapOrElse (existing) plus TrustedStd.rangeClone (ADDITION, verifier trust map row 9). review_landing.py at c81ae1d28ce: 12/12 clean and bind-first; 539 dependency pairs hash-match.
Next: instantiate the end-to-end bound with hsem (seven endpoints), conditional on SemBFact_evaluate_with_selectors, stating the contract list (the five plus rangeClone).
Status: target not yet established.
