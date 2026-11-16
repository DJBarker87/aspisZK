# P1-CODEC round-2 caller-width audit

Pinned source: `3df10bfced17a0b4a4ef65c638c03291e0d46cc5`.
Read-only enumeration command:

```text
git -C /Users/dominic/ZK grep -n 'from_le_bytes' 3df10bfced17 -- crates/aspis-core/src crates/aspis-r1-cost-probe/src
```

Caller obligation for composition: **callers pass length exactly n**, with
n=4 for M31, 8 for CM31, 16 for QM31, 32 for WideExact. This is a source
inspection audit, not a Lean proof that all callers execute safely. In
particular, syntactic subrange widths do not discharge index arithmetic,
no-wrap, outer buffer bounds, canonicality, or unwrap safety.

`E` aliases WideExact and `K` aliases QM31. The table conservatively includes
non-test verifier/helper code in these crates, including legacy public paths,
feature alternatives and measurement probes; membership does not establish
reachability from the pinned deployed entrypoint. Tests, prover/host-only
modules, the retired audit-eight-way path, proof-only Kani/aeneas_ref cells,
and host-only/unused onchain reference variants are excluded. The source
library's nested M31/CM31 calls are included. The call-site classification
“syntactic” includes a fixed array type or constant expansion; a named slice
variable produced by an iterator or parser is explicitly marked No.

Constants: circle_prefix.rs:52 ENCODED_QM31_LEN=16;
circle_query.rs:32 CIRCLE_QUERY_QM31_BYTES=16;
state_only_query.rs:21 STATE_ONLY_QM31_BYTES=16;
proof.rs:68 OOD_VALUE_LEN=16; state_only_prefix.rs:163 tau width=16;
compact.rs:41 OFF_ROUND0=OFF_INACTIVE+32. All references in this file
are pinned Rust line numbers, not current working-tree lines.

## Pinned emitted field callers

The following 16 call sites are in functions whose Rust signature source
locations appear in the checked AspisX1 Funs.lean. This is a declaration
presence check against the pinned emission, followed by body inspection;
it is not a whole-entrypoint reachability proof. It avoids mistaking legacy,
measurement or feature-alternative helpers for the pinned caller obligation.
The 97-row conservative source cross-check follows separately.

| Pinned source | Decoder / n | Argument | Is length syntactically n? / width evidence |
|---|---|---|---|
| `crates/aspis-core/src/field.rs:415` | M31 / 4 | `a_bytes` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-core/src/field.rs:420` | M31 / 4 | `b_bytes` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-core/src/field.rs:1126` | CM31 / 8 | `&bytes[0..8]` | Yes, explicit subrange has width 8 (named constants expanded where used). |
| `crates/aspis-core/src/field.rs:1127` | CM31 / 8 | `&bytes[8..16]` | Yes, explicit subrange has width 8 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:68` | M31 / 4 | `q[s * 120 + l * 4..s * 120 + l * 4 + 4].try_into().unwrap()` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:76` | K / 16 | `&q[s * 120 + 104..s * 120 + 120]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:77` | K / 16 | `&q[480 + s * 32..480 + s * 32 + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:78` | K / 16 | `&q[480 + s * 32 + 16..480 + s * 32 + 32]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:156` | E / 32 | `&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]` | Yes after constant expansion: `OFF_ROUND0 = OFF_INACTIVE + 32` (compact.rs:41). |
| `crates/aspis-r1-cost-probe/src/compact.rs:141` | QM31 / 16 | `c` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:126` | E / 32 | `&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]` | Yes after constant expansion: `OFF_ROUND0 = OFF_INACTIVE + 32` (compact.rs:41). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:656` | E / 32 | `&bytes[..32]` | Yes, explicit subrange has width 32 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:657` | E / 32 | `&bytes[32..]` | No at call syntax; `bytes` is the preceding exact 64-byte certificate slice (:655), so remainder is 32. |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:53` | WideExact / 32 | `bytes` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-r1-cost-probe/src/verifier.rs:40` | E / 32 | `c` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-r1-cost-probe/src/weights.rs:25` | E / 32 | `&bytes[i*32..(i+1)*32]` | Yes, explicit subrange has width 32 (named constants expanded where used). |

## Conservative non-test source cross-check

| Pinned source | Decoder / n | Argument | Is length syntactically n? / width evidence |
|---|---|---|---|
| `crates/aspis-core/src/circle_hiding_prefix.rs:144` | QM31 / 16 | `&bytes[offset..offset + ENCODED_QM31_LEN]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_hiding_prefix.rs:271` | QM31 / 16 | `self.initial_mask_claim_bytes` | Yes by field type `&[u8; ENCODED_QM31_LEN]` (=16). |
| `crates/aspis-core/src/circle_hiding_prefix.rs:289` | QM31 / 16 | `&self.statement_evaluations_bytes[start..start + ENCODED_QM31_LEN]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_hiding_prefix.rs:294` | QM31 / 16 | `self.final_polynomial_bytes .get(start..start + ENCODED_QM31_LEN)?,` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_line_merkle.rs:160` | QM31 / 16 | `&self.leaf[start..start + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_line_merkle.rs:407` | QM31 / 16 | `value` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-core/src/circle_merkle.rs:286` | M31 / 4 | `value.try_into().unwrap()` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-core/src/circle_merkle.rs:297` | QM31 / 16 | `value` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-core/src/circle_openings.rs:909` | QM31 / 16 | `&leaf[offset..offset + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_pcs_shape.rs:238` | QM31 / 16 | `&evaluation_bytes[offset..offset + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_pcs_shape.rs:285` | M31 / 4 | `encoded` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-core/src/circle_pcs_shape.rs:294` | QM31 / 16 | `&c2_leaf[offset..offset + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_prefix.rs:222` | QM31 / 16 | `self.ood_value_bytes.get(start..start + ENCODED_QM31_LEN)?` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_prefix.rs:230` | QM31 / 16 | `&self.sumcheck_bytes[start..start + ENCODED_QM31_LEN]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_prefix.rs:423` | QM31 / 16 | `self.statement_evaluations_bytes .get(start..start + ENCODED_QM31_LEN)?,` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_prefix.rs:431` | QM31 / 16 | `self.final_polynomial_bytes .get(start..start + ENCODED_QM31_LEN)?,` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_prefix.rs:463` | QM31 / 16 | `&bytes[offset..offset + ENCODED_QM31_LEN]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/circle_query.rs:162` | M31 / 4 | `bytes.try_into().ok()?` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-core/src/circle_query.rs:204` | QM31 / 16 | `&c2_leaf[offset..offset + CIRCLE_QUERY_QM31_BYTES]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/field.rs:415` | M31 / 4 | `a_bytes` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-core/src/field.rs:420` | M31 / 4 | `b_bytes` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-core/src/field.rs:1126` | CM31 / 8 | `&bytes[0..8]` | Yes, explicit subrange has width 8 (named constants expanded where used). |
| `crates/aspis-core/src/field.rs:1127` | CM31 / 8 | `&bytes[8..16]` | Yes, explicit subrange has width 8 (named constants expanded where used). |
| `crates/aspis-core/src/r0/onchain.rs:97` | E / 32 | `&proof.y0[32 * j..32 * j + 32]` | Yes, explicit subrange has width 32 (named constants expanded where used). |
| `crates/aspis-core/src/r0/wire.rs:94` | E / 32 | `&bytes` | Yes, local `[u8; 32]` buffer (wire.rs:92 or :255). |
| `crates/aspis-core/src/r0/wire.rs:248` | E / 32 | `&bytes[32*i..32*(i+1)]` | Yes, explicit subrange has width 32 (named constants expanded where used). |
| `crates/aspis-core/src/r0/wire.rs:256` | E / 32 | `&b` | Yes, local `[u8; 32]` buffer (wire.rs:92 or :255). |
| `crates/aspis-core/src/state_only_masked_switch.rs:172` | QM31 / 16 | `self.take(16)?` | No at call syntax; successful `take(16)` returns exactly 16 bytes. |
| `crates/aspis-core/src/state_only_masked_switch.rs:531` | QM31 / 16 | `&xf_leaf[16 * slot..16 * (slot + 1)]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_masked_switch.rs:534` | QM31 / 16 | `&xf_leaf[f_start..f_start + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_masked_switch.rs:536` | QM31 / 16 | `&u_leaf[16 * slot..16 * (slot + 1)]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_prefix.rs:275` | QM31 / 16 | `&bytes[offset..offset + ENCODED_QM31_LEN]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_prefix.rs:396` | QM31 / 16 | `self.initial_mask_claim_bytes` | Yes by field type `&[u8; ENCODED_QM31_LEN]` (=16). |
| `crates/aspis-core/src/state_only_prefix.rs:404` | QM31 / 16 | `&self.statement_evaluations_bytes[start..start + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_prefix.rs:409` | QM31 / 16 | `self.final_polynomial_bytes.get(start..start + 16)?` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_prefix.rs:449` | QM31 / 16 | `tau_bytes` | Yes by inferred/declared array type `[u8; STATE_ONLY_PROFILE21_TAU_BYTES]` (=16; state_only_prefix.rs:163,:418). |
| `crates/aspis-core/src/state_only_prefix.rs:465` | QM31 / 16 | `self.tau_bytes` | Yes by inferred/declared array type `[u8; STATE_ONLY_PROFILE21_TAU_BYTES]` (=16; state_only_prefix.rs:163,:418). |
| `crates/aspis-core/src/state_only_prefix.rs:471` | QM31 / 16 | `&self.logical_u_bytes[start..start + ENCODED_QM31_LEN]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_prefix.rs:524` | QM31 / 16 | `&self.d_claims_bytes[start..start + ENCODED_QM31_LEN]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_prefix.rs:1672` | WideExact / 32 | `bytes` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-core/src/state_only_prefix.rs:1706` | WideExact / 32 | `bytes` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-core/src/state_only_prefix.rs:1821` | WideExact / 32 | `&payload[j*32..(j+1)*32]` | Yes, explicit subrange has width 32 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_query.rs:108` | QM31 / 16 | `&c2_leaf[offset..offset + STATE_ONLY_QM31_BYTES]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_query.rs:152` | QM31 / 16 | `&c2_leaf[offset..offset + STATE_ONLY_QM31_BYTES]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_spend_query.rs:92` | QM31 / 16 | `&c2_leaf[offset..offset + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_spend_relation.rs:25` | QM31 / 16 | `&d_claims_bytes[start..start + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_spend_relation.rs:29` | QM31 / 16 | `&d_claims_bytes[start..start + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/state_only_sumcheck.rs:234` | QM31 / 16 | `chunk` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-core/src/statement_sumcheck.rs:156` | QM31 / 16 | `chunk` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-core/src/v7_fixed_canonical_audit.rs:61` | QM31 / 16 | `&self.bytes[start..start + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/verify.rs:273` | CM31 / 8 | `chunk` | No at call syntax; enclosing `chunks_exact(8)` iterator supplies width 8. |
| `crates/aspis-core/src/verify.rs:279` | QM31 / 16 | `chunk` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-core/src/verify.rs:288` | QM31 / 16 | `chunk` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-core/src/verify.rs:353` | QM31 / 16 | `&c2_bytes[offset..offset + OOD_VALUE_LEN]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/verify.rs:586` | QM31 / 16 | `encoded_value` | Yes by parameter type `[u8; OOD_VALUE_LEN]` (=16; proof.rs:68). |
| `crates/aspis-core/src/verify.rs:1076` | QM31 / 16 | `bytes` | No at call syntax; preceding `cursor.take(OOD_VALUE_LEN)` supplies 16 on success. |
| `crates/aspis-core/src/verify.rs:1168` | QM31 / 16 | `chunk` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-core/src/verify.rs:1194` | QM31 / 16 | `chunk` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-core/src/verify.rs:1333` | QM31 / 16 | `&chunk[0..16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-core/src/verify.rs:1335` | QM31 / 16 | `&chunk[16..32]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:68` | M31 / 4 | `q[s * 120 + l * 4..s * 120 + l * 4 + 4].try_into().unwrap()` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:76` | K / 16 | `&q[s * 120 + 104..s * 120 + 120]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:77` | K / 16 | `&q[480 + s * 32..480 + s * 32 + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:78` | K / 16 | `&q[480 + s * 32 + 16..480 + s * 32 + 32]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:156` | E / 32 | `&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]` | Yes after constant expansion: `OFF_ROUND0 = OFF_INACTIVE + 32` (compact.rs:41). |
| `crates/aspis-r1-cost-probe/src/candidate.rs:459` | E / 32 | `&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]` | Yes after constant expansion: `OFF_ROUND0 = OFF_INACTIVE + 32` (compact.rs:41). |
| `crates/aspis-r1-cost-probe/src/compact.rs:141` | QM31 / 16 | `c` | No at call syntax; enclosing `chunks_exact(16)` iterator supplies width 16. |
| `crates/aspis-r1-cost-probe/src/fast_dots.rs:20` | M31 / 4 | `q[slot * 120 + term * 4..slot * 120 + term * 4 + 4] .try_into() .unwrap(),` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-r1-cost-probe/src/fast_dots.rs:57` | QM31 / 16 | `&q[slot*120+104..slot*120+120]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/fast_dots.rs:59` | QM31 / 16 | `&q[offset0..offset0 + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/fast_dots.rs:61` | QM31 / 16 | `&q[offset1..offset1 + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:126` | E / 32 | `&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]` | Yes after constant expansion: `OFF_ROUND0 = OFF_INACTIVE + 32` (compact.rs:41). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:656` | E / 32 | `&bytes[..32]` | Yes, explicit subrange has width 32 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:657` | E / 32 | `&bytes[32..]` | No at call syntax; `bytes` is the preceding exact 64-byte certificate slice (:655), so remainder is 32. |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:1133` | K / 16 | `&openings[104..120]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:1134` | K / 16 | `&openings[480..496]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:1176` | K / 16 | `&q[at..at + 16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:1215` | K / 16 | `&openings[104..120]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:1216` | M31 / 4 | `openings[0..4].try_into().unwrap()` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:1220` | K / 16 | `&openings[480..496]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/r1_semantic.rs:36` | QM31 / 16 | `&part[..16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:53` | WideExact / 32 | `bytes` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:82` | QM31 / 16 | `&bytes[..16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:186` | WideExact / 32 | `bytes` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:498` | WideExact / 32 | `&payload[j * 32..(j + 1) * 32]` | Yes, explicit subrange has width 32 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:1347` | QM31 / 16 | `&bytes[32*value..32*value+16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/semantic.rs:28` | QM31 / 16 | `&part[..16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/semantic_wire.rs:67` | WideExact / 32 | `bytes` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-r1-cost-probe/src/semantic_wire.rs:102` | WideExact / 32 | `bytes` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-r1-cost-probe/src/semantic_wire.rs:217` | WideExact / 32 | `&payload[j*32..(j+1)*32]` | Yes, explicit subrange has width 32 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/verifier.rs:40` | E / 32 | `c` | No at call syntax; enclosing `chunks_exact(32)` iterator supplies width 32. |
| `crates/aspis-r1-cost-probe/src/verifier.rs:112` | M31 / 4 | `q[s*120+l*4..s*120+l*4+4].try_into().unwrap()` | Yes, fixed `[u8; 4]` argument type (a preceding conversion may fail). |
| `crates/aspis-r1-cost-probe/src/verifier.rs:113` | K / 16 | `&q[s*120+104..s*120+120]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/verifier.rs:114` | K / 16 | `&q[480+s*32+l*16..480+s*32+l*16+16]` | Yes, explicit subrange has width 16 (named constants expanded where used). |
| `crates/aspis-r1-cost-probe/src/verifier.rs:419` | E / 32 | `&self.raw::<32>()` | Yes, `raw::<32>()` returns `[u8; 32]`. |
| `crates/aspis-r1-cost-probe/src/verifier.rs:421` | K / 16 | `&self.raw::<16>()` | Yes, `raw::<16>()` returns `[u8; 16]`. |
| `crates/aspis-r1-cost-probe/src/weights.rs:25` | E / 32 | `&bytes[i*32..(i+1)*32]` | Yes, explicit subrange has width 32 (named constants expanded where used). |

## Primitive integer reads

These readers take fixed arrays at the Rust interface, hence length is
syntactically 2/4/8 by type in every listed call. A `try_into`/`raw` producer
can still abort or reject before the reader. They are included to account for
the primitive hits in the requested grep; their surrounding parsers are not
refined by the field codec lane.

| Pinned source | Reader / width | Argument |
|---|---|---|
| `crates/aspis-core/src/circle_hiding_prefix.rs:246` | u64 / 8 | `bytes[PAYMENT_HIDING_PREFIX_OFFSETS.nonce_start ..PAYMENT_HIDING_PREFIX_OFFSETS.nonce_start + CANDIDATE_NONCE_LEN] .try_into() .unwrap(),` |
| `crates/aspis-core/src/circle_hiding_prefix.rs:255` | u64 / 8 | `bytes[start..start + CANDIDATE_NONCE_LEN] .try_into() .unwrap(),` |
| `crates/aspis-core/src/circle_hiding_prefix.rs:261` | u64 / 8 | `bytes[PAYMENT_HIDING_PREFIX_OFFSETS.batch_nonce_start ..PAYMENT_HIDING_PREFIX_OFFSETS.batch_nonce_start + CANDIDATE_NONCE_LEN] .try_into() .unwrap(),` |
| `crates/aspis-core/src/circle_line_merkle.rs:237` | u16 / 2 | `self.take(layer, 2)?.try_into().unwrap()` |
| `crates/aspis-core/src/circle_line_merkle.rs:241` | u32 / 4 | `self.take(layer, 4)?.try_into().unwrap()` |
| `crates/aspis-core/src/circle_merkle.rs:113` | u16 / 2 | `self.take(2)?.try_into().unwrap()` |
| `crates/aspis-core/src/circle_merkle.rs:117` | u32 / 4 | `self.take(4)?.try_into().unwrap()` |
| `crates/aspis-core/src/circle_prefix.rs:387` | u64 / 8 | `bytes[start..start + CANDIDATE_NONCE_LEN] .try_into() .unwrap(),` |
| `crates/aspis-core/src/circle_prefix.rs:411` | u64 / 8 | `bytes[CANDIDATE_PREFIX_OFFSETS.nonce_start ..CANDIDATE_PREFIX_OFFSETS.nonce_start + CANDIDATE_NONCE_LEN] .try_into() .unwrap(),` |
| `crates/aspis-core/src/circle_query.rs:223` | u32 / 4 | `encoded[0..4].try_into().unwrap()` |
| `crates/aspis-core/src/circle_query.rs:224` | u32 / 4 | `encoded[4..8].try_into().unwrap()` |
| `crates/aspis-core/src/circle_query.rs:225` | u32 / 4 | `encoded[8..12].try_into().unwrap()` |
| `crates/aspis-core/src/circle_query.rs:226` | u32 / 4 | `encoded[12..16].try_into().unwrap()` |
| `crates/aspis-core/src/circle_query.rs:261` | u32 / 4 | `encoded[0..4].try_into().unwrap()` |
| `crates/aspis-core/src/circle_query.rs:262` | u32 / 4 | `encoded[4..8].try_into().unwrap()` |
| `crates/aspis-core/src/circle_query.rs:263` | u32 / 4 | `encoded[8..12].try_into().unwrap()` |
| `crates/aspis-core/src/circle_query.rs:264` | u32 / 4 | `encoded[12..16].try_into().unwrap()` |
| `crates/aspis-core/src/field/wide_exact.rs:260` | u32 / 4 | `[bytes[0], bytes[1], bytes[2], bytes[3]]` |
| `crates/aspis-core/src/field/wide_exact.rs:261` | u32 / 4 | `[bytes[4], bytes[5], bytes[6], bytes[7]]` |
| `crates/aspis-core/src/field/wide_exact.rs:262` | u32 / 4 | `[bytes[8], bytes[9], bytes[10], bytes[11]]` |
| `crates/aspis-core/src/field/wide_exact.rs:263` | u32 / 4 | `[bytes[12], bytes[13], bytes[14], bytes[15]]` |
| `crates/aspis-core/src/field/wide_exact.rs:264` | u32 / 4 | `[bytes[16], bytes[17], bytes[18], bytes[19]]` |
| `crates/aspis-core/src/field/wide_exact.rs:265` | u32 / 4 | `[bytes[20], bytes[21], bytes[22], bytes[23]]` |
| `crates/aspis-core/src/field/wide_exact.rs:266` | u32 / 4 | `[bytes[24], bytes[25], bytes[26], bytes[27]]` |
| `crates/aspis-core/src/field/wide_exact.rs:267` | u32 / 4 | `[bytes[28], bytes[29], bytes[30], bytes[31]]` |
| `crates/aspis-core/src/field.rs:240` | u32 / 4 | `bytes` |
| `crates/aspis-core/src/field.rs:1480` | u32 / 4 | `bytes[offset..offset + 4].try_into().ok()?` |
| `crates/aspis-core/src/field.rs:1482` | u32 / 4 | `bytes[offset + 4..offset + 8].try_into().ok()?` |
| `crates/aspis-core/src/field.rs:1693` | u32 / 4 | `bytes[offset..offset + 4].try_into().ok()?` |
| `crates/aspis-core/src/field.rs:1742` | u32 / 4 | `bytes[offset..offset + 4].try_into().ok()?` |
| `crates/aspis-core/src/field.rs:1756` | u32 / 4 | `bytes[offset..offset + 4].try_into().ok()?` |
| `crates/aspis-core/src/field.rs:1800` | u32 / 4 | `bytes[offset..offset + 4].try_into().ok()?` |
| `crates/aspis-core/src/field.rs:1847` | u32 / 4 | `bytes[offset..offset + 4].try_into().ok()?` |
| `crates/aspis-core/src/field.rs:1863` | u32 / 4 | `bytes[offset..offset + 4].try_into().ok()?` |
| `crates/aspis-core/src/field.rs:1909` | u32 / 4 | `bytes[offset..offset + 4].try_into().unwrap()` |
| `crates/aspis-core/src/field.rs:1922` | u32 / 4 | `bytes[offset..offset + 4].try_into().unwrap()` |
| `crates/aspis-core/src/field.rs:1973` | u32 / 4 | `bytes[offset..offset + 4].try_into().unwrap()` |
| `crates/aspis-core/src/field.rs:1992` | u32 / 4 | `bytes[offset..offset + 4].try_into().unwrap()` |
| `crates/aspis-core/src/proof.rs:57` | u32 / 4 | `*b"ASP0"` |
| `crates/aspis-core/src/proof.rs:124` | u32 / 4 | `bytes[0..4].try_into().unwrap()` |
| `crates/aspis-core/src/proof.rs:147` | u16 / 2 | `bytes[8..10].try_into().unwrap()` |
| `crates/aspis-core/src/proof.rs:355` | u16 / 2 | `proof.get(opening_start..count_end)?.try_into().ok()?,` |
| `crates/aspis-core/src/proof.rs:379` | u16 / 2 | `proof.get(count_start..c1_start)?.try_into().ok()?,` |
| `crates/aspis-core/src/proof.rs:425` | u16 / 2 | `self.take(2)?.try_into().unwrap()` |
| `crates/aspis-core/src/proof.rs:429` | u32 / 4 | `self.take(4)?.try_into().unwrap()` |
| `crates/aspis-core/src/proof.rs:433` | u64 / 8 | `self.take(8)?.try_into().unwrap()` |
| `crates/aspis-core/src/r0/wire.rs:85` | u32 / 4 | `[header[1], header[2], header[3], header[4]]` |
| `crates/aspis-core/src/r0_transcript.rs:92` | u32 / 4 | `[block[j], block[j + 1], block[j + 2], block[j + 3]]` |
| `crates/aspis-core/src/state_only_masked_switch.rs:156` | u16 / 2 | `self.take(2)?.try_into().unwrap()` |
| `crates/aspis-core/src/state_only_masked_switch.rs:160` | u32 / 4 | `self.take(4)?.try_into().unwrap()` |
| `crates/aspis-core/src/state_only_masked_switch.rs:164` | u64 / 8 | `self.take(8)?.try_into().unwrap()` |
| `crates/aspis-core/src/state_only_prefix.rs:375` | u64 / 8 | `bytes[STATE_ONLY_PREFIX_OFFSETS.nonce_start ..STATE_ONLY_PREFIX_OFFSETS.nonce_start + CANDIDATE_NONCE_LEN] .try_into() .unwrap(),` |
| `crates/aspis-core/src/state_only_prefix.rs:384` | u64 / 8 | `bytes[start..start + 8].try_into().unwrap()` |
| `crates/aspis-core/src/state_only_prefix.rs:386` | u64 / 8 | `bytes[STATE_ONLY_PREFIX_OFFSETS.batch_nonce_start ..STATE_ONLY_PREFIX_OFFSETS.batch_nonce_start + 8] .try_into() .unwrap(),` |
| `crates/aspis-core/src/state_only_prefix.rs:454` | u64 / 8 | `bytes[source_nonce_start..source_nonce_start + CANDIDATE_NONCE_LEN] .try_into() .unwrap(),` |
| `crates/aspis-core/src/state_only_prefix.rs:1666` | u32 / 4 | `record[1..5].try_into().unwrap()` |
| `crates/aspis-core/src/state_only_private_openings.rs:118` | u16 / 2 | `self.take(2)?.try_into().unwrap()` |
| `crates/aspis-core/src/state_only_private_openings.rs:122` | u32 / 4 | `self.take(4)?.try_into().unwrap()` |
| `crates/aspis-core/src/state_only_relation.rs:72` | u32 / 4 | `bytes[offset..offset + 4].try_into().unwrap()` |
| `crates/aspis-core/src/statement_hiding.rs:614` | u32 / 4 | `chunk.try_into().unwrap()` |
| `crates/aspis-core/src/statement_hiding.rs:844` | u32 / 4 | `digest[..4].try_into().unwrap()` |
| `crates/aspis-core/src/statement_hiding.rs:857` | u32 / 4 | `digest[..4].try_into().unwrap()` |
| `crates/aspis-core/src/transcript.rs:420` | u32 / 4 | `block[word_index * 4..word_index * 4 + 4] .try_into() .unwrap(),` |
| `crates/aspis-core/src/transcript.rs:529` | u32 / 4 | `word.try_into().unwrap()` |
| `crates/aspis-core/src/transcript.rs:575` | u32 / 4 | `word.try_into().unwrap()` |
| `crates/aspis-core/src/v6_onefold.rs:367` | u64 / 8 | `chunk[offset..offset + 8].try_into().unwrap()` |
| `crates/aspis-core/src/v6_onefold.rs:376` | u32 / 4 | `chunk[27..31].try_into().unwrap()` |
| `crates/aspis-core/src/v6_transcript.rs:486` | u64 / 8 | `work_nonces[offset..offset + 8].try_into().unwrap()` |
| `crates/aspis-r1-cost-probe/src/candidate.rs:108` | u64 / 8 | `[w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]]` |
| `crates/aspis-r1-cost-probe/src/candidate.rs:275` | u64 / 8 | `w.try_into().unwrap()` |
| `crates/aspis-r1-cost-probe/src/candidate.rs:323` | u64 / 8 | `w.try_into().unwrap()` |
| `crates/aspis-r1-cost-probe/src/candidate.rs:355` | u64 / 8 | `w.try_into().unwrap()` |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:205` | u32 / 4 | `q[s * 120 + at..s * 120 + at + 4].try_into().unwrap()` |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:242` | u32 / 4 | `[q[o], q[o + 1], q[o + 2], q[o + 3]]` |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:437` | u32 / 4 | `[q[o], q[o + 1], q[o + 2], q[o + 3]]` |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:517` | u32 / 4 | `[q[o], q[o + 1], q[o + 2], q[o + 3]]` |
| `crates/aspis-r1-cost-probe/src/one_tx.rs:1155` | u32 / 4 | `q[s * 120 + 4 * lane..s * 120 + 4 * lane + 4].try_into().unwrap()` |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:80` | u64 / 8 | `[bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23]]` |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:81` | u64 / 8 | `[bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31]]` |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:149` | u32 / 4 | `[record[1], record[2], record[3], record[4]]` |
| `crates/aspis-r1-cost-probe/src/r1_wire.rs:208` | u32 / 4 | `[part[at], part[at + 1], part[at + 2], part[at + 3]]` |
| `crates/aspis-r1-cost-probe/src/sampler.rs:26` | u32 / 4 | `[ block[start], block[start + 1], block[start + 2], block[start + 3], ]` |
| `crates/aspis-r1-cost-probe/src/sampler.rs:72` | u32 / 4 | `[ block[start], block[start + 1], block[start + 2], block[start + 3], ]` |
| `crates/aspis-r1-cost-probe/src/semantic_wire.rs:61` | u32 / 4 | `record[1..5].try_into().unwrap()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:474` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:475` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:476` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:477` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:478` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:479` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:480` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:481` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:482` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:483` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:484` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:485` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:486` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:487` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:488` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:489` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:490` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:491` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:492` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:493` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:494` | u32 / 4 | `r.raw()` |
| `crates/aspis-r1-cost-probe/src/verifier.rs:495` | u32 / 4 | `r.raw()` |

## Exclusion audit

Excluded test/prover/host-only matches were identified from their enclosing
`cfg` item/module or host/prover module declaration, not from a decoder name.
Proof-only `r1_wire::fields20` (:916,:934) and `fields29` (:977) are guarded
by `cfg(any(kani,aeneas_ref))`; they are not on-chain paths.
`r0/onchain_unhoisted.rs:62` is guarded at r0/mod.rs:17 by
`all(feature="r0-hoist-reference", not(target_os="solana"))`.
`r0/onchain_re3.rs:83` is not declared by the pinned r0/mod.rs.

No general caller-width theorem or pinned-entrypoint reachability theorem is
claimed. The parser lane must prove the producer facts used in the No rows.
