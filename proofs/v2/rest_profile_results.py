"""Extract complete full-transaction CU profile from rest-evidence/rest-profile.json."""
import csv
import json
import re
from pathlib import Path

ROOT = Path(__file__).parent
RAW = ROOT / 'rest-evidence' / 'rest-profile.json'
OUT = ROOT / 'rest-profile.csv'

data = json.loads(RAW.read_text())
row = data['rows'][0]
tx_cu = int(row['transaction_cu'])
limit = int(row['signed_cu_limit'])
assert limit == 2_000_000

marks: list[tuple[int, int]] = []
last = None
for line in row['logs']:
    if '0x50524f46' in line:
        last = int(line.split(', ')[1], 16)
    elif 'units remaining' in line and last is not None:
        rem = int(re.search(r'(\d+) units', line).group(1))
        marks.append((last, rem))
        last = None

assert len(marks) == 81, len(marks)
assert marks[0][0] == 1 and marks[1][0] == 2
overhead = marks[0][1] - marks[1][1]
assert overhead == 210, overhead

# Map each sequential transition (prev_id, next_id) -> list of net CU deltas.
# Entry M1 pays one overhead before its remaining counter is logged, so Pool pre-CPI = limit - rem(M1) - overhead.
pool_pre = limit - marks[0][1] - overhead
end_rem = limit - tx_cu
pool_post = marks[-1][1] - end_rem

by_pair: dict[tuple[int, int], list[int]] = {}
for (k0, r0), (k1, r1) in zip(marks, marks[1:]):
    by_pair.setdefault((k0, k1), []).append(r0 - r1 - overhead)


def take(a: int, b: int) -> int:
    vals = by_pair.pop((a, b))
    assert len(vals) == 1, ((a, b), vals)
    return vals[0]


def take_all(a: int, b: int) -> int:
    vals = by_pair.pop((a, b))
    return sum(vals)


# Special: 10 Horner rounds (44->45 x10) and rows 15..24 transcript/parse (43->44 + 45->44 x9 + 45->46)
horner_10 = take_all(44, 45)
rows_15_24_tx = take(43, 44) + take_all(45, 44) + take(45, 46)

# Group tiny call-boundary transitions explicitly so nothing is hidden
entry_glue = take(1, 2) + take(2, 10) + take(12, 13) + take(18, 30) + take(32, 33) + take(34, 40)
verify_glue = take(49, 50) + take(55, 60) + take(66, 70) + take(77, 80) + take(84, 85) + take(85, 19) + take(20, 3)

sections = [
    # Pool & adapter (before verify_hooked)
    ('Pool pre-CPI and CPI invocation', 'start->1', pool_pre, 'remainder', 'field-independent', 'Aspis pool program before CPI into verifier'),
    ('Proof account snapshot copy (103 KB)', '10->11', take(10, 11), 'remainder', 'field-independent', 'OwnedAccount snapshot to_vec on accounts[0]'),
    ('Other 6 account snapshots and Clock::get', '11->12', take(11, 12), 'remainder', 'field-independent', 'Master, checkpoint, lane, registry, entry, checkpoint tail'),
    ('ASQ8 request decode and output lane', '13->14', take(13, 14), 'remainder', 'field-independent', 'decode_pool_v1_pair_forest_terminal_request_v1'),
    ('ASQ8 account authentication and PDAs', '14->15', take(14, 15), 'remainder', 'field-independent', 'Account checks, registry/policy, PDA derivations'),
    ('Proof buffer header and afterstate scan', '15->16', take(15, 16), 'remainder', 'field-independent', 'scan_proof_buffer decode + re-encode canonical check'),
    ('Statement reconstruction and 1st validation', '16->17', take(16, 17), 'remainder', 'field-independent', 'reconstruct_asq8_statement + validate_statement'),
    ('Redundant 2nd statement validation', '17->18', take(17, 18), 'remainder', 'field-independent', 'Duplicate validate_pool_v1_pair_forest_terminal_statement_v1'),
    # verify_hooked: parsing & compact expansion
    ('Packed proof header check', '30->31', take(30, 31), 'remainder', 'field-independent', 'parse_packed_shape'),
    ('Canonical limb word scan', '31->32', take(31, 32), 'remainder', 'partially-field-dependent', 'canonical_scan_words across y1, rounds, openings (shrinks slightly in F)'),
    ('Compact semantic/y1 heap expansion', '33->34', take(33, 34), 'remainder', 'field-independent', 'Allocates 14.8 KB and copies rows 0..25 verbatim to expand row 26 and y1'),
    # point_verify::read_state
    ('Public statement re-encoding', '40->41', take(40, 41), 'remainder', 'field-independent', 'public.public_bytes() inside point_verify::read_state'),
    ('Initial statement and root SHA-256', '41->42', take(41, 42), 'remainder', 'field-independent', 'Single sol_sha256 over domain, public_bytes, root0'),
    ('Semantic transcript rows 0..14', '42->43', take(42, 43), 'remainder', 'field-independent', '45 SHA-256 calls, parse_record, 15 ordinary_sample'),
    ('Semantic transcript rows 15..24 (excl. Horner)', '43->46*', rows_15_24_tx, 'remainder', 'partially-field-dependent', '30 SHA-256 calls (901 B/row), validate_record_fields, 10 ordinary_sample; fewer bytes in F'),
    ('Ten Horner rounds and decoding', '44->45 (x10)', horner_10, 'measured-7', 'field-dependent', 'Measured in OPENING2 (96,160 CU) and QUINTIC (72,495 CU in F)'),
    ('Row 25 terminal claims decode (116 E)', '46->47', take(46, 47), 'remainder', 'field-dependent', '116 E::from_le_bytes + Vec::push; 112 F elements in native F'),
    ('Terminal entry setup (before Selectors)', '47->100', take(47, 100), 'remainder', 'field-dependent', 'terminal_point argument setup and unpacking'),
    # The five terminal_point brackets
    ('Selector table', '100->101', take(100, 101), 'measured-7', 'field-dependent', 'Measured in OPENING2 (44,740 CU) and QUINTIC (18,752 CU in F)'),
    ('Poseidon terminal (width 16)', '101->102', take(101, 102), 'measured-7', 'field-dependent', 'Measured in OPENING2 (133,299 CU) and QUINTIC (57,021 CU in F)'),
    ('Packed payment constraints', '102->103', take(102, 103), 'measured-7', 'field-dependent', 'Measured in OPENING2 (172,245 CU) and QUINTIC (72,633 CU in F)'),
    ('Two copy checks', '103->104', take(103, 104), 'measured-7', 'field-dependent', 'Measured in OPENING2 (254,274 CU) and QUINTIC (122,970 CU in F 1-copy)'),
    ('Constraint combination', '104->105', take(104, 105), 'measured-7', 'field-dependent', 'Measured in OPENING2 (19,088 CU) and QUINTIC (6,516 CU in F 1-theta)'),
    # Terminal finish
    ('Terminal equality product and mu weighting', '105->48', take(105, 48), 'remainder', 'field-dependent', 'Measured in F in QUINTIC as terminal_finish_f (6,011 CU)'),
    ('Mask combine and terminal equality check', '48->49', take(48, 49), 'remainder', 'field-dependent', 'values[115] + v*values[114] and running == mask + eta*terminal'),
    # Prepared::from_point
    ('OOD transcript and K circle_sample (2 draws)', '50->51', take(50, 51), 'remainder', 'field-dependent', 'Rows 25-26 SHA-256 (6 calls) + 2 K circle inversions; F-OOD replaces this'),
    ('Opening transcript (gamma..rho, 17 queries)', '51->52', take(51, 52), 'remainder', 'field-independent', 'Transcript::new, gamma, kappa, alpha0, alpha1, 8-block queries, rho'),
    ('Column batch powers gamma^0..28', '52->53', take(52, 53), 'remainder', 'field-dependent', '27 E::mul; shrinks ~2.4x in F (35 F::mul at width-24)'),
    ('Terminal claim batching parts[1..4] (116 E*E)', '53->54', take(53, 54), 'remainder', 'field-dependent', '116 naive E::mul + E::add (no DenseDot); huge saving in E and F'),
    ('OOD endpoint batching parts[5..6] + horner_claim', '54->55', take(54, 55), 'remainder', 'field-dependent', '58 E*K muls + 6 E::mul; becomes F::DenseDot + F Horner in F'),
    # Opening geometry, batching, folds
    ('Query geometry and inverse hint checks', '60->61', take(60, 61), 'remainder', 'field-independent', 'checked_geometry over 17 queries (M31 fibre points and 5 inverse checks)'),
    ('Opening batching weights (wide_batch)', '61->62', take(61, 62), 'measured-opening', 'field-independent', 'Measured in OPENING2 (3,728 CU); 5-limb (K, M) powers'),
    ('Query fold projections (projected)', '62->63', take(62, 63), 'measured-opening', 'partially-field-dependent', 'Part of 271,443 CU opening folds'),
    ('First-fold base/extension aggregation (joint_base)', '63->64', take(63, 64), 'measured-opening', 'field-dependent', 'Part of 271,443 CU opening folds; scales with column count and F width'),
    ('Second-fold line sums and cubic', '64->65', take(64, 65), 'measured-opening', 'field-dependent', 'Part of 271,443 CU opening folds; 85 E*K + 85 E*M + 3 E::mul'),
    # Relation rounds & final sumcheck
    ('Two opening fold relation rounds', '65->66', take(65, 66), 'remainder', 'field-dependent', 'relation_view + 2 x finish_relation_round (12 E::mul)'),
    ('Final sumcheck claim batch challenge lambda', '70->71', take(70, 71), 'remainder', 'field-independent', 'Transcript::resume + t.scalar(ROW_CLAIMS)'),
    ('Final six quadratic sumcheck rounds', '71->72', take(71, 72), 'remainder', 'field-dependent', '18 SHA-256 calls + 12 E::mul + 12 E::from_le_bytes'),
    ('Final equality tables eq[0..64] and digits', '72->73', take(72, 73), 'remainder', 'field-dependent', '63 E::mul + 60 E::sub; shrinks ~2.4x in F'),
    ('Final message evaluation final_message_at', '73->74', take(73, 74), 'remainder', 'field-dependent', '64 EbyEDot terms (~633 CU each); huge saving via DenseDot and F'),
    ('Final opening weights (PointWeights)', '74->75', take(74, 75), 'measured-7', 'field-dependent', 'Measured in OPENING2 (144,672 CU) and QUINTIC (66,939 CU in F)'),
    ('Query weight MLE (query_weight_mle_pairs)', '75->76', take(75, 76), 'remainder', 'field-dependent', '17 x 3 pair factors + 34 E::mul + 17 EbyEDot (on 5-limb w[i]!)'),
    ('Final sumcheck residual check', '76->77', take(76, 77), 'remainder', 'field-dependent', 'w_at + q_at*lambda and f_at*combined == current (2 E::mul)'),
    # Merkle authentication
    ('Merkle key sorting (merged_keys)', '80->81', take(80, 81), 'measured-merkle', 'field-independent', 'Part of 123,930 CU Merkle/SHA'),
    ('Merkle tree 0 (C1 leaves + 8-ary oct_parents)', '81->82', take(81, 82), 'measured-merkle', 'field-independent', 'Part of 123,930 CU Merkle/SHA; C1 leaf size grows at width-24'),
    ('Merkle tree 1 (C2 leaves + 8-ary oct_parents)', '82->83', take(82, 83), 'measured-merkle', 'field-independent', 'Part of 123,930 CU Merkle/SHA'),
    ('Merkle tree 2 (folded leaves + 8-ary oct_parents)', '83->84', take(83, 84), 'measured-merkle', 'partially-field-dependent', 'Part of 123,930 CU Merkle/SHA; folded leaves shrink from 128 B to 80 B in F'),
    # Return data & settlement
    ('Return result validation and encoding (emit_result)', '19->20', take(19, 20), 'remainder', 'field-independent', 'validate_result_against_statement + encode 792-byte ASR8'),
    ('Solana set_return_data_v1 syscall', '3->4', take(3, 4), 'remainder', 'field-independent', 'CPI return data write'),
    ('Pool post-CPI settlement and SPL transfers', '4->exit', pool_post, 'remainder', 'field-independent', 'Nullifier marker, lane update, SPL token transfers'),
    ('Call-boundary glue (adapter/entry)', 'glue-entry', entry_glue, 'remainder', 'field-independent', 'Sum of 6 call-boundary transitions'),
    ('Call-boundary glue (verifier internal)', 'glue-verify', verify_glue, 'remainder', 'field-independent', 'Sum of 7 internal return transitions'),
]

assert not by_pair, f'Unaccounted transitions: {by_pair}'

with OUT.open('w', newline='') as f:
    w = csv.writer(f, lineterminator='\n')
    w.writerow(['section', 'markers', 'net_cu', 'group', 'field_dependence', 'notes'])
    for s in sections:
        w.writerow(s)

by_group: dict[str, int] = {}
by_fdep: dict[str, int] = {}
rem_by_fdep: dict[str, int] = {}
for name, _, cu, grp, fdep, _ in sections:
    by_group[grp] = by_group.get(grp, 0) + cu
    by_fdep[fdep] = by_fdep.get(fdep, 0) + cu
    if grp == 'remainder':
        rem_by_fdep[fdep] = rem_by_fdep.get(fdep, 0) + cu

total = sum(s[2] for s in sections)
print(f'Wrote {len(sections)} rows to {OUT}')
print(f'Total profiled net CU:     {total:9,d} (uninstrumented: 1,712,102, diff: {total - 1712102:+d})')
print('By group:')
for k, v in by_group.items():
    print(f'  {k:20s}: {v:9,d}')
print('Remainder (448,523 CU in OPENING2) split by field dependence:')
for k, v in rem_by_fdep.items():
    print(f'  {k:26s}: {v:9,d}')
print('All sections split by field dependence:')
for k, v in by_fdep.items():
    print(f'  {k:26s}: {v:9,d}')