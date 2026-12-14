"""Parse Task 3 SBF v3 quintic benchmark log into rest-quint-sections.csv and summary table."""
import csv
import re
import statistics
from pathlib import Path

ROOT = Path(__file__).parent
LOG = ROOT / 'rest-evidence' / 'rest-quint-run.log'
OUT = ROOT / 'rest-quint-sections.csv'

txt = LOG.read_text()
blocks = re.split(r'(?=^MODE \d+ SEED \d+ CU \d+)', txt, flags=re.M)
by_mode: dict[int, list[tuple[int, int, dict[int, int]]]] = {}
for b in blocks:
    m = re.match(r'^MODE (\d+) SEED (\d+) CU (\d+)', b)
    if not m:
        continue
    mode, seed = int(m.group(1)), int(m.group(2))
    marks = []
    last = None
    for line in b.splitlines():
        if '0x5155494e' in line:
            last = int(line.split(', ')[1], 16)
        elif 'units remaining' in line and last is not None:
            rem = int(re.search(r'(\d+) units', line).group(1))
            marks.append((last, rem))
            last = None
    d = dict(marks)
    oh = d[1] - d[2]
    assert oh == 210, (mode, seed, oh)
    by_mode.setdefault(mode, []).append((seed, oh, d))

specs = [
    (0, 'inv_f_per_op', 'Itoh-Tsujii inversion in F (per op, 128 iters)', 10, 11, 128),
    (0, 'ood_pair_f16', 'Two-draw F OOD sampler (width-16: 2245 B + 565 B)', 12, 13, 1),
    (0, 'ood_pair_f24', 'Two-draw F OOD sampler (width-24: 2885 B + 725 B)', 14, 15, 1),
    (1, 'row25_decode_f16', 'Row 25 decode (112 F elements, width-16)', 20, 21, 1),
    (1, 'row25_decode_f24', 'Row 25 decode (144 F elements, width-24)', 21, 22, 1),
    (1, 'powers_gamma_f16', 'Column batch powers gamma^0..27 (28 cols)', 22, 23, 1),
    (1, 'powers_gamma_f24', 'Column batch powers gamma^0..35 (36 cols)', 23, 24, 1),
    (1, 'batch_parts_f16', 'Claim batching parts[1..6] + Horner (28 cols, F OOD)', 240, 25, 1),
    (1, 'batch_parts_f24', 'Claim batching parts[1..6] + Horner (36 cols, F OOD)', 25, 26, 1),
    (1, 'relation_rounds_f', 'Two opening fold relation rounds in F', 260, 27, 1),
    (1, 'final_rounds_f', 'Final six quadratic sumcheck rounds in F (incl. 18 SHA)', 270, 28, 1),
    (1, 'equality_tables_f', 'Final equality tables eq[0..64] and digits in F', 28, 29, 1),
    (1, 'final_message_at_f', 'Final message evaluation (64 F::DenseDot)', 290, 30, 1),
    (1, 'query_weight_mle_pairs_f', 'Query weight MLE (17 queries, full F rho^i)', 300, 31, 1),
    (1, 'final_check_f', 'Final residual combination and check in F', 31, 32, 1),
    (2, 'wide_batch_f', 'Opening batching weights (row 65 SHA + rho^0..16 in F)', 40, 41, 1),
    (2, 'projected_f', 'Query fold projections (17 queries in F)', 410, 42, 1),
    (2, 'joint_base_f26', 'First-fold aggregation joint_base_f (26 base + 2 F = 28 cols)', 420, 43, 1),
    (2, 'joint_base_f34', 'First-fold aggregation joint_base_f (34 base + 2 F = 36 cols)', 43, 44, 1),
    (2, 'joint_base_f38', 'First-fold aggregation joint_base_f (38 base + 2 F = 40 cols)', 44, 45, 1),
    (2, 'line_sums_and_cubic_f', 'Second-fold line sums and cubic in F (17 queries)', 450, 46, 1),
    (3, 'copy_one_f16_ctrl', 'Single copy check control in F (width-16, d=8)', 50, 51, 1),
    (3, 'copy_patterns_w16_f', 'Copy pattern_values_w16_f (4 x 8-limb windows)', 51, 52, 1),
    (3, 'copy_patterns_w24_f', 'Copy pattern_values_w24_f (4 x 10-limb windows)', 52, 53, 1),
    (4, 'payment_f16_ctrl', 'Packed payment constraints control in F (width-16, d=8)', 60, 61, 1),
    (4, 'payment_w24_extra_f', 'Width-24 payment constraint delta (w=24, r=14, d=10)', 610, 62, 1),
    (4, 'combine_28_f', 'Constraint combination Horner (28 constraints, width-16)', 620, 63, 1),
    (4, 'combine_35_f', 'Constraint combination Horner (35 constraints, width-24)', 63, 64, 1),
    (5, 'leaves_e16', 'Leaf hashing 17 queries x 3 trees (E width-16: 480+128+128 B)', 70, 71, 1),
    (5, 'leaves_f16', 'Leaf hashing 17 queries x 3 trees (F width-16: 496+80+80 B)', 71, 72, 1),
    (5, 'leaves_f24', 'Leaf hashing 17 queries x 3 trees (F width-24: 624+80+80 B)', 72, 73, 1),
    (5, 'leaves_f24_4aux', 'Leaf hashing 17 queries x 3 trees (F w24+4aux: 688+80+80 B)', 73, 74, 1),
    (5, 'scan_e16', 'Canonical word scan (E width-16: 15,504 B)', 740, 75, 1),
    (5, 'scan_f16', 'Canonical word scan (F width-16: 11,920 B)', 75, 76, 1),
    (5, 'scan_f24', 'Canonical word scan (F width-24: 14,224 B)', 76, 77, 1),
]

rows = []
for mode, key, label, a, b, div in specs:
    vals = [(d[a] - d[b] - oh) / div for _, oh, d in by_mode[mode]]
    med = statistics.median(vals)
    rows.append((
        mode,
        key,
        label,
        f'{med:.2f}' if div > 1 else str(int(med)),
        f'{vals[0]:.2f}' if div > 1 else str(int(vals[0])),
        f'{vals[1]:.2f}' if div > 1 else str(int(vals[1])),
        f'{vals[2]:.2f}' if div > 1 else str(int(vals[2])),
    ))

with OUT.open('w', newline='') as f:
    w = csv.writer(f, lineterminator='\n')
    w.writerow(['mode', 'key', 'section', 'median_cu', 'seed17_cu', 'seed23_cu', 'seed31_cu'])
    w.writerows(rows)

print(f'Wrote {len(rows)} rows to {OUT}')
