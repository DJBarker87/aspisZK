#!/usr/bin/env python3
"""Parse quint-evidence/quint-bench.log and write reproducible CSV summaries."""
from collections import defaultdict
from pathlib import Path
import csv
import re
import statistics

HERE = Path(__file__).parent
EV = HERE / "quint-evidence"


def parse_log(path: Path):
    marks = defaultdict(lambda: defaultdict(dict))
    tx_cu = {}
    mode = seed = last_id = None
    for line in path.read_text().splitlines():
        m = re.match(r"MODE (\d+) SEED (\d+) CU (\d+)", line)
        if m:
            mode, seed = int(m.group(1)), int(m.group(2))
            tx_cu[(mode, seed)] = int(m.group(3))
            last_id = None
            continue
        m = re.search(r"0x5155494e, 0x([0-9a-f]+),", line)
        if m:
            last_id = int(m.group(1), 16)
            continue
        m = re.search(r"Program consumption: (\d+) units remaining", line)
        if m and last_id is not None:
            marks[(mode, seed)][last_id] = int(m.group(1))
            last_id = None
    return marks, tx_cu


def obs(marks, mode_id, a, b, div=1):
    vals = []
    for s in (17, 23, 31):
        d = marks[(mode_id, s)]
        empty = d[0] - d[1]
        vals.append((d[a] - d[b] - empty) / div)
    return statistics.median(vals), vals


def write_csv(path: Path, header, rows):
    with path.open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(header)
        w.writerows(rows)


def main():
    marks, _ = parse_log(EV / "quint-bench.log")

    # 1. Arithmetic microbenchmarks
    micro_rows = []
    for name, a, b in [
        ("F::mul", 10, 11),
        ("F::square_15mul", 12, 13),
        ("F::add", 14, 15),
        ("F::mul_m31", 16, 17),
        ("F::pack_base4", 18, 19),
        ("F::DenseDot_term", 20, 21),
        ("F::ScalarDot_term", 22, 23),
        ("E::mul_control", 24, 25),
        ("E::square_control", 26, 27),
    ]:
        med, vals = obs(marks, 0, a, b, 128)
        micro_rows.append([name, f"{med:.2f}", *[f"{v:.2f}" for v in vals]])
    write_csv(EV / "microbench.csv", ["operation", "median_cu", "seed17_cu", "seed23_cu", "seed31_cu"], micro_rows)

    # 2. Task 1 terminal sections
    o2 = {
        "selector_table": 44740,
        "poseidon_terminal_w16": 133299,
        "packed_payment": 172245,
        "copy_checks_two": 254274,
        "constraint_combination_two_pass": 19088,
        "final_opening_weights_2ood": 144672,
        "ten_horner_rounds_decode": 96160,
    }
    sec_specs = [
        ("selector_table", 1, 100, 101, 5, 300, 301),
        ("poseidon_terminal_w16", 1, 102, 103, 5, 302, 303),
        ("packed_payment", 1, 104, 105, 5, 304, 305),
        ("copy_checks_two", 1, 106, 107, 5, 306, 307),
        ("copy_check_one_native_F", 1, 108, 109, None, None, None),
        ("constraint_combination_two_pass", 1, 110, 111, 5, 308, 309),
        ("constraint_combination_one_pass_native_F", 1, 112, 113, None, None, None),
        ("final_opening_weights_2ood", 2, 114, 115, None, None, None),
        ("final_opening_weights_3ood", 2, 116, 117, None, None, None),
        ("ten_horner_rounds_decode", 2, 118, 119, None, None, None),
        ("terminal_finish_eq_mu_mask", 1, 120, 121, None, None, None),
    ]
    sec_rows = []
    sec_med = {}
    for name, md, a, b, emd, ea, eb in sec_specs:
        med, vals = obs(marks, md, a, b)
        sec_med[name] = int(round(med))
        ec = int(round(obs(marks, emd, ea, eb)[0])) if emd is not None else "NA"
        o2v = o2.get(name, "NA")
        sec_rows.append([name, int(round(med)), *[int(round(v)) for v in vals], ec, o2v])
    write_csv(
        EV / "sections.csv",
        ["section", "F_median_cu", "F_seed17", "F_seed23", "F_seed31", "E_control_median_cu", "E_OPENING2_cu"],
        sec_rows,
    )

    # 3. Task 2 Poseidon2 widening
    pos_specs = [
        ("F", "width16_baseline", 3, 200, 201),
        ("F", "width24_RF8_RP22", 3, 202, 203),
        ("F", "two_x_width16_shared_consts", 3, 204, 205),
        ("F", "two_x_width16_independent", 3, 206, 207),
        ("E", "width16_control", 4, 208, 209),
        ("E", "width24_RF8_RP22", 4, 210, 211),
        ("E", "two_x_width16_shared_consts", 4, 212, 213),
        ("E", "two_x_width16_independent", 4, 214, 215),
    ]
    pos_med = {}
    pos_rows = []
    for fld, name, md, a, b in pos_specs:
        med, vals = obs(marks, md, a, b)
        pos_med[(fld, name)] = int(round(med))
        base = pos_med[(fld, "width16_baseline" if fld == "F" else "width16_control")]
        delta = int(round(med)) - base
        pos_rows.append([fld, name, int(round(med)), delta, f"{med / base:.3f}", *[int(round(v)) for v in vals]])
    write_csv(
        EV / "poseidon-widening.csv",
        ["field", "variant", "median_cu", "delta_vs_w16_cu", "ratio_vs_w16", "seed17", "seed23", "seed31"],
        pos_rows,
    )

    # 4. Task 4 Totals table
    e_unchanged = 1712102 - sum(o2.values())  # 847624
    f_7_o2 = (
        sec_med["selector_table"]
        + sec_med["poseidon_terminal_w16"]
        + sec_med["packed_payment"]
        + sec_med["copy_checks_two"]
        + sec_med["constraint_combination_two_pass"]
        + sec_med["final_opening_weights_2ood"]
        + sec_med["ten_horner_rounds_decode"]
    )
    f_7_nat = (
        sec_med["selector_table"]
        + sec_med["poseidon_terminal_w16"]
        + sec_med["packed_payment"]
        + sec_med["copy_check_one_native_F"]
        + sec_med["constraint_combination_one_pass_native_F"]
        + sec_med["final_opening_weights_2ood"]
        + sec_med["ten_horner_rounds_decode"]
    )
    d_e24 = pos_med[("E", "width24_RF8_RP22")] - pos_med[("E", "width16_control")]
    d_f24 = pos_med[("F", "width24_RF8_RP22")] - pos_med[("F", "width16_baseline")]
    d_e2x16 = pos_med[("E", "two_x_width16_shared_consts")] - pos_med[("E", "width16_control")]
    d_f2x16 = pos_med[("F", "two_x_width16_shared_consts")] - pos_med[("F", "width16_baseline")]

    totals_rows = [
        ["unchanged_sections_opening_folds_merkle_settlement_parse", e_unchanged, e_unchanged, e_unchanged, "measured_OPENING2_E"],
        ["seven_terminal_and_horner_sections_w16", sum(o2.values()), f_7_o2, f_7_nat, "measured_OPENING2_E_and_quint_SBF"],
        ["ood_and_masking_repairs", 25323, 2000, 2000, "measured_E_REPAIR_md;F_PointWeights_included_above_plus_est_2k_6k_inversions"],
        ["poseidon_terminal_widening_w24_RF8_RP22", d_e24, d_f24, d_f24, "measured_SBF_diagnostic"],
        ["subtotal_measured_components_w24_low", e_unchanged + sum(o2.values()) + 25323 + d_e24, e_unchanged + f_7_o2 + d_f24, e_unchanged + f_7_nat + d_f24, "measured_components_only_excl_F_inversions_and_nonPoseidon_widening"],
        ["non_poseidon_w24_circuit_widening_low", 93000, 58000, 58000, "estimated_extra_cols_folds_copy_SHA_excl_2048row_overhead"],
        ["non_poseidon_w24_circuit_widening_high", 145000, 95000, 95000, "estimated_extra_cols_folds_copy_SHA_excl_2048row_overhead"],
        ["total_with_w24_widening_low", e_unchanged + sum(o2.values()) + 25323 + d_e24 + 93000, e_unchanged + f_7_o2 + 2000 + d_f24 + 58000, e_unchanged + f_7_nat + 2000 + d_f24 + 58000, "measured_plus_estimated"],
        ["total_with_w24_widening_high", e_unchanged + sum(o2.values()) + 25323 + d_e24 + 145000, e_unchanged + f_7_o2 + 6000 + d_f24 + 95000, e_unchanged + f_7_nat + 6000 + d_f24 + 95000, "measured_plus_estimated"],
        ["poseidon_terminal_widening_2x16_shared", d_e2x16, d_f2x16, d_f2x16, "measured_SBF_diagnostic"],
        ["subtotal_measured_components_2x16_shared", e_unchanged + sum(o2.values()) + 25323 + d_e2x16, e_unchanged + f_7_o2 + d_f2x16, e_unchanged + f_7_nat + d_f2x16, "measured_components_only"],
    ]
    write_csv(
        EV / "totals.csv",
        ["row", "E_cu", "F_opening2_shape_cu", "F_native_1copy_1theta_cu", "status"],
        totals_rows,
    )
    for r in totals_rows:
        print(f"{r[0]:58s} | E={r[1]:9d} | F_o2={r[2]:9d} | F_nat={r[3]:9d}")


if __name__ == "__main__":
    main()
