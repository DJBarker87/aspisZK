// The driver appends the four tables from the measured prover.
use aspis_statement::pool_v1::{
    pool_v1_pair_forest_copy_active_row_masks_v1, pool_v1_pair_forest_relation_free_mask_cell_v1,
    pool_v1_pair_forest_relation_free_mask_cells_v1,
};
use std::collections::BTreeSet;

fn main() {
    let flags = pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
    assert_eq!(flags, aspis_core::r0::opening::COPY_ACTIVE_ROW_MASKS);
    let inactive = |r: usize| flags[r / 16] & (1 << (r % 16)) == 0;
    assert!(inactive(0));
    let cells = pool_v1_pair_forest_relation_free_mask_cells_v1().unwrap();
    let mut trace = 0;
    for lane in 0..16 {
        let rows: Vec<_> = cells
            .iter()
            .filter(|c| c.column as usize == lane)
            .map(|c| c.row as usize)
            .collect();
        let eligible: Vec<_> = (0..1024)
            .filter(|&r| pool_v1_pair_forest_relation_free_mask_cell_v1(r, lane))
            .collect();
        assert_eq!(rows, eligible);
        assert_eq!(rows.iter().rev().find(|&&r| inactive(r)), Some(&1023));
        let count = rows.len() - 1;
        assert!((124..=258).contains(&count));
        trace += count;
    }
    println!("Trace: {trace} free cells, dependent row 1023 in all 16 lanes");
    let mut pad = BTreeSet::new();
    for r in PADDING {
        assert!((1..1024).contains(&r) && inactive(r as usize) && pad.insert(r));
    }
    println!("Padding: {} distinct inactive rows, excluding 0", pad.len());
    assert!(SEMANTIC.windows(2).all(|w| w[0] / 1024 <= w[1] / 1024));
    let mut used = BTreeSet::new();
    let mut lanes = BTreeSet::new();
    for code in SEMANTIC {
        let lane = (code / 1024) as usize;
        assert!(lane < EXTRA.len() && code % 1024 != 0);
        assert!(used.insert((lane, code % 1024)));
        lanes.insert(lane);
    }
    assert_eq!(lanes.len(), EXTRA.len());
    let mut balanced = 0;
    for (lane, tail) in EXTRA.iter().enumerate() {
        for &r in OWN[..112].iter().chain(tail) {
            assert!((1..1024).contains(&r) && used.insert((lane, r)));
            balanced += usize::from(inactive(r as usize));
        }
    }
    assert_eq!(used.len(), 1080 + 9 * 124);
    println!("Mask lanes 16–24: 1080 semantic and 1116 local coordinates, disjoint");
    println!(
        "Local rows: {balanced} inactive, {} active",
        1116 - balanced
    );
}
