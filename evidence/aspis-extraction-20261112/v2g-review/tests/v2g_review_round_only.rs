//! V2G review (lane V2G, 15 November 2026), test only, compiled into the round tree (568e34ed9c3) alone: the new
//! method does not exist in the base. (1) On every tree the shared crate's validation accepts, at counts over the
//! whole range, the new method and `append_one_with_empty_roots` (the base's call) return the same value.
//! (2) What the new method does when its precondition fails (a tree no validating decoder accepted), recorded for
//! the README; the deposit cannot reach these inputs.

use super::*;
use std::{format, string::String, vec::Vec};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn digest(&mut self) -> Digest {
        core::array::from_fn(|_| M31((self.next() % u64::from(aspis_core::field::P)) as u32))
    }
}

const CAP: u64 = POOL_V1_PAIR_CAPACITY;
const E: &[Digest; POOL_V1_PAIR_TREE_DEPTH + 1] = &POOL_V1_PAIR_EMPTY_ROOTS;

fn reference_root(n: u64, frontier: &[Digest; POOL_V1_PAIR_TREE_DEPTH]) -> Digest {
    let mut node = E[0];
    for level in 0..POOL_V1_PAIR_TREE_DEPTH {
        node = if (n >> level) & 1 == 0 { pool_v1_tree_parent(&node, &E[level]) } else { pool_v1_tree_parent(&frontier[level], &node) };
    }
    node
}

fn valid_tree(n: u64, rng: &mut Rng) -> IncrementalMerkleTreeV1 {
    let mut frontier: [Digest; POOL_V1_PAIR_TREE_DEPTH] = core::array::from_fn(|level| E[level]);
    if n >= CAP {
        return IncrementalMerkleTreeV1 { next_leaf_index: n, root: rng.digest(), frontier };
    }
    for (level, slot) in frontier.iter_mut().enumerate() {
        if (n >> level) & 1 == 1 {
            *slot = rng.digest();
        }
    }
    IncrementalMerkleTreeV1 { next_leaf_index: n, root: reference_root(n, &frontier), frontier }
}

#[test]
fn v2g_new_method_equals_base_call_on_validated_trees() {
    let mut rng = Rng(0x0013_5791_3579_2468);
    let mut compared = 0;
    let mut full = 0;
    for case in 0..40_000u32 {
        let n = match case % 5 {
            0 => rng.next() % (CAP + 1),
            1 => CAP - 1 - (rng.next() % 8),
            2 => rng.next() % 600,
            3 => (1u64 << (rng.next() % 21)).saturating_sub(rng.next() % 3).min(CAP),
            _ => CAP,
        };
        let tree = valid_tree(n, &mut rng);
        assert_eq!(tree.validate_with_empty_roots(E), Ok(()));
        let leaf = rng.digest();
        let base = tree.append_one_with_empty_roots(leaf, E);
        let round = tree.append_one_to_validated_with_empty_roots(leaf, E);
        assert_eq!(base, round, "case {case} n {n}");
        if n == CAP {
            assert_eq!(round, Err(aspis_statement::pool_v1::PoolV1TreeError::TreeFull));
            full += 1;
        }
        compared += 1;
    }
    std::println!("v2g new method vs base call: {compared} validated trees equal ({full} full trees, TreeFull from both)");
}

/// Precondition failures (inputs the deposit cannot pass: the lane decoder rejects each before the append).
#[test]
fn v2g_new_method_on_unvalidated_trees_record() {
    let mut rng = Rng(0x0042_4242_4242_4242);
    let mut lines: Vec<String> = Vec::new();
    let mut cases: Vec<(String, IncrementalMerkleTreeV1)> = Vec::new();
    let t = valid_tree(5, &mut rng);
    let mut bad_root = t;
    bad_root.root = rng.digest();
    cases.push(("count 5, root inconsistent".into(), bad_root));
    let mut bad_inactive = t;
    bad_inactive.frontier[1] = rng.digest();
    cases.push(("count 5, inactive slot 1 not empty".into(), bad_inactive));
    for n in [CAP + 1, 1u64 << 21, 1u64 << 63, u64::MAX] {
        let mut over = valid_tree(CAP - 1, &mut rng);
        over.next_leaf_index = n;
        cases.push((format!("count {n} (> capacity), frontier of a CAP-1 tree"), over));
    }
    for (what, tree) in cases {
        let leaf = rng.digest();
        let base = tree.append_one_with_empty_roots(leaf, E);
        let round = std::panic::catch_unwind(|| tree.append_one_to_validated_with_empty_roots(leaf, E));
        let round_text = match &round {
            Ok(Ok((next, receipt))) => {
                let lane = PoolV1PairForestLaneStateV1 { bump: 1, master: [1; 32], lane_id: 0, tree: *next };
                let encoder = encode_pool_v1_pair_forest_lane_state_v1(&lane, E).map(|_| ()).map_err(|e| format!("{e:?}"));
                format!("Ok(next count {}, receipt leaf_index {}, root_sequence {}); the deposit's encoder (check D) on it: {encoder:?}", next.next_leaf_index, receipt.leaf_index, receipt.root_sequence)
            }
            Ok(Err(e)) => format!("Err({e:?})"),
            Err(_) => "PANIC".into(),
        };
        lines.push(format!("{what}: base call {:?} | new method {round_text}\n", base.map(|_| ())));
    }
    let profile = if cfg!(debug_assertions) { "debug (overflow checks on)" } else { "release (overflow checks off)" };
    std::println!("v2g precondition record, {profile}:\n{}", lines.concat());
    if let Ok(dir) = std::env::var("V2G_OUT") {
        let tag = if cfg!(debug_assertions) { "debug" } else { "release" };
        std::fs::write(format!("{dir}/unvalidated-{tag}.txt"), format!("{profile}\n{}", lines.concat())).unwrap();
    }
}
