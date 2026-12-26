// Host witness builder for a shared parent or two complete paths.
use aspis_statement::poseidon24::{derive_deposit_salt_24, derive_output_salts_24};
use std::collections::BTreeSet;

const ASSET: M31 = M31(3);

fn valid_balance(a: u32, b: u32, r: u32, c: u32, fee: u32) -> bool {
    if [a, b, r, c, fee].iter().any(|x| *x >= VALUE_LIMIT) || a == 0 || b == 0 || r == 0 {
        return false;
    }
    let d = c + fee;
    d < VALUE_LIMIT && a + b == r + d
}

fn links_ok(t: &Trace24, idx: u64) -> bool {
    let patterns = [(0,24), (0,10), (1,10), (10,10), (10,4), (0,6),
                    (0,1), (1,1), (2,1), (6,1), (10,1), (22,1)];
    let links = if t.state[0].len() == 1024 {
        include_str!("near.links")
    } else {
        include_str!("pay.links")
    };
    links.lines().all(|line| {
        let v: Vec<usize> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        let (p, n) = patterns[v[1]];
        let (c, m) = patterns[v[3]];
        let active = match v[4] {
            0 => true,
            3 => (idx >> v[5]) & 1 == 0,
            4 => (idx >> v[5]) & 1 == 1,
            _ => panic!("unexpected variant gate"),
        };
        n == m && (!active || (0..n).all(|j| t.state[p+j][v[0]] == t.state[c+j][v[2]]))
    })
}

struct Spend {
    trace: Trace24,
    markers: [Digest24; 2],
    outputs: [Digest24; 2],
    after: PairVerifiedAfterstate24,
}

fn build(wide: bool, inputs: [PairInputNoteWitness24; 2], root: Digest24, snapshot: PairLiveSnapshot24,
         recipient: Digest24, r: u32, c: u32, fee: u32) -> Result<Spend, ()> {
    let [a, b] = inputs;
    if a.nullifier_key != b.nullifier_key || a.input_lane >= 8 || b.input_lane >= 8
        || a.membership_index >= 1<<20 || b.membership_index >= 1<<20
        || (!wide && (a.input_lane != b.input_lane || a.membership_index >> 1 != b.membership_index >> 1))
        || !valid_balance(a.value, b.value, r, c, fee) {
        return Err(());
    }
    let mut t = Trace24::zero();
    let mut u = Trace24::zero();
    let (ra, na, _, state) = build_common_24(&mut t, &a, ASSET)?;
    let (rb, nb, _, _) = build_common_24(&mut u, &b, ASSET)?;
    if ra != root || rb != root || na == nb { return Err(()); }
    let owner = derive_owner_key_24(&a.nullifier_key);
    let mut absorb = [M31::ZERO; POSEIDON24_RATE];
    absorb[0] = DOMAIN_CHANGE_SALT;
    let change = extract_packed_salt_24(&write_permutation_24(&mut t, 29, state, absorb));
    absorb[0] = DOMAIN_RECIPIENT_SALT;
    let payee = extract_packed_salt_24(&write_permutation_24(&mut t, 32, state, absorb));
    let rc = write_sponge_24(&mut t, 27, DOMAIN_NOTE, &note_input_24(&recipient, &payee, r, ASSET));
    let cc = write_sponge_24(&mut t, 30, DOMAIN_NOTE, &note_input_24(&owner, &change, c, ASSET));
    let leaf = write_pair_leaf_24(&mut t, 33, rc, cc, true);
    let after = build_late_append_24(&mut t, snapshot, leaf)?;

    // Retain the pinned partial and its 30 bits. Range-check the two addends separately.
    let sum = a.value + b.value;
    write_value_aux_24(&mut t, [sum, r, c]);
    for (target, value) in [(&mut t,a.value),(&mut u,b.value)] {
        let row = 1008;
        for bit in 0..30 {
            let k = [row, row+1, row^12][bit/10];
            target.state[bit%10][k] = M31((value >> bit) & 1);
        }
        target.state[10][row] = M31(value);
    }
    for (j,v) in [a.value,b.value,sum].into_iter().enumerate() { u.state[j][1014] = M31(v); }
    write_input_occupancy_24(&mut t, a.pair_leaf.second_occupied, a.selected_second);
    write_input_occupancy_24(&mut u, b.pair_leaf.second_occupied, b.selected_second);
    if wide {
        let mut full = Trace24::zero();
        for col in full.state.iter_mut().chain(&mut full.aux) { col.resize(2048,M31::ZERO); }
        for (source, map) in [(&t,MAP_A),(&u,MAP_B)] {
            for &(src,dst) in map {
                for (x,y) in full.state.iter_mut().chain(&mut full.aux).zip(source.state.iter().chain(&source.aux)) {
                    x[16*dst..16*dst+16].copy_from_slice(&y[16*src..16*src+16]);
                }
            }
        }
        t = full;
    } else {
    // Relocate auxiliary rows before reusing blocks 57 to 61.
    for col in &mut t.state {
        let saved = col[912..1008].to_vec();
        col[912..1008].fill(M31::ZERO);
        for level in 0..24 {
            let dst = 16*level + 13;
            col[dst..dst+2].copy_from_slice(&saved[4*level+1..4*level+3]);
        }
    }
    for (src, dst) in [(1,3),(2,57),(25,58),(26,59),(4,60),(5,61)] {
        for (x,y) in t.state.iter_mut().chain(&mut t.aux).zip(u.state.iter().chain(&u.aux)) {
            x[16*dst..16*dst+13].copy_from_slice(&y[16*src..16*src+13]);
        }
    }
    for level in 0..2 {
        let dst = 16*(level+24)+13;
        let src = path_base_row_24(level);
        for (x,y) in t.state.iter_mut().zip(&u.state) {
            x[dst..dst+2].copy_from_slice(&y[src..src+2]);
        }
    }
        for (x,y) in t.state.iter_mut().zip(&u.state) { x[992..1008].copy_from_slice(&y[1008..1024]); }
    }
    if !links_ok(&t, snapshot.next_pair_index) { return Err(()); }
    Ok(Spend { trace:t, markers:[na,nb], outputs:[rc,cc], after })
}

fn record(markers: [Digest24;2], spent: &mut BTreeSet<[u32;10]>) -> Result<(),()> {
    let [a,b] = markers.map(|d| d.map(|x| x.0));
    if a == b || spent.contains(&a) || spent.contains(&b) { return Err(()); }
    spent.extend([a,b]);
    Ok(())
}

fn main() {
    let key = [M31(17);10];
    let owner = derive_owner_key_24(&key);
    let recipient = derive_owner_key_24(&[M31(23);10]);
    let m = VALUE_LIMIT-1;
    assert!(valid_balance(m,m,m,m,0));
    assert!(!valid_balance(1,1,m,m,3)); // RHS = p+2
    assert!(!valid_balance(m,m,m-1,m,1)); // partial exceeds 30 bits
    assert!(!valid_balance(0,1,1,0,0));
    for same in [false,true] {
        let salts = if same {
            let (chg,rec) = derive_output_salts_24(&key, &derive_deposit_salt_24(1, 7));
            [rec,chg]
        } else {
            [derive_deposit_salt_24(0,0),derive_deposit_salt_24(0,1)]
        };
        let cm = salts.map(|s| note_commitment_24(&owner,m,ASSET,&s));
        let leaves = if same {
            [PairLeafWitness24::two_outputs(cm[0],cm[1]).unwrap();2]
        } else { cm.map(|x| PairLeafWitness24::single_output(x).unwrap()) };
        let mut tree = IncrementalMerkleTree24::empty();
        for leaf in &leaves[..if same {1} else {2}] { tree = tree.append_one(leaf.leaf_digest()).unwrap().0; }
        let mut super_path = [[M31::ZERO;10];3];
        let mut root = tree.root;
        let mut empty = PAIR_EMPTY_ROOTS_24[20];
        for x in &mut super_path {
            *x = empty;
            root = merkle_node_compress_24(&root,&empty);
            empty = merkle_node_compress_24(&empty,&empty);
        }
        let snapshot = PairLiveSnapshot24 { pool:[1;32], deployment_domain:[2;32],
            sequence:tree.next_leaf_index, next_pair_index:tree.next_leaf_index,
            current_root:tree.root, frontier:tree.frontier };
        let notes = core::array::from_fn(|i| {
            let mut path = core::array::from_fn(|h| PAIR_EMPTY_ROOTS_24[h]);
            if !same { path[0] = leaves[1-i].leaf_digest(); }
            PairInputNoteWitness24 { nullifier_key:key, value:m, salt:salts[i], pair_leaf:leaves[i],
                selected_second:same && i==1, membership_siblings:path, membership_index:if same {0} else {i as u32},
                input_lane:0, super_root_siblings:super_path }
        });
        let run = |pair| build(false,pair,root,snapshot,recipient,m,m-37,37);
        let spend = run(notes.clone()).unwrap();
        let independent = build(true,notes.clone(),root,snapshot,recipient,m,m-37,37).unwrap();
        assert_eq!(independent.outputs, spend.outputs);
        assert_eq!(independent.after, spend.after);
        assert_eq!(independent.markers, spend.markers);
        let (chg,rec) = derive_output_salts_24(&key,&salts[0]);
        let outputs = [note_commitment_24(&recipient,m,ASSET,&rec),note_commitment_24(&owner,m-37,ASSET,&chg)];
        assert_eq!(spend.outputs,outputs);
        assert_eq!(spend.markers,salts.map(|s| derive_nullifier_24(&key,&s)));
        let pair = PairLeafWitness24::two_outputs(outputs[0],outputs[1]).unwrap();
        let expected = tree.append_one(pair.leaf_digest()).unwrap().0;
        assert_eq!(spend.after.next_root,expected.root);
        assert_eq!(spend.after.next_frontier,expected.frontier);
        assert_eq!(spend.after.next_pair_index,expected.next_leaf_index);
        let mut t = spend.trace;
        t.state[0][61*16+11] = t.state[0][61*16+11].add(M31::ONE);
        assert!(!links_ok(&t,snapshot.next_pair_index));
        assert!(run([notes[0].clone(),notes[0].clone()]).is_err());
        assert!(run([notes[1].clone(),notes[0].clone()]).is_ok());
        let mut bad = notes.clone();
        bad[1].membership_siblings[0][0] = bad[1].membership_siblings[0][0].add(M31::ONE);
        assert!(run(bad).is_err());
        let mut bad = notes.clone();
        bad[1].nullifier_key[0] = M31(13);
        assert!(run(bad).is_err());
        let mut bad = notes.clone();
        bad[1].membership_index = 2;
        assert!(run(bad).is_err());
        let mut bad = notes.clone();
        bad[1].pair_leaf.second_occupied = M31::ZERO;
        bad[1].selected_second = true;
        assert!(run(bad).is_err());
        for i in 0..2 {
            let mut used = BTreeSet::from([spend.markers[i].map(|x| x.0)]);
            let before = used.clone();
            assert!(record(spend.markers,&mut used).is_err());
            assert_eq!(used,before);
        }
        let mut used = BTreeSet::new();
        assert!(record([spend.markers[0];2],&mut used).is_err() && used.is_empty());
        record(spend.markers,&mut used).unwrap();
        let before = used.clone();
        assert!(record(spend.markers,&mut used).is_err() && used==before);
        println!("same_leaf={same} links=155 next_index={} accepted and negative checks passed",expected.next_leaf_index);
    }

    // Independent single deposits in lanes 0 and 1, anchored at the same checkpoint.
    let lane = |i: u8| {
        let salt = derive_deposit_salt_24(i,0);
        let cm = note_commitment_24(&owner,100,ASSET,&salt);
        let leaf = PairLeafWitness24::single_output(cm).unwrap();
        let tree = IncrementalMerkleTree24::empty().append_one(leaf.leaf_digest()).unwrap().0;
        let note = PairInputNoteWitness24 { nullifier_key:key, value:100, salt, pair_leaf:leaf,
            selected_second:false, membership_siblings:core::array::from_fn(|h| PAIR_EMPTY_ROOTS_24[h]),
            membership_index:0, input_lane:i, super_root_siblings:[[M31::ZERO;10];3] };
        (tree,note)
    };
    let (left,mut a) = lane(0);
    let (right,mut b) = lane(1);
    a.super_root_siblings[0] = right.root;
    b.super_root_siblings[0] = left.root;
    let mut root = merkle_node_compress_24(&left.root,&right.root);
    let mut empty = PAIR_EMPTY_ROOTS_24[20];
    for h in 1..3 {
        empty = merkle_node_compress_24(&empty,&empty);
        a.super_root_siblings[h] = empty;
        b.super_root_siblings[h] = empty;
        root = merkle_node_compress_24(&root,&empty);
    }
    let snapshot = PairLiveSnapshot24 { pool:[1;32], deployment_domain:[2;32], sequence:1,
        next_pair_index:1,current_root:left.root,frontier:left.frontier };
    let notes = [a,b];
    assert!(build(false,notes.clone(),root,snapshot,recipient,163,0,37).is_err());
    assert!(build(true,notes.clone(),root,snapshot,recipient,164,0,37).is_err());
    let mut wrong = notes.clone();
    wrong[1].super_root_siblings[2][0] = M31(2);
    assert!(build(true,wrong,root,snapshot,recipient,163,0,37).is_err());
    let mut result = build(true,notes,root,snapshot,recipient,163,0,37).unwrap();
    assert_eq!(result.trace.state[0].len(),2048);
    result.trace.state[0][30*16+11] = result.trace.state[0][30*16+11].add(M31::ONE);
    assert!(!links_ok(&result.trace,1));
    println!("independent lanes links=220 rows=2048 zero change and rejection checks passed");
}
