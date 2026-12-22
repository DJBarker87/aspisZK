// Verify the experimental sumcheck and exercise every upper half of its ten rows.
use aspis_core::digest::LegacyHashFn;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::verifier::candidate::one_tx::verify_unobserved;
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_terminal_statement_v1 as decode,
    POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES as N,
};
fn main() {
    let bytes = std::fs::read(std::env::args_os().nth(1).unwrap()).unwrap();
    let (public, proof) = bytes.split_at(N);
    assert_eq!(proof.len(), 100_907);
    let statement = decode(public).unwrap();
    let check =
        |p: &[u8]| verify_unobserved(statement.semantic_public(), p, LegacyHashFn(HOST_HASH));
    check(proof).expect("original proof");
    use aspis_core::{
        field::{WideExact as E, CM31, M31, QM31 as K},
        Digest32,
    };
    use aspis_r1_cost_probe::{compact, r1_semantic, r1_wire};
    let mut logical = vec![0; compact::LOGICAL_SEMANTIC];
    compact::expand_semantic(&proof[compact::OFF_SEMANTIC..compact::OFF_Y1], &mut logical).unwrap();
    let prefix = r1_wire::Prefix::parse(&logical).unwrap();
    let hash = LegacyHashFn(HOST_HASH);
    let public = statement.semantic_public();
    let sem = r1_semantic::verify(public, &logical, hash).unwrap();
    let bytes = public.public_bytes().unwrap();
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        b"v2-copy-tail",
        &[0],
        &(bytes.len() as u32).to_le_bytes(),
        &bytes,
        &logical[..32],
    ]);
    let mut wide = [E::ZERO; 15];
    for row in 0..=24 {
        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], prefix.record(row).unwrap()]);
        let x = aspis_core::r0_transcript::ordinary_sample(&hash.digest(&[&absorbed, &[1]]));
        state = hash.digest(&[&absorbed, &[2]]);
        if row<2 {
            assert_eq!(x.c0(),if row==0 {sem.challenges.lambda} else {sem.challenges.chi});
            assert_ne!(x.c0(),x.c1());
            wide[13+row as usize]=x;
        }
        if row==2 {
            assert_eq!(x.c0(),sem.challenges.theta);
            assert_ne!(x.c0(),x.c1());
            wide[12]=x;
        }
        if (3..=14).contains(&row) {
            assert_ne!(x.c1(), K::ZERO);
            wide[(row - 3) as usize] = x;
        }
        if row >= 15 {
            let i = (row - 15) as usize;
            assert_eq!(sem.alpha[i], x.c0());
            let coeffs = r1_wire::decode_values::<28>(row, prefix.payload(row).unwrap()).unwrap();
            let evaluate = |at: E| coeffs.iter().rev().fold(E::ZERO, |a, &b| a.mul(at).add(b));
            assert_eq!(
                sem.round_checks[i][0],
                evaluate(E::ZERO).add(evaluate(E::ONE))
            );
            assert_eq!(sem.round_checks[i][2], evaluate(E::from_qm31(x.c0())));
        }
    }
    assert_eq!(state, sem.state_before_z0);
    // Set each wide challenge to a + t b. At fixed alpha the ten equality
    // factors have degree one each. The separate mu term has degree two.
    let base = |i| K::from_cm31(CM31::from_m31(M31(i)));
    let v = E::new(K::ZERO, K::ONE);
    let mut result = E::ZERO;
    for i in 0..=11 {
        let at = |x: E| x.c0().add(base(i).mul(x.c1()));
        let mut c = sem.challenges;
        c.zc = core::array::from_fn(|j| at(wide[j]));
        c.mu = at(wide[10]);
        let value = public.terminal_qm31(&sem.claims, &sem.alpha, &c).unwrap();
        c.theta = wide[12].c1();
        c.lambda = wide[13].c1();
        c.chi = wide[14].c1();
        let mut high_claims = *sem.claims;
        for row in &mut high_claims { row.swap(26,27); }
        let high = public.terminal_qm31(&high_claims, &sem.alpha, &c).unwrap();
        let mut term = E::from_qm31(value.add(base(i).mul(high)));
        for j in 0..=11 {
            if i != j {
                term = term
                    .mul(v.sub(E::from_qm31(base(j))))
                    .mul(E::from_qm31(base(i).sub(base(j))).try_inv().unwrap());
            }
        }
        result = result.add(term);
    }
    assert_eq!(result, sem.terminal);

    assert_eq!(result.mul(wide[11]).add(E::new(sem.extra[28],sem.extra[27])),sem.masked_terminal);
    let mut y1 = vec![0;c::LOGICAL_Y1];
    c::expand_values(&proof[c::OFF_Y1..c::OFF_INACTIVE],&mut y1).unwrap();
    let v=View { variant:Variant::S2, semantic:&logical, y1:&y1,
        inactive:E::from_le_bytes(&proof[c::OFF_INACTIVE..c::OFF_ROUND0]).unwrap(),
        round0:&proof[c::OFF_ROUND0..c::OFF_FOLDED_ROOT],
        folded_root:Some(proof[c::OFF_FOLDED_ROOT..c::OFF_ROUND1].try_into().unwrap()),
        round1:&proof[c::OFF_ROUND1..c::OFF_FINAL],
        final_message:&proof[c::OFF_FINAL..c::OFF_OPENINGS],query_bytes:&[]};
    let p=Prepared::new(&sem,&v,hash,&mut [E::ZERO;29]).unwrap();
    
    copy_rank(&p);
    // Exercise both halves of each packed pair, including a carry over bit 31.
    for row in [14,15,24,25,26] {
        let mut frame=prefix.record(row).unwrap().to_vec();
        for limb in 0..8 {
            let start=5+4*limb;
            for x in [0u32,1,0x7fff_fffe,0x7fff_ffff,0x8000_0000,0xffff_ffff] {
                frame[start..start+4].copy_from_slice(&x.to_le_bytes());
                assert_eq!(r1_wire::parse_record(row,&frame).is_ok(),
                    x<0x7fff_ffff && (row<25 || limb<4 || x==0));
            }
            frame[start..start+4].fill(0);
        }
    }
    let mut at = 16+32+15*5+32+32;
    let mut changed = proof.to_vec();
    let mut nonzero = 0;
    for _ in 0..10 {
        assert_eq!(proof[at], 2);
        at += 5;
        let row = &proof[at..at + 28 * 32];
        let count = row
            .chunks_exact(32)
            .filter(|x| x[16..].iter().any(|&b| b != 0))
            .count();
        assert!(count > 0);
        nonzero += count;
        let high = at + 16;
        changed[high] ^= 1;
        assert!(check(&changed).is_err());
        changed[high..high + 4].copy_from_slice(&0x7fff_ffffu32.to_le_bytes());
        assert!(check(&changed).is_err());
        changed[high..high + 4].copy_from_slice(&proof[high..high + 4]);
        at += 28 * 32;
    }
    println!("Accepted proof with {nonzero} nonzero upper halves. Rejected 20 changes.");
}
// K-linear observations of one mask column for fixed challenges.
use aspis_core::{
    field::{WideExact as E, M31, QM31 as K},
    r0::domain::FibreIndex,
};
use aspis_r1_cost_probe::{
    compact as c,
    fast_domain::line_node,
    prover::fold,
    transport::Variant,
    verifier::{Prepared, View},
    weights::{powers, Weights, PERM},
};

fn add_pair(matrix: &mut Vec<Vec<K>>, row: Vec<E>) {
    matrix.push(row.iter().map(|x| x.c0()).collect());
    matrix.push(row.iter().map(|x| x.c1()).collect());
}

fn basis(mut x: M31) -> Vec<M31> {
    let mut a = vec![M31::ONE];
    for _ in 0..8 {
        for j in 0..a.len() {
            a.push(a[j].mul(x));
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    a
}

fn copy_rank(p: &Prepared) {
    assert!(!cfg!(debug_assertions));
    let w = Weights::new(Variant::S2, &p.semantic_alpha, &p.z).unwrap();
    let a = powers::<4>(p.alpha[0]);
    let b = powers::<4>(p.alpha[1]);
    let mut m: Vec<Vec<K>> = vec![];
    for k in 0..7 {
        m.push((0..1024).map(|j| w.raw(k, j)).collect());
    }

    let selected=|j:usize| ((64..320).contains(&j) || j>=960) && j%16<14;
    let active=|j:usize| w.raw(0,j)==K::ZERO;
    assert_eq!((0..1024).filter(|&j|active(j)).count(),214);
    for j in 0..1024 {
        assert!(!selected(j) || !active(j));
        m[4][j]=if selected(j) {
            p.semantic_alpha[if j<320 {(j-64)/32} else {8+(j-960)/32}].pow((j%16+14*((j/16)%2)) as u64)
        }else{K::ZERO};
    }
    // Fix each coefficient of the twice-folded message separately.
    for j in 0..64 {
        let mut row = vec![E::ZERO; 1024];
        for s in 0..16 {
            row[16 * j + s] = a[s % 4].mul(b[s / 4]);
        }
        add_pair(&mut m, row);
    }
    for u in p.queries {
        let base = basis(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            let mut row = vec![K::ZERO; 1024];
            for j in 0..256 {
                row[4 * j + s] = K::ONE.mul_m31(base[j]);
            }
            m.push(row);
            let index = FibreIndex::new(4*(u as usize/4)+s).unwrap();
            let actual = basis(line_node(index));
            let mut row=vec![E::ZERO;1024];
            for j in 0..256 {
                for t in 0..4 { row[4*j+t]=a[t].mul_m31(actual[j]); }
            }
            add_pair(&mut m, row);
        }
    }
    // Include both seven-coefficient opening polynomials.
    for j in 0..1024 {assert_eq!(w.raw(4,j),m[4][j]);}
    let weights = w.materialize(p.kappa).unwrap();
    let next = fold(&weights, p.alpha[0], true);
    for r in 0..7 {
        let mut first = vec![E::ZERO; 1024];
        let mut second = first.clone();
        for j in 0..1024 {
            for t in 0..4 {
                if j % 4 + PERM[t] == r {
                    first[j] = weights[j / 4 * 4 + t];
                }
                if j / 4 % 4 + PERM[t] == r {
                    second[j] = a[j % 4].mul(next[j / 16 * 4 + t]);
                }
            }
        }
        add_pair(&mut m, first);
        add_pair(&mut m, second);
    }

    // Individual values before the first fold. From the first fold on
    // the input is proportional to G + gamma D, with gamma fixed.
    let mut joint=Vec::new();
    let mut i=0;
    while i<m.len() {
        if i<7 || (135..339).contains(&i) && (i-135)%12%3==0 {
            let mut g=m[i].clone();g.resize(2048,K::ZERO);
            let mut d=vec![K::ZERO;1024];d.extend(&m[i]);
            joint.push(g);joint.push(d);i+=1;
        }else{
            let mut lo=m[i].clone();
            let mut hi=m[i+1].clone();
            for j in 0..1024 {
                let product=E::new(m[i][j],m[i+1][j]).mul(p.gamma);
                lo.push(product.c0());hi.push(product.c1());
            }
            joint.push(lo);joint.push(hi);i+=2;
        }
    }
    assert_eq!(joint.len(),442);
    let mut rank=0;
    let mut ranks=[0;3];
    for group in 0..3 {
        for j in 0..2048 {
            let class=if j<1024 && active(j) {2} else if selected(j%1024) {1} else {0};
            if class!=group {continue;}
            let Some(i)=(rank..joint.len()).find(|&i|joint[i][j]!=K::ZERO) else {continue};
            joint.swap(i,rank);
            let (top,rest)=joint.split_at_mut(rank+1);
            let pivot=&mut top[rank];
            let inv=pivot[j].try_inv().unwrap();
            for x in pivot.iter_mut(){*x=x.mul(inv);}
            for row in rest {
                let v=row[j];
                if v==K::ZERO {continue;}
                for (x,&y) in row.iter_mut().zip(pivot.iter()) {*x=x.sub(v.mul(y));}
            }
            rank+=1;
        }
        ranks[group]=rank;
    }
    println!("G+D spare, inactive and unrestricted ranks {:?}",ranks);
    assert_eq!(ranks,[366,368,368]);
    assert_eq!(ranks[2],ranks[1]);
}
