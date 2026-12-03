//! Test-only public numeric coverage prototype. No privacy theorem is asserted.
use super::*;
use alloc::{format, boxed::Box};
use aspis_core::{circle::SecureCirclePoint, r0::domain::{self, InitialIndex}};
use std::time::Instant;

const N: usize = 112;
type Column112 = [M31; N];
fn limbs(x: K) -> [M31; 4] { [x.c0.a, x.c0.b, x.c1.a, x.c1.b] }
fn points(ch: &R1PublicChallenges) -> [SecureCirclePoint; 2] {
    core::array::from_fn(|i| SecureCirclePoint { x: ch.z[i][0], y: ch.z[i][1] })
}

/// Reuse production Weights::new/raw for claims, sparse extras, endpoints,
/// and the same endpoint functional at the production stored query points.
/// Everything is in physical row order, not coefficient order.
fn raw_columns(ch: &R1PublicChallenges) -> Vec<Column112> {
    assert_eq!(ch.queries.len(), 22);
    let w = Weights::new(Variant::S2, &ch.alpha, &points(ch)).unwrap();
    let mut out = vec![[M31::ZERO; N]; 1024];
    for j in 0..1024 {
        let r = Variant::S2.row(j);
        for kind in 1..7 {
            out[r][4*(kind-1)..4*kind].copy_from_slice(&limbs(w.raw(kind, j)));
        }
    }
    for i in 0..22 {
        for s in 0..4 {
            let z = domain::stored_point::<K>(InitialIndex::new(4*ch.queries[i] as usize+s).unwrap());
            let z = SecureCirclePoint { x:z.x, y:z.y };
            let qw = Weights::new(Variant::S2, &ch.alpha, &[z,z]).unwrap();
            for j in 0..1024 {
                let v = limbs(qw.raw(5,j));
                assert_eq!(&v[1..], &[M31::ZERO;3]);
                out[Variant::S2.row(j)][24+4*i+s] = v[0];
            }
        }
    }
    out
}

/// Canonical column echelon basis; insertion and residual use base-field
/// arithmetic only. Test storage is heap-backed; not a translation candidate.
struct Basis { rows: Box<[Column112]>, used: [bool; N], rank: usize, determinant: M31 }
impl Basis {
    fn new() -> Self { Self { rows:vec![[M31::ZERO;N];N].into_boxed_slice(), used:[false;N], rank:0, determinant:M31::ONE } }
    fn insert(&mut self, mut col: Column112) {
        if self.rank == N { return; }
        let mut p = 0;
        while p < N {
            let factor = col[p];
            if factor != M31::ZERO {
                if self.used[p] {
                    let mut i = p;
                    while i < N { col[i] = col[i].sub(factor.mul(self.rows[p][i])); i += 1; }
                } else {
                    self.determinant = self.determinant.mul(factor);
                    for i in p+1..N {if self.used[i] {self.determinant=self.determinant.neg();}}
                    let inverse = factor.inv();
                    let mut i = p;
                    while i < N { col[i] = col[i].mul(inverse); i += 1; }
                    self.rows[p] = col; self.used[p] = true; self.rank += 1;
                    return;
                }
            }
            p += 1;
        }
    }
}
fn balanced(raw: &[Column112], r: usize, active: &[u16;64]) -> Column112 {
    if active[r/16] & (1 << (r%16)) != 0 { raw[r] }
    else { core::array::from_fn(|i| raw[r][i].sub(raw[1023][i])) }
}

/// The private carrier is the conservative full balanced physical space.
/// Mask columns are among its generators, so rank equality is containment.
fn measure(ch: &R1PublicChallenges, label: &str) -> ([usize;16], usize, f64) {
    let start = Instant::now();
    let raw = raw_columns(ch);
    let active = pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
    let cells = aspis_statement::pool_v1::pool_v1_pair_forest_relation_free_mask_cells_v1().unwrap();
    let cols:Vec<_> = (0..1024).map(|r| balanced(&raw,r,&active)).collect();
    let mut ranks = [0;16];
    let expected = [221,221,222,223,223,223,223,223,223,247,248,258,258,258,258,258];
    for lane in 0..16 {
        let mut b = Basis::new(); let mut m = 0; let mut selected=Vec::new();
        for cell in &cells {
            if cell.column as usize == lane && cell.row != 1023 {
                let before=b.rank;b.insert(cols[cell.row as usize]); m += 1;
                if b.rank>before {selected.push(cell.row);}
            }
        }
        assert_eq!(m,expected[lane]); ranks[lane] = b.rank;
        if label=="retained-0" {std::println!("GUARD2_MINOR lane={lane} columns={selected:?} determinant={}",b.determinant.0);}
    }
    // Full rank makes the augmented computation unnecessary. On deficiencies
    // scan every private source column; no witness values enter this test.
    let full = if ranks.iter().all(|&r|r==N) {N} else {
        let mut b = Basis::new(); for &c in &cols { b.insert(c); } b.rank
    };
    let z=points(ch);let w=Weights::new(Variant::S2,&ch.alpha,&z).unwrap();
    let queries:[u32;22]=ch.queries.clone().try_into().unwrap();
    let production_start=Instant::now();
    assert_eq!(trace_guard(&w,&ch.alpha,&queries).is_ok(),ranks.iter().all(|&r|r==full));
    std::println!("GUARD2_PRODUCTION label={label} seconds={:.9}",production_start.elapsed().as_secs_f64());
    let mut early_raw=vec![[M31::ZERO;N];1024];
    for r in 0..1024 {early_raw[r][..16].copy_from_slice(&raw[r][..16]);}
    let mut all=Basis::new();for r in 0..1023 {all.insert(balanced(&early_raw,r,&active));}
    let mut early=true;
    for lane in 0..16 {
        let mut b=Basis::new();
        for cell in &cells {if cell.column as usize==lane && cell.row!=1023 {b.insert(balanced(&early_raw,cell.row as usize,&active));}}
        early &= b.rank==all.rank;
    }
    assert_eq!(trace_guard_early16(&ch.alpha),early);
    let elapsed = start.elapsed().as_secs_f64();
    std::println!("GUARD2 label={label} ranks={ranks:?} augmented={full} verdicts={:?} seconds={elapsed:.9} fraction39={:.9}",ranks.map(|r|r==full),elapsed/39.0);
    (ranks,full,elapsed)
}

fn decode(bytes: &[u8]) -> R1PublicChallenges {
    assert_eq!(bytes.len(),440);
    let alpha = core::array::from_fn(|i| K::from_le_bytes(&bytes[16*i..16*i+16]).unwrap());
    let z = core::array::from_fn(|i| core::array::from_fn(|j| K::from_le_bytes(&bytes[160+32*i+16*j..176+32*i+16*j]).unwrap()));
    let e = |i:usize| E::from_le_bytes(&bytes[224+32*i..256+32*i]).unwrap();
    let queries = bytes[352..].chunks_exact(4).map(|x|u32::from_le_bytes(x.try_into().unwrap())).collect();
    R1PublicChallenges {alpha,z,gamma:e(0),kappa:e(1),alpha0:e(2),alpha1:e(3),queries}
}
fn encode(ch: &R1PublicChallenges) -> Vec<u8> {
    let mut bytes = Vec::new();
    for a in ch.alpha { let mut b=[0;16];a.write_le_bytes(&mut b);bytes.extend(b); }
    for z in ch.z {for a in z {let mut b=[0;16];a.write_le_bytes(&mut b);bytes.extend(b);}}
    for a in [ch.gamma,ch.kappa,ch.alpha0,ch.alpha1] {bytes.extend(a.to_le_bytes());}
    for &u in &ch.queries {bytes.extend(u.to_le_bytes());} bytes
}

#[test]
#[ignore]
fn retained_and_degenerate() {
    assert!(!cfg!(debug_assertions));
    let manifest = std::fs::read_to_string(std::env::var("GUARD2_CASES").unwrap()).unwrap();
    let mut count=0;
    for line in manifest.lines() {
        let words:Vec<_> = line.split_whitespace().collect(); let case=words[0];
        let bytes=std::fs::read(words[1]).unwrap();let ch=decode(&bytes);
        assert_eq!(encode(&ch),bytes);
        let (r,f,_) = measure(&ch,&format!("retained-{case}"));assert_eq!(r,[N;16]);assert_eq!(f,N);
        for forced in ["alpha9-base","half-pair","alpha0-zero","all-base"] {
            let mut c=ch.clone();
            match forced {
                "alpha9-base"=>c.alpha[9]=K::from_m31(M31(7)),
                "half-pair"=>{c=decode(&std::fs::read(words[2]).unwrap());assert_eq!(c.alpha[6],K::from_m31(M31(1<<30)));assert_eq!(c.alpha[7],K::from_m31(M31(1<<30)));},
                "alpha0-zero"=>c.alpha[0]=K::ZERO,
                _=>c.alpha=core::array::from_fn(|i|K::from_m31(M31(i as u32+2))),
            }
            let (r,f,_)=measure(&c,&format!("{forced}-{case}"));
            let expected=match forced {"half-pair"=>(108,108),"all-base"=>(100,100),"alpha0-zero"=>(108,112),_=>(110,112)};
            assert_eq!(r,[expected.0;16]);assert_eq!(f,expected.1);
        }
        count+=1;
    }
    assert_eq!(count,32);
}

#[test]
#[ignore]
fn probe4_public_vectors() {
    assert!(!cfg!(debug_assertions));
    let manifest=std::fs::read_to_string(std::env::var("GUARD2_PROBE4").unwrap()).unwrap();
    let mut count=0;let mut distribution=[0;3];
    for line in manifest.lines() {
        let words:Vec<_>=line.split_whitespace().collect();
        let bytes=std::fs::read(words[1]).unwrap();let ch=decode(&bytes);
        assert_eq!(encode(&ch),bytes);let (r,f,_)=measure(&ch,words[0]);assert_eq!(f,112);assert_eq!(r,[r[0];16]);distribution[r[0]-110]+=1;count+=1;
    }
    assert_eq!(count,108);assert_eq!(distribution,[36,12,60]);
}

/// Compare the raw weights against actual production record evaluators, not
/// another symbolic formula. Edge rows exercise transport and balance.
#[test]
#[ignore]
fn production_functionals() {
    let ch=decode(&std::fs::read(std::env::var("GUARD2_ONE").unwrap()).unwrap());
    let raw=raw_columns(&ch);
    for r in [0,1,13,15,511,512,864,912,928,960,976,992,1023] {
        let mut v=[K::ZERO;1024]; v[r]=K::ONE;
        let c=Variant::S2.coefficients(&v);
        let mut out=Vec::new();
        for point in crate::r1_wire::statement_points(&ch.alpha) {out.extend(limbs(aspis_statement::multilinear_evaluate_qm31(&v,&point).unwrap()));}
        out.extend(limbs(crate::host_semantic::extra(&c,ch.alpha[8],ch.alpha[9])));
        for z in ch.z {out.extend(limbs(r0::encoder::eval_message(&c,Point{x:z[0],y:z[1]})));}
        for &u in &ch.queries {for s in 0..4 {
            let x=r0::encoder::exact_initial_encoder(&c,InitialIndex::new(4*u as usize+s).unwrap());
            assert_eq!(&limbs(x)[1..],&[M31::ZERO;3]); out.push(x.c0.a);
        }}
        assert_eq!(raw[r].as_slice(),out.as_slice(),"row {r}");
    }
}

struct NumericCheck { label: alloc::string::String, output: alloc::string::String, calls: usize }
impl AttemptCheck for NumericCheck {
    fn accepted(&mut self,ch:&R1PublicChallenges)->bool {
        self.calls+=1;
        std::fs::write(format!("{}/{}.bin",self.output,self.label),encode(ch)).unwrap();
        let (r,f,_) = measure(ch,&self.label); assert_eq!(r,[N;16]);assert_eq!(f,N); true
    }
}

/// Real salted commitment trees, OS masks and unmodified SHA transcript.
/// Only AttemptCheck is replaced by the numeric prototype; old checker cost
/// and verdicts are outside this measurement. No transcript replay here.
#[test]
#[ignore]
fn fresh_attempts() {
    assert!(!cfg!(debug_assertions));
    let start:usize=std::env::var("GUARD2_START").unwrap().parse().unwrap();
    let count:usize=std::env::var("GUARD2_COUNT").unwrap().parse().unwrap();
    let output=std::env::var("GUARD2_OUTPUT").unwrap();
    let fixture=aspis_prover::r0_fixture::prepare(false);
    let mut store=InMemoryStateOnlyMaskNonceStore::default();
    let mut entropy=aspis_prover::state_only_entropy::OsEntropy {};
    for i in start..start+count {
        let now=Instant::now();
        let secret=StateOnlyAttemptSecrets::generate_with_entropy(&mut entropy).unwrap();
        let mut check=NumericCheck{label:format!("fresh-{i}"),output:output.clone(),calls:0};
        let result=prove_masked_attempt_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,HostSha256,secret,&mut store,&mut check);
        std::println!("GUARD2_ATTEMPT index={i} result={:?} checks={} seconds={:.9}",result.as_ref().map(|(p,_)|p.len()),check.calls,now.elapsed().as_secs_f64());
        assert!(result.is_ok());assert_eq!(check.calls,1);
        test_hooks::clear();let _=test_hooks::take_challenges();
    }
}

#[test]
fn fixed_layout_matches_source_inventory() {
    let cells=aspis_statement::pool_v1::pool_v1_pair_forest_relation_free_mask_cells_v1().unwrap();
    let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
    assert_eq!(active,aspis_core::r0::opening::COPY_ACTIVE_ROW_MASKS);
    let mut selected=[[false;1024];16];
    assert_eq!(cells.len(),3773);
    for c in cells {selected[c.column as usize][c.row as usize]=true;}
    let mut guard_count=0;
    let mut check_count=0;
    for lane in 0..16 {
        for row in 0..1024 {
            let guard=guard_eligible(row,lane);
            let check=aspis_z4b_probe::p_r1_free_cell(lane,row);
            assert_eq!(guard,selected[lane][row],"guard lane {lane}, row {row}");
            assert_eq!(check,selected[lane][row],"check lane {lane}, row {row}");
            guard_count+=usize::from(guard);
            check_count+=usize::from(check);
        }
        assert!(selected[lane][1023]);assert_eq!(active[63]&(1u16<<15u32),0);
    }
    assert_eq!((guard_count,check_count),(3773,3773));
}
fn reference_rank(mut a:Vec<Vec<M31>>,n:usize,m:usize)->usize {
    let mut rank=0;
    for col in 0..m {
        if let Some(p)=(rank..n).find(|&i|a[i][col]!=M31::ZERO) {
            a.swap(p,rank);let inv=a[rank][col].inv();
            for j in col..m {a[rank][j]=a[rank][j].mul(inv);}
            for i in rank+1..n {let f=a[i][col];for j in col..m {a[i][j]=a[i][j].sub(f.mul(a[rank][j]));}}
            rank+=1;if rank==n {break;}
        }
    }
    rank
}
#[test]
fn rank_against_reference() {
    let mut state=0x716a_2314_980b_cdefu64;
    for case in 0..120 {
        let n=[1,4,16,37,112][case%5];let m=[1,5,28,112,258][case/5%5];
        let mut matrix=[[M31::ZERO;258];112];
        for i in 0..n {for j in 0..m {
            state=state.wrapping_mul(6364136223846793005).wrapping_add(1);
            matrix[i][j]=match case%6 {0=>M31::ZERO,1=>M31::ONE,2=>if i==j {M31::ONE} else {M31::ZERO},3=>M31(((i%7)*(j%9)) as u32),_=>M31((state%u64::from(aspis_core::field::P)) as u32)};
        }}
        let a=(0..n).map(|i|matrix[i][..m].to_vec()).collect();
        assert_eq!(guard_lane_rank(&matrix,m,n),reference_rank(a,n,m),"case {case}");
    }
}
