// Fixed-challenge K-linear rank probe shared by the fixture guard and example.
use std::{vec,vec::Vec};
use aspis_core::{field::{WideExact as E, QM31 as K, M31},r0::domain::FibreIndex};
use aspis_r1_cost_probe::{weights::{PointWeights,PERM,powers},prover::fold,fast_domain::line_node};
fn pair(m:&mut Vec<Vec<K>>, row:Vec<E>) {
    m.push(row.iter().map(|x|x.c0()).collect());
    m.push(row.iter().map(|x|x.c1()).collect());
}
fn individual(m:&mut Vec<Vec<K>>,row:Vec<E>){
    for d in [false,true] {
        let mut v=vec![E::ZERO;2048];
        v[if d {1024..2048}else{0..1024}].copy_from_slice(&row);
        pair(m,v);
    }
}
fn batched(m:&mut Vec<Vec<K>>,row:Vec<E>,gamma:E){
    let mut v=row.clone();v.extend(row.iter().map(|x|x.mul(gamma)));pair(m,v);
}
fn basis(mut x:M31)->Vec<M31>{
    let mut v=vec![M31::ONE];for _ in 0..8 {for j in 0..v.len(){v.push(v[j].mul(x));}x=x.mul(x).double().sub(M31::ONE);}v
}
pub fn selected(j:usize)->bool {((64..320).contains(&j)||j>=960)&&j%16<14}
// Return successive ranks on spare cells, selected mask cells, and active G.
pub fn ranks(w:&PointWeights,weights:&[E],gamma:E,alpha:[E;2],queries:&[u32])->[usize;3]{
    assert!(!cfg!(debug_assertions));assert_eq!(queries.len(),17);
    let a=powers::<4>(alpha[0]);let b=powers::<4>(alpha[1]);
    let mut m=Vec::new();
    for k in 0..7 {individual(&mut m,(0..1024).map(|j|w.raw(k,j)).collect());}
    for block in 0..64 {
        let mut row=vec![E::ZERO;1024];for s in 0..16{row[16*block+s]=a[s%4].mul(b[s/4]);}batched(&mut m,row,gamma);
    }
    for &u in queries {
        let base=basis(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            let mut row=vec![E::ZERO;1024];for j in 0..256 {row[4*j+s]=E::ONE.mul_m31(base[j]);}individual(&mut m,row);
            let mut row=vec![E::ZERO;1024];for j in 0..64{for t in 0..4{row[16*j+4*s+t]=a[t].mul_m31(base[4*j]);}}batched(&mut m,row,gamma);
        }
    }
    let next=fold(weights,alpha[0],true);
    for r in 0..7 {
        let mut first=vec![E::ZERO;1024];let mut second=first.clone();
        for j in 0..1024 {for t in 0..4 {
            if j%4+PERM[t]==r {first[j]=weights[j/4*4+t];}
            if j/4%4+PERM[t]==r {second[j]=a[j%4].mul(next[j/16*4+t]);}
        }}batched(&mut m,first,gamma);batched(&mut m,second,gamma);
    }
    let active=|j:usize| w.raw(0,j)==E::ZERO;
    assert_eq!((0..1024).filter(|&j|active(j)).count(),214);
    assert!((0..1024).all(|j|!selected(j)||!active(j)));
    let mut rank=0;let mut out=[0;3];
    for group in 0..3 {
        for j in 0..2048 {
            let class=if j<1024&&active(j){2}else if selected(j%1024){1}else{0};
            if class!=group{continue;}
            let Some(i)=(rank..m.len()).find(|&i|m[i][j]!=K::ZERO)else{continue};
            m.swap(i,rank);let(top,rest)=m.split_at_mut(rank+1);let p=&mut top[rank];let inv=p[j].try_inv().unwrap();
            for x in p.iter_mut(){*x=x.mul(inv);}
            for row in rest{let x=row[j];if x==K::ZERO{continue;}for k in 0..2048{row[k]=row[k].sub(x.mul(p[k]));}}
            rank+=1;
        }out[group]=rank;
    }out
}
// Necessary for surjectivity onto round transcripts with only M(alpha) fixed.
// Four-coordinate points met the two-condition count. Five-coordinate points
// currently disclose four independent K conditions, so this fails closed.
pub fn hiding_rank(r:[usize;3])->bool {r[1]==r[0]+2 && r[2]==r[1]}
pub fn check_compact<H:aspis_core::Digest32>(public:aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public<'_>,bytes:&[u8],hash:H)->Result<(),aspis_r1_cost_probe::verifier::Error>{
    use aspis_r1_cost_probe::{compact as c,verifier::{View,Prepared,Error},transport::Variant};
    if bytes.len()!=c::MAX_PROOF {return Err(Error::Parse);}
    let mut semantic=vec![0;c::LOGICAL_SEMANTIC];let mut y1=vec![0;c::LOGICAL_Y1];
    c::expand_semantic(&bytes[c::OFF_SEMANTIC..c::OFF_Y1],&mut semantic)?;
    c::expand_values(&bytes[c::OFF_Y1..c::OFF_INACTIVE],&mut y1)?;
    let v=View{variant:Variant::S2,semantic:&semantic,y1:&y1,
        inactive:E::from_le_bytes(&bytes[c::OFF_INACTIVE..c::OFF_INACTIVE+32]).ok_or(Error::Parse)?,
        round0:&bytes[c::OFF_ROUND0..c::OFF_FOLDED_ROOT],
        folded_root:Some(bytes[c::OFF_FOLDED_ROOT..c::OFF_FOLDED_ROOT+32].try_into().map_err(|_|Error::Parse)?),
        round1:&bytes[c::OFF_ROUND1..c::OFF_FINAL],final_message:&bytes[c::OFF_FINAL..c::OFF_OPENINGS],query_bytes:&[]};
    let mut g=[E::ZERO;29];let p=Prepared::from_point(public,&v,hash,&mut g)?;
    let w=PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;
    if hiding_rank(ranks(&w,&w.materialize(p.kappa),p.gamma,p.alpha,&p.queries)){Ok(())}else{Err(Error::Rejected)}
}
fn dense_rank(mut m:Vec<Vec<K>>)->usize{
    let mut rank=0;let cols=m[0].len();
    for j in 0..cols{
        let Some(i)=(rank..m.len()).find(|&i|m[i][j]!=K::ZERO)else{continue};
        m.swap(i,rank);let(top,rest)=m.split_at_mut(rank+1);let p=&mut top[rank];let iv=p[j].try_inv().unwrap();
        for x in &mut p[j..]{*x=x.mul(iv);}
        for row in rest{let x=row[j];if x==K::ZERO{continue;}for k in j..cols{row[k]=row[k].sub(x.mul(p[k]));}}
        rank+=1;
    }rank
}
// Direct check of the complete additive mask round map, including the initial
// mask sum, and the separate D(alpha),G(alpha) terminal constraints.
pub fn round_ranks(alpha:&[E;10])->[usize;3]{
    let mut rounds=Vec::new();
    let coefficient=|i:usize,j:usize,r:usize,k:usize|{
        if i<r {if k==0{alpha[i].pow(j as u64).mul_m31(M31(1<<(9-r)))}else{E::ZERO}}
        else if i==r {if j==k{E::ONE.mul_m31(M31(1<<(9-r)))}else{E::ZERO}}
        else if k==0 {E::ONE.mul_m31(M31((if j==0{2}else{1})*(1<<(8-r))))}else{E::ZERO}
    };
    pair(&mut rounds,(0..560).map(|j|{
        let value=E::ONE.mul_m31(M31(512*if j%28==0{2}else{1}));
        if j<280{value.mul(E::V)}else{value}
    }).collect());
    for r in 0..10{for k in 0..28{
        pair(&mut rounds,(0..560).map(|j|{
            let x=coefficient((j%280)/28,j%28,r,k);if j<280{x.mul(E::V)}else{x}
        }).collect());
    }}
    let mut terminal=Vec::new();
    for lane in 0..2{
        pair(&mut terminal,(0..560).map(|j|{
            if j/280==lane{alpha[(j%280)/28].pow((j%28)as u64)}else{E::ZERO}
        }).collect());
    }
    let r=dense_rank(rounds.clone());let f=dense_rank(terminal.clone());rounds.extend(terminal);
    [r,f,dense_rank(rounds)]
}
