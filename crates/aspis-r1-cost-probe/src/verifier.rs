//! UNPROVED R1 COST PROBE. Two-transaction verifier shape; no production use.
use aspis_core::r0::CodeField;
use alloc::{boxed::Box,vec::Vec};
use aspis_core::{Digest32,field::{WideExact as E,QM31 as K,M31},circle::SecureCirclePoint,r0::{domain,merkle}};
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::{transport::Variant,weights::{Weights,field,powers,QUARTER},transcript::Transcript};

pub const SEMANTIC_BYTES:usize=12903+29*32;
pub const HEADER:usize=16;
#[cfg(not(feature = "private-leaf-salts"))]
pub const INITIAL_QUERY_BYTES:usize=480+128+2*6*7*32;
#[cfg(feature = "private-leaf-salts")]
pub const INITIAL_QUERY_BYTES:usize=480+128+64+2*6*7*32;
#[cfg(not(feature = "private-leaf-salts"))]
pub const SECOND_QUERY_BYTES:usize=4*32+6*7*32;
#[cfg(feature = "private-leaf-salts")]
pub const SECOND_QUERY_BYTES:usize=4*32+32+6*7*32;
pub const CHECKPOINT_FIXED:usize=16+32*3+64+32*4+16+88+160+64+32*2+16+32;
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Error { Parse,Semantic,Transcript,Relation,Merkle,Query,Checkpoint,Allocation,
    /// Host prover only (LOG D38.3): this attempt's challenges fail the public
    /// P_R1 check. Carries no challenge and no conjunct.
    #[cfg(feature="prover")] Rejected,
    /// Host prover only (D38.3): all N = 8 attempts were rejected; nothing is published.
    #[cfg(feature="prover")] AttemptsExhausted,
    /// Host prover only: the operating-system entropy source failed.
    #[cfg(feature="prover")] Entropy }
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum Phase { Parsed,Semantic,SemanticPart(u8),Prepare,CheckpointRead,Merkle(usize),Query(usize),QueryPart(usize,u8),CheckpointWrite,Relation,Final }
pub type Observer=Option<fn(Phase)>;
fn mark(obs:Observer,p:Phase) { if let Some(f)=obs {f(p);} }
pub fn checkpoint_size(v:Variant)->usize {CHECKPOINT_FIXED+16*v.final_len()}

pub struct View<'a> {
    pub variant:Variant,pub semantic:&'a[u8],pub y1:&'a[u8],pub inactive:E,
    pub round0:&'a[u8],pub folded_root:Option<&'a[u8;32]>,pub round1:&'a[u8],
    pub final_message:&'a[u8],pub query_bytes:&'a[u8],
}
fn echeck(b:&[u8],k:bool)->Result<(),Error> {
    for c in b.chunks_exact(32) {let Some(x)=E::from_le_bytes(c) else {return Err(Error::Parse)};if k&&x.c1()!=K::ZERO {return Err(Error::Parse);}}
    Ok(())
}
impl<'a> View<'a> {
    /// Length of the retired eight-way stored proof for `v` (124,343 bytes for
    /// S2). A layout figure only: the adopted stored length is `PROOF_BYTES`.
    pub fn eight_way_proof_bytes(v:Variant)->usize {HEADER+SEMANTIC_BYTES+29*32+32+7*32+if v.folds()==2 {32+7*32}else{0}+v.final_len()*32+17*(INITIAL_QUERY_BYTES+if v.folds()==2 {SECOND_QUERY_BYTES}else{0})}
}

pub struct Prepared {
    pub variant:Variant,pub roots:[[u8;32];2],pub gamma:E,pub kappa:E,pub alpha:[E;2],pub rho:K,
    pub queries:[u32;17],pub point_alpha:Option<Box<[E;10]>>,pub semantic_alpha:[K;10],pub z:[SecureCirclePoint;2],pub claim:E,pub state:[u8;32],
}
fn horner_claim(kappa:E,parts:[E;7])->E {
    for i in 0..7 {crate::trace::value(14,i,parts[i]);}
    let mut claim=parts[6];
    for i in (0..6).rev() {claim=claim.mul(kappa).add(parts[i]);}
    crate::trace::value(14,7,claim);
    claim
}
fn prepared_claim_dot<H:Digest32>(sem:&crate::r1_semantic::Verified<H>,y1:&[u8],g:&[E;29],point:usize)->Result<E,Error> {
    let mut dot=crate::fast_pairing::EbyKDot::new();
    for l in 0..29 {
        let scalar=match point {0..=2=>sem.claims[point][l],3=>sem.extra[l],4=>sem.before_z1[l],_=>field(y1,l).c0()};
        dot.push(g[l],scalar).map_err(|_|Error::Parse)?;
    }
    Ok(dot.finish())
}
fn prepared_claim<H:Digest32>(sem:&crate::r1_semantic::Verified<H>,y1:&[u8],inactive:E,g:&[E;29],kappa:E)->Result<E,Error> {

        let mut parts=[E::ZERO;7];parts[0]=inactive;
        for point in 0..6 {
            parts[point+1]=prepared_claim_dot(sem,y1,g,point)?;
        }
        Ok(horner_claim(kappa,parts))
}

/// The second folding challenge: with two folds, row 30 over the folded root followed by the second round
/// message; with one fold, zero and no transcript row.
#[inline(never)]
fn second_alpha<H:Digest32>(t:&mut Transcript<H>,v:&View<'_>)->E {
    if v.variant.folds()==2 {
        let mut bytes=Vec::with_capacity(32+224);bytes.extend_from_slice(v.folded_root.unwrap());bytes.extend_from_slice(v.round1);
        t.scalar(30,&bytes,false)
    } else {
        E::ZERO
    }
}
impl Prepared {
    #[inline(never)]
    pub fn new<H:Digest32>(sem:&crate::r1_semantic::Verified<H>,v:&View<'_>,hash:H,g:&mut [E;29])->Result<Box<Self>,Error> {
        let mut t=Transcript::new(hash,sem.transcript.state(),v.variant);
        let gamma=t.scalar(27,v.y1,true);
        let kappa=t.scalar(28,&v.inactive.to_le_bytes(),false);
        let alpha0=t.scalar(29,v.round0,false);
        let alpha=[alpha0,second_alpha(&mut t,v)];
        let row:u8=if v.variant.folds()==2 {31} else {30};
        let queries=t.queries(row,v.final_message)?;
        let rho=t.scalar_k(row+1,&[]);
        // Reuse this caller-owned scratch array in tx1; it is never serialized.
        *g=powers::<29>(gamma);
        let claim=prepared_claim(sem,v.y1,v.inactive,g,kappa)?;
        Ok(Box::new(Self{variant:v.variant,roots:sem.roots,gamma,kappa,alpha,rho,queries,point_alpha:None,semantic_alpha:sem.alpha,z:sem.z,claim,state:t.state}))
    }
}
pub struct Accumulator { pub weights:Vec<K>,pub rhs:E,pub power:K,pub next:usize }
impl Accumulator {
    pub fn new(v:Variant)->Result<Self,Error> {Ok(Self{weights:aspis_core::r0::heap::filled(v.final_len(),K::ZERO).map_err(|_|Error::Allocation)?,rhs:E::ZERO,power:K::ONE,next:0})}
}

pub fn four_dots(q:&[u8],g:&[E;29])->[E;4] {
    core::array::from_fn(|s| {
        let mut a=E::ZERO;
        for l in 0..26 {a=a.add(g[l].mul_m31(M31::from_le_bytes(q[s*120+l*4..s*120+l*4+4].try_into().unwrap()).unwrap()));}
        a=a.add(g[28].mul_qm31(K::from_le_bytes(&q[s*120+104..s*120+120]).unwrap()));
        for l in 0..2 {a=a.add(g[l+26].mul_qm31(K::from_le_bytes(&q[480+s*32+l*16..480+s*32+l*16+16]).unwrap()));}
        a
    })
}
pub fn circle_fold(alpha:E,u:usize,a:[E;4])->E {
    let p=crate::fast_domain::fibre_point(domain::FibreIndex::new(u).unwrap());
    let ix=p.x.inv();let iy=p.y.inv();let [a,b,c,d]=a;
    let h0=a.add(b).add(c).add(d).mul_m31(QUARTER);
    let h1=a.sub(b).sub(c).add(d).mul_m31(QUARTER.mul(iy));
    let h2=a.add(b).sub(c).sub(d).mul_m31(QUARTER.mul(ix));
    let h3=a.sub(b).add(c).sub(d).mul_m31(QUARTER.mul(ix).mul(iy));
    h0.add(alpha.mul(h1.add(alpha.mul(h2.add(alpha.mul(h3))))))
}
pub fn line_fold(alpha:E,v:usize,a:[E;4])->E {
    let x=crate::fast_domain::line_node(domain::FibreIndex::new(4*v).unwrap());
    let y=crate::fast_domain::line_node(domain::FibreIndex::new(4*v+3).unwrap());
    let z=x.mul(x).double().sub(M31::ONE);
    let half=M31(1073741824);
    let [a,b,c,d]=a;
    let h0=a.add(b).add(c).add(d).mul_m31(QUARTER);
    let h2=a.add(b).sub(c).sub(d).mul_m31(QUARTER.mul(z.inv()));
    let c0=a.sub(b).mul_m31(half.mul(x.inv()));
    let c1=d.sub(c).mul_m31(half.mul(y.inv()));
    let h1=c0.add(c1).mul_m31(half);
    let h3=c0.sub(c1).mul_m31(half.mul(z.inv()));
    h0.add(alpha.mul(h1.add(alpha.mul(h2.add(alpha.mul(h3))))))
}
/// The five base-field denominators used to fold one sampled query: circle
/// x/y, followed by line x/y/z. Their inverses are batch-computed once per
/// transaction so each query avoids five independent field inversions.
struct QueryGeometry { start:usize, inverses:Vec<[M31;5]>, line_z:Vec<M31> }

#[inline(always)]
fn batch_prefix_products(flat:&[M31])->(Vec<M31>,M31) {
    let mut prefixes=Vec::with_capacity(flat.len());
    let mut product=M31::ONE;
    let mut index=0;
    while index<flat.len() {
        let value=flat[index];
        prefixes.push(product);
        product=product.mul(value);
        index+=1;
    }
    (prefixes,product)
}

/// The backward pass of the batch inversion: entry `i` is the inverse of `flat[i]`, from the inverse of the product
/// of all entries and the prefix products.
#[inline(always)]
fn batch_suffix_inverses(flat:&[M31],prefixes:&[M31],product:M31)->Vec<M31> {
    let mut suffix_inverse=product.inv();
    let mut flat_inverse=Vec::with_capacity(flat.len());
    flat_inverse.resize(flat.len(),M31::ZERO);
    let mut i=flat.len();
    while i>0 {
        i-=1;
        flat_inverse[i]=suffix_inverse.mul(prefixes[i]);
        suffix_inverse=suffix_inverse.mul(flat[i]);
    }
    flat_inverse
}

/// The five inverses of each query, in query order, taken from the flat vector.
#[inline(always)]
fn group_inverses(flat_inverse:&[M31],count:usize)->Vec<[M31;5]> {
    let mut inverses=Vec::with_capacity(count);
    let mut i=0;
    while i<count {
        inverses.push([flat_inverse[5*i],flat_inverse[5*i+1],flat_inverse[5*i+2],flat_inverse[5*i+3],flat_inverse[5*i+4]]);
        i+=1;
    }
    inverses
}

impl QueryGeometry {
    fn for_range(queries:&[u32;17],start:usize,end:usize)->Result<Self,Error> {
        if start>end||end>queries.len(){return Err(Error::Query);}
        let mut line_z_values=Vec::with_capacity(end-start);
        let mut flat=Vec::with_capacity((end-start)*5);
        for &query in &queries[start..end] {
            let u=query as usize;
            let fibre=domain::FibreIndex::new(u).map_err(|_|Error::Query)?;
            let domain::Point{x:circle_x,y:circle_y}=crate::fast_domain::fibre_point(fibre);
            let line_x=crate::fast_domain::line_node(domain::FibreIndex::new(u/4*4).map_err(|_|Error::Query)?);
            let line_y=crate::fast_domain::line_node(domain::FibreIndex::new(u/4*4+3).map_err(|_|Error::Query)?);
            let line_z=line_x.mul(line_x).double().sub(M31::ONE);
            let values=[circle_x,circle_y,line_x,line_y,line_z];
            if circle_x==M31::ZERO||circle_y==M31::ZERO||line_x==M31::ZERO||line_y==M31::ZERO||line_z==M31::ZERO {return Err(Error::Query);}
            flat.extend_from_slice(&values);
            line_z_values.push(line_z);
        }
        if flat.is_empty(){return Ok(Self{start,inverses:Vec::new(),line_z:line_z_values});}
        // Standard prefix-product/backward batch inversion. The only `inv`
        // in this routine is applied to the product of all nonzero entries.
        let (prefixes,product)=batch_prefix_products(&flat);
        let flat_inverse=batch_suffix_inverses(&flat,&prefixes,product);
        let inverses=group_inverses(&flat_inverse,line_z_values.len());
        Ok(Self{start,inverses,line_z:line_z_values})
    }
    #[inline(always)]
    fn for_query(&self,index:usize)->&[M31;5] {&self.inverses[index-self.start]}
}
#[cfg(test)]
mod for_range_tests {
    use super::*;
    /// The pinned backward pass of `for_range` (reversed range iterator), verbatim, as the oracle.
    fn backward_pinned(flat:&[M31],prefixes:&[M31],product:M31)->Vec<M31> {
        let mut suffix_inverse=product.inv();
        let mut flat_inverse=Vec::with_capacity(flat.len());
        flat_inverse.resize(flat.len(),M31::ZERO);
        for i in (0..flat.len()).rev() {
            flat_inverse[i]=suffix_inverse.mul(prefixes[i]);
            suffix_inverse=suffix_inverse.mul(flat[i]);
        }
        flat_inverse
    }
    #[test]
    fn for_range_inverses_equal_the_pinned_backward_pass() {
        let mut state=0x9e37_79b9_7f4a_7c15u64;
        for case in 0..200 {
            let mut queries=[0u32;17];
            for q in queries.iter_mut() {state^=state<<13;state^=state>>7;state^=state<<17;*q=(state%(1<<18)) as u32;}
            for (start,end) in [(0usize,22usize),(0,10),(10,17),(5,5)] {
                let g=match QueryGeometry::for_range(&queries,start,end) {Ok(g)=>g,Err(_)=>continue};
                let mut flat=Vec::new();
                for &query in &queries[start..end] {
                    let u=query as usize;
                    let domain::Point{x,y}=crate::fast_domain::fibre_point(domain::FibreIndex::new(u).unwrap());
                    let lx=crate::fast_domain::line_node(domain::FibreIndex::new(u/4*4).unwrap());
                    let ly=crate::fast_domain::line_node(domain::FibreIndex::new(u/4*4+3).unwrap());
                    flat.extend_from_slice(&[x,y,lx,ly,lx.mul(lx).double().sub(M31::ONE)]);
                }
                if flat.is_empty() {assert!(g.inverses.is_empty());continue;}
                let (prefixes,product)=batch_prefix_products(&flat);
                let expect=backward_pinned(&flat,&prefixes,product);
                assert_eq!(g.inverses.len(),end-start);
                for i in 0..g.inverses.len() {for j in 0..5 {assert_eq!(g.inverses[i][j],expect[5*i+j],"case {case}");}}
            }
        }
    }
}
#[inline(always)]
fn circle_fold_with_inverses(alpha:E,a:[E;4],inverse:&[M31;5])->E {
    let [ix,iy,_,_,_]=*inverse;let [a,b,c,d]=a;
    let h0=a.add(b).add(c).add(d).mul_m31(QUARTER);
    let h1=a.sub(b).sub(c).add(d).mul_m31(QUARTER.mul(iy));
    let h2=a.add(b).sub(c).sub(d).mul_m31(QUARTER.mul(ix));
    let h3=a.sub(b).add(c).sub(d).mul_m31(QUARTER.mul(ix).mul(iy));
    h0.add(alpha.mul(h1.add(alpha.mul(h2.add(alpha.mul(h3))))))
}
#[inline(always)]
fn line_fold_with_inverses(alpha:E,a:[E;4],inverse:&[M31;5])->E {
    let [_,_,ix,iy,iz]=*inverse;let half=M31(1073741824);let [a,b,c,d]=a;
    let h0=a.add(b).add(c).add(d).mul_m31(QUARTER);
    let h2=a.add(b).sub(c).sub(d).mul_m31(QUARTER.mul(iz));
    let c0=a.sub(b).mul_m31(half.mul(ix));
    let c1=d.sub(c).mul_m31(half.mul(iy));
    let h1=c0.add(c1).mul_m31(half);
    let h3=c0.sub(c1).mul_m31(half.mul(iz));
    h0.add(alpha.mul(h1.add(alpha.mul(h2.add(alpha.mul(h3))))))
}
/// Transaction-local residues. At a group boundary each limb is <2^34.
/// Four products add at most 4*(P-1)^2; adding the retained folded residue
/// still fits u64 because 4*(P-1)^2+2^34 < 2^64. Flush after each four queries.
struct BatchedWeights { raw:Vec<[u64;4]>, terms:usize }
impl BatchedWeights {
    fn new(weights:&[K])->Result<Self,Error> {
        let mut raw=aspis_core::r0::heap::filled(weights.len(),[0u64;4]).map_err(|_|Error::Allocation)?;
        let mut index=0;
        while index<weights.len() {
            let w=weights[index];
            raw[index]=[w.c0.a.0 as u64,w.c0.b.0 as u64,w.c1.a.0 as u64,w.c1.b.0 as u64];
            index+=1;
        }
        Ok(Self{raw,terms:0})
    }
    #[inline(always)]
    fn push(&mut self,index:usize,power:K,basis:M31) {
        let flush=self.terms&3==3;
        update_residue_row(&mut self.raw[index],power,basis,flush);
    }

    fn value(&self,index:usize)->K {
        let [a,b,c,d]=self.raw[index];
        K{c0:aspis_core::field::CM31{a:M31::reduce_u64(a),b:M31::reduce_u64(b)},c1:aspis_core::field::CM31{a:M31::reduce_u64(c),b:M31::reduce_u64(d)}}
    }
    fn finish(&self,weights:&mut[K]) {let mut i=0;while i<weights.len(){weights[i]=self.value(i);i+=1;}}
}


#[inline(always)]
fn residue_limb_at(row:&[u64;4],index:usize)->u64 {row[index]}
#[inline(always)]
fn power_limb_at(limbs:&[u32;4],index:usize)->u32 {limbs[index]}
#[inline(always)]
fn update_residue_row(row:&mut [u64;4],power:K,basis:M31,flush:bool) {
    let limbs=[power.c0.a.0,power.c0.b.0,power.c1.a.0,power.c1.b.0];
    for j in 0..4 {
        let old=residue_limb_at(row,j);
        let limb=power_limb_at(&limbs,j);
        row[j]=old+u64::from(limb)*u64::from(basis.0);
    }
    if flush {
        for limb in row {*limb=(*limb&0x7fff_ffff)+(*limb>>31u32);}
    }
}

#[inline(never)]
pub fn accumulate(p:&Prepared,a:&mut Accumulator,index:usize,value:E) {
    let mut node=crate::fast_domain::line_node(domain::FibreIndex::new(if p.variant.folds()==1 {index}else{index/4*4}).unwrap());
    if p.variant.folds()==2 {for _ in 0..2 {node=node.mul(node).double().sub(M31::ONE);}}
    accumulate_with_node(p,a,node,value,None)
}
#[inline(never)]
fn accumulate_with_node(p:&Prepared,a:&mut Accumulator,mut node:M31,value:E,mut pending:Option<&mut BatchedWeights>) {
    let mut basis=[M31::ZERO;256];basis[0]=M31::ONE;let mut n=1;
    while n<a.weights.len() {for j in 0..n {basis[n+j]=basis[j].mul(node);} node=node.mul(node).double().sub(M31::ONE);n*=2;}
    for j in 0..a.weights.len() {
        if let Some(weights)=pending.as_deref_mut() {
            weights.push(j,a.power,basis[j]);
            #[cfg(feature="prover")] {a.weights[j]=weights.value(j);}
        } else {a.weights[j]=a.weights[j].add(a.power.mul_m31(basis[j]));}
        crate::trace::value(12,a.next*a.weights.len()+j,E::from_qm31(a.weights[j]));
        crate::trace::value(13,a.next*a.weights.len()+j,E::from_m31(basis[j]));
    }
    if let Some(weights)=pending {weights.terms+=1;}
    a.rhs=a.rhs.add(value.mul_qm31(a.power));crate::trace::value(11,a.next,a.rhs);
    a.power=a.power.mul(p.rho);a.next+=1;
}


#[inline(always)]
fn basis_at(basis:&[M31;256],index:usize)->M31 {basis[index]}
#[inline(always)]
fn accumulated_weight_at(weights:&[K],index:usize)->K {weights[index]}

#[inline(never)]
fn accumulate_batched_with_node(p:&Prepared,a:&mut Accumulator,mut node:M31,value:E,weights:&mut BatchedWeights) {
    let width=a.weights.len();
    let mut basis=[M31::ZERO;256];basis[0]=M31::ONE;let mut n=1;
    while n<width {for j in 0..n {basis[n+j]=basis[j].mul(node);} node=node.mul(node).double().sub(M31::ONE);n*=2;}
    for j in 0..width {
        weights.push(j,a.power,basis_at(&basis,j));
        #[cfg(feature="prover")] {a.weights[j]=weights.value(j);}
        crate::trace::value(12,a.next*width+j,E::from_qm31(accumulated_weight_at(&a.weights,j)));
        crate::trace::value(13,a.next*width+j,E::from_m31(basis_at(&basis,j)));
    }
    weights.terms+=1;
    a.rhs=a.rhs.add(value.mul_qm31(a.power));crate::trace::value(11,a.next,a.rhs);
    a.power=a.power.mul(p.rho);a.next+=1;
}

pub fn polynomial(bytes:&[u8],x:E)->E {let mut a=E::ZERO;let mut i=7;while i>0 {i-=1;a=a.mul(x).add(field(bytes,i));} a}
fn finish_relation_round(poly:&[u8],alpha:E,mut claim:E,round:usize)->Result<E,Error> {
        let lhs=field(poly,0).add(field(poly,4));let rhs=claim.mul_m31(QUARTER);
        crate::trace::value(15,3*round,lhs);crate::trace::value(15,3*round+1,rhs);
        if lhs!=rhs {return Err(Error::Relation);}
        claim=polynomial(poly,alpha);crate::trace::value(15,3*round+2,claim);
    Ok(claim)
}

fn finish_query_dot(final_message:&[u8],weights:&[K])->Result<E,Error> {
    let mut dot=crate::fast_pairing::EbyKDot::new();
    let mut j=0;
    while j<weights.len() {dot.push(field(final_message,j),weights[j]).map_err(|_|Error::Parse)?;j+=1;}
    Ok(dot.finish())
}

#[inline(never)]
pub fn finish_relation(v:&View<'_>,p:&Prepared,a:&Accumulator,obs:Observer)->Result<(),Error> {
    let mut claim=p.claim;
    claim=finish_relation_round(v.round0,p.alpha[0],claim,0)?;
    if p.variant.folds()==2 {claim=finish_relation_round(v.round1,p.alpha[1],claim,1)?;}
    let weights=Weights::new(p.variant,&p.semantic_alpha,&p.z)?;
    let pair=weights.pair(&p.alpha[..p.variant.folds()],v.final_message,p.kappa)?;
    crate::trace::value(16,0,pair);crate::trace::value(16,1,claim);
    if pair!=claim {return Err(Error::Relation);}
    mark(obs,Phase::Relation);
    let actual=finish_query_dot(v.final_message,&a.weights)?;
    crate::trace::value(17,0,actual);crate::trace::value(17,1,a.rhs);
    if a.next!=17||actual!=a.rhs {return Err(Error::Query);}
    mark(obs,Phase::Final);Ok(())
}

fn put(out:&mut Vec<u8>,x:E) {out.extend_from_slice(&x.to_le_bytes());}
fn put_k(out:&mut Vec<u8>,x:K) {let mut b=[0;16];x.write_le_bytes(&mut b);out.extend_from_slice(&b);}
pub fn checkpoint<H:Digest32>(p:&Prepared,a:&Accumulator,proof:&[u8],public:&[u8],hash:H)->Vec<u8> {
    let mut out=Vec::with_capacity(checkpoint_size(p.variant));
    out.extend_from_slice(b"R1P2CKP2");out.extend_from_slice(&[p.variant.tag(),a.next as u8,1,0,0,0,0,0]);
    out.extend_from_slice(&hash.digest(&[proof]));out.extend_from_slice(&hash.digest(&[public]));out.extend_from_slice(&p.state);
    for root in &p.roots {out.extend_from_slice(root);}
    for x in [p.gamma,p.kappa,p.alpha[0],p.alpha[1]] {put(&mut out,x);}
    put_k(&mut out,p.rho);
    for q in p.queries {out.extend_from_slice(&q.to_le_bytes());}
    for x in p.semantic_alpha {let mut b=[0;16];x.write_le_bytes(&mut b);out.extend_from_slice(&b);}
    for z in p.z {for x in [z.x,z.y] {let mut b=[0;16];x.write_le_bytes(&mut b);out.extend_from_slice(&b);}}
    for x in [p.claim,a.rhs] {put(&mut out,x);}
    put_k(&mut out,a.power);
    for &x in &a.weights {put_k(&mut out,x);}
    let sum=hash.digest(&[b"UNPROVED:R1:checkpoint",&out]);out.extend_from_slice(&sum);
    assert_eq!(out.len(),checkpoint_size(p.variant));out
}
struct Reader<'a>{bytes:&'a[u8],at:usize}
impl<'a> Reader<'a>{
    fn raw<const N:usize>(&mut self)->[u8;N] {let b=self.bytes[self.at..self.at+N].try_into().unwrap();self.at+=N;b}
    fn e(&mut self)->Result<E,Error>{E::from_le_bytes(&self.raw::<32>()).ok_or(Error::Checkpoint)}
    #[inline(always)]
    fn k(&mut self)->Result<K,Error>{K::from_le_bytes(&self.raw::<16>()).ok_or(Error::Checkpoint)}
}


#[inline(always)]
fn validate_checkpoint_queries(queries:&[u32;17])->Result<(),Error> {
    let mut i=0;
    while i<queries.len() {
        let q=queries[i];
        if q>=1<<24||queries[..i].contains(&q){return Err(Error::Checkpoint);}
        i+=1;
    }
    Ok(())
}

#[inline(always)]
fn read_checkpoint_weights(bytes:&[u8],mut at:usize,mut weights:Vec<K>)->Result<(Vec<K>,usize),Error> {
    for out in &mut weights {
        let mut reader=Reader{bytes,at};
        let value=reader.k()?;
        at=reader.at;
        *out=value;
    }
    Ok((weights,at))
}


#[inline(always)]
fn read_checkpoint_semantic_alpha(bytes:&[u8],at:usize)->Result<([K;10],usize),Error> {
    let mut r=Reader{bytes,at};
    let values=[
        r.k()?,
        r.k()?,
        r.k()?,
        r.k()?,
        r.k()?,
        r.k()?,
        r.k()?,
        r.k()?,
        r.k()?,
        r.k()?,
    ];
    Ok((values,r.at))
}

#[inline(never)]
pub fn resume<H:Digest32>(bytes:&[u8],proof:&[u8],public:&[u8],v:Variant,hash:H)->Result<(Box<Prepared>,Accumulator),Error> {
    if bytes.len()!=checkpoint_size(v)||&bytes[..8]!=b"R1P2CKP2"||bytes[8]!=v.tag()||bytes[9]>17||bytes[10]!=1||bytes[11..16].iter().any(|&b|b!=0) {return Err(Error::Checkpoint);}
    let end=bytes.len()-32;
    if bytes[16..48]!=hash.digest(&[proof])||bytes[48..80]!=hash.digest(&[public])||bytes[end..]!=hash.digest(&[b"UNPROVED:R1:checkpoint",&bytes[..end]]) {return Err(Error::Checkpoint);}
    let mut r=Reader{bytes,at:80};let state=r.raw();let roots=[r.raw(),r.raw()];
    let gamma=r.e()?;let kappa=r.e()?;let alpha=[r.e()?,r.e()?];let rho=r.k()?;
    let queries=[
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
        u32::from_le_bytes(r.raw()),
    ];
    validate_checkpoint_queries(&queries)?;
    let (semantic_alpha,at)=read_checkpoint_semantic_alpha(bytes,r.at)?;
    r.at=at;
    let z=[SecureCirclePoint{x:r.k()?,y:r.k()?},SecureCirclePoint{x:r.k()?,y:r.k()?}];
    let claim=r.e()?;let rhs=r.e()?;let power=r.k()?;
    let weights=aspis_core::r0::heap::filled(v.final_len(),K::ZERO).map_err(|_|Error::Allocation)?;
    let (weights,at)=read_checkpoint_weights(bytes,r.at,weights)?;
    if at!=end {return Err(Error::Checkpoint);}
    Ok((Box::new(Prepared{variant:v,roots,gamma,kappa,alpha,rho,queries,point_alpha:None,semantic_alpha,z,claim,state}),Accumulator{weights,rhs,power,next:bytes[9] as usize}))
}

#[cfg(test)]
mod query_geometry_tests {
    use super::*;
    use aspis_core::field::{CM31,QM31,P};

    fn next(state:&mut u64)->u64 {
        *state=state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value=*state;
        value=(value^(value>>30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value=(value^(value>>27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value^(value>>31)
    }
    fn random_m31(state:&mut u64)->M31 {M31((next(state)%u64::from(P)) as u32)}
    fn random_e(state:&mut u64)->E {
        let mut scalar=||random_m31(state);
        let mut k=||QM31{c0:CM31{a:scalar(),b:scalar()},c1:CM31{a:scalar(),b:scalar()}};
        E::new(k(),k())
    }
    fn queries()->[u32;17] {core::array::from_fn(|i|((i*7919+12345)%262144) as u32)}

    #[test]
    fn batched_geometry_inverses_match_individual_inverses_for_ranges() {
        let queries=queries();
        for (start,end) in [(0,0),(0,1),(0,7),(7,17),(0,17),(5,19)] {
            let geometry=QueryGeometry::for_range(&queries,start,end).unwrap();
            assert_eq!(geometry.start,start);
            assert_eq!(geometry.inverses.len(),end-start);
            for index in start..end {
                let u=queries[index] as usize;
                let point=crate::fast_domain::fibre_point(domain::FibreIndex::new(u).unwrap());
                let line_x=crate::fast_domain::line_node(domain::FibreIndex::new(u/4*4).unwrap());
                let line_y=crate::fast_domain::line_node(domain::FibreIndex::new(u/4*4+3).unwrap());
                let line_z=line_x.mul(line_x).double().sub(M31::ONE);
                assert_eq!(*geometry.for_query(index),[point.x.inv(),point.y.inv(),line_x.inv(),line_y.inv(),line_z.inv()]);
            }
        }
    }

    #[test]
    fn batched_circle_and_line_folds_match_independent_reference() {
        let queries=queries();
        let geometry=QueryGeometry::for_range(&queries,0,17).unwrap();
        let mut state=0x243f_6a88_85a3_08d3;
        let max=E::from_limbs([P-1;8]).unwrap();
        for index in 0..17 {
            for case in 0..8 {
                let alpha=match case%4 {0=>E::ZERO,1=>E::ONE,2=>max,_=>random_e(&mut state)};
                let values=core::array::from_fn(|slot|match (case+slot)%4 {0=>E::ZERO,1=>E::ONE,2=>max,_=>random_e(&mut state)});
                let inverse=geometry.for_query(index);
                assert_eq!(circle_fold_with_inverses(alpha,values,inverse),circle_fold(alpha,queries[index] as usize,values),"circle index {index}, case {case}");
                assert_eq!(line_fold_with_inverses(alpha,values,inverse),line_fold(alpha,queries[index] as usize/4,values),"line index {index}, case {case}");
            }
        }
    }
}

#[cfg(test)]
mod batched_weight_tests {
    use super::*;
    #[test]
    fn bounded_rho_residues_match_all_canonical_prefixes() {
        let hi=M31(aspis_core::field::P-1);
        let max=K{c0:aspis_core::field::CM31{a:hi,b:hi},c1:aspis_core::field::CM31{a:hi,b:hi}};
        for power in [K::ZERO,K::ONE,max] {
            let mut reference=alloc::vec![max;64];let mut pending=BatchedWeights::new(&reference).unwrap();
            for _ in 0..17 {
                for j in 0..64 {
                    pending.push(j,power,hi);
                    reference[j]=reference[j].add(power.mul_m31(hi));
                    assert_eq!(pending.value(j),reference[j]);
                }
                pending.terms+=1;
            }
            let mut actual=alloc::vec![K::ZERO;64];pending.finish(&mut actual);assert_eq!(actual,reference);
        }
    }
}

// The adopted R1 verifier (PREREG-PROOF-SIZE-2, 2026-10-19): the compact
// binary-multiproof format of `crate::compact`. These are the only R1
// verification entrypoints of a default build.
#[path="candidate.rs"]
pub mod candidate;
pub use candidate::{parse_shape,tx1,tx2,tx2_authenticated};
/// The one stored proof length of the adopted format (57,607 bytes).
pub const PROOF_BYTES:usize=crate::compact::PROOF_BYTES;
/// The one stage-1 split of the adopted format (queries 0..10 in stage 1).
pub const SPLIT:usize=crate::compact::SPLIT;
const _:()=assert!(PROOF_BYTES==102039&&SPLIT==8);

// AUDIT ONLY: the retired eight-way verifier, for differential evidence on
// saved eight-way fixtures. Never in a prover or SBF build (lib.rs guards).
#[cfg(feature="audit-eight-way")]
#[path="eight_way.rs"]
pub mod eight_way;

/// Differential test of `echeck` against the frozen body (verifier.rs 39-42).
#[cfg(test)]
mod ok_or_explicit_match {
    extern crate std;
    use super::*;
    fn old(b:&[u8],k:bool)->Result<(),Error> {
        for c in b.chunks_exact(32) {let x=E::from_le_bytes(c).ok_or(Error::Parse)?;if k&&x.c1()!=K::ZERO {return Err(Error::Parse);}}
        Ok(())
    }
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    /// Little-endian 4-byte limbs, mostly canonical M31 values, with the edges 0, p - 1, p, p + 1 and 2^32 - 1;
    /// with probability 1/4 per 16-byte group the group is zero (so wide values with a zero high half occur).
    fn limbs(s: &mut u64, n: usize) -> std::vec::Vec<u8> {
        let mut out = std::vec::Vec::new();
        while out.len() < n {
            let zero = next(s) % 4 == 0;
            for _ in 0..4 {
                let v = if zero { 0 } else { match next(s) % 32 { 0 => 0, 1 => 0x7fff_fffe, 2 => 0x7fff_ffff, 3 => 0x8000_0000, 4 => u32::MAX, _ => (next(s) as u32) % 0x7fff_ffff } };
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out.truncate(n);
        out
    }
    #[test]
    fn same_result() {
        let mut s = 3u64;
        let mut seen = [0usize; 2];
        for n in 0..20_000 {
            let b = limbs(&mut s, 32 * (n % 9) + if n % 13 == 0 { 7 } else { 0 });
            for k in [false, true] {
                let r = echeck(&b, k);
                seen[r.is_ok() as usize] += 1;
                assert_eq!(r, old(&b, k));
            }
        }
        assert!(seen[0] > 1000 && seen[1] > 1000);
    }
}

/// Differential test of `polynomial` against the frozen body (verifier.rs 366).
#[cfg(test)]
mod counted_loop_form {
    use super::*;
    fn old(bytes:&[u8],x:E)->E {(0..7).rev().fold(E::ZERO,|a,i|a.mul(x).add(field(bytes,i)))}
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    fn wide(s: &mut u64) -> [u8; 32] {
        let mut b = [0u8; 32];
        for k in 0..4 { let v = (next(s) as u32) % 0x7fff_ffff; b[4 * k..4 * k + 4].copy_from_slice(&v.to_le_bytes()); }
        b
    }
    #[test]
    fn same_result() {
        let mut s = 29u64;
        for _ in 0..5_000 {
            let mut bytes = [0u8; 224];
            for i in 0..7 { bytes[32 * i..32 * i + 32].copy_from_slice(&wide(&mut s)); }
            let x = E::from_le_bytes(&wide(&mut s)).unwrap();
            assert_eq!(polynomial(&bytes, x), old(&bytes, x));
        }
    }
}

/// Differential test of `polynomial` against its frozen body (commit 3d700effcabe, verifier.rs 366) over the whole
/// range of the wide field: all eight limbs of every coefficient and of the point drawn (the test above draws only
/// the low four, so its high halves are zero). Also the inputs on which the frozen body panics (a coefficient with a
/// non-canonical limb, fewer than 224 bytes): the new body must panic with the same message. The frozen body is kept
/// verbatim; adapted only by its name.
#[cfg(test)]
mod differential_polynomial_full_range {
    extern crate std;
    use super::*;
    use aspis_core::field::P;

    fn frozen_polynomial(bytes:&[u8],x:E)->E {(0..7).rev().fold(E::ZERO,|a,i|a.mul(x).add(field(bytes,i)))}

    /// splitmix64 with a fixed seed.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
        /// A canonical limb: 0, 1, 2, p - 2 or p - 1 with probability 3/8, otherwise uniform below p.
        fn limb(&mut self) -> u32 {
            match self.next() % 8 {
                0 => 0,
                1 => 1,
                2 => [2, P - 2, P - 1][(self.next() % 3) as usize],
                _ => (self.next() % u64::from(P)) as u32,
            }
        }
        /// A canonical wide value over the whole range (all eight limbs drawn).
        fn wide(&mut self) -> E {
            E::from_limbs(core::array::from_fn(|_| self.limb())).unwrap()
        }
    }

    /// Eight little-endian limbs into 32 bytes.
    fn put(out: &mut [u8], limbs: [u32; 8]) {
        for (k, limb) in limbs.iter().enumerate() {
            out[4 * k..4 * k + 4].copy_from_slice(&limb.to_le_bytes());
        }
    }

    /// The panic message, or the value.
    fn outcome<T>(f: impl FnOnce() -> T) -> Result<T, std::string::String> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|payload| {
            if let Some(s) = payload.downcast_ref::<&str>() {
                std::string::String::from(*s)
            } else if let Some(s) = payload.downcast_ref::<std::string::String>() {
                s.clone()
            } else {
                std::string::String::from("non-string panic payload")
            }
        })
    }

    /// Seven coefficients: canonical limbs over the whole range.
    fn coefficients(rng: &mut Rng, length: usize) -> Vec<u8> {
        let mut out = alloc::vec![0u8; length.max(224)];
        for i in 0..7 {
            put(&mut out[32 * i..32 * i + 32], core::array::from_fn(|_| rng.limb()));
        }
        out.truncate(length);
        out
    }

    /// [value, panic]
    fn compare(bytes: &[u8], x: E, seen: &mut [usize; 2]) {
        let new = outcome(|| polynomial(bytes, x));
        assert_eq!(new, outcome(|| frozen_polynomial(bytes, x)), "bytes {bytes:?} x {x:?}");
        seen[usize::from(new.is_err())] += 1;
    }

    #[test]
    fn same_result_as_frozen_body_over_the_whole_range() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x9017_0000_0000_0010);
        let mut seen = [0usize; 2];
        let mut cases = 0usize;
        // Every coefficient zero, one, or all limbs p - 1 or p - 2, at the same edge points.
        let edges = [E::ZERO, E::ONE, E::from_limbs([P - 1; 8]).unwrap(), E::from_limbs([P - 2; 8]).unwrap(), E::from_limbs([0, 0, 0, 0, P - 1, 0, 0, 0]).unwrap()];
        for &c in &edges {
            for &x in &edges {
                let mut bytes = [0u8; 224];
                for i in 0..7 {
                    bytes[32 * i..32 * i + 32].copy_from_slice(&c.to_le_bytes());
                }
                compare(&bytes, x, &mut seen);
                cases += 1;
            }
        }
        // Lengths: one short (and shorter) panics in both; exact and longer read the first 224 bytes.
        for length in [0usize, 1, 32, 192, 223, 224, 225, 256] {
            let bytes = coefficients(&mut rng, length);
            compare(&bytes, rng.wide(), &mut seen);
            cases += 1;
        }
        // One non-canonical limb in one coefficient (each coefficient, low and high halves): panics in both.
        for i in 0..7 {
            for limb in [0usize, 3, 4, 7] {
                let mut bytes = coefficients(&mut rng, 224);
                let at = 32 * i + 4 * limb;
                bytes[at..at + 4].copy_from_slice(&[P, u32::MAX][(rng.next() % 2) as usize].to_le_bytes());
                compare(&bytes, rng.wide(), &mut seen);
                cases += 1;
            }
        }
        // Random coefficients and points over the whole range.
        for _ in 0..200_000 {
            let bytes = coefficients(&mut rng, 224);
            compare(&bytes, rng.wide(), &mut seen);
            cases += 1;
        }
        assert_eq!(cases, 5 * 5 + 8 + 7 * 4 + 200_000);
        assert_eq!(seen[1], 5 + 7 * 4, "{seen:?}");
        std::println!(
            "differential_polynomial_full_range: {cases} cases (value {}, panic in both {}), {} ms",
            seen[0],
            seen[1],
            start.elapsed().as_millis()
        );
    }
}

#[cfg(test)]
mod publication_batched_value_pin {
    extern crate std;
    use super::*;
    fn value_pinned(weights:&BatchedWeights,index:usize)->K {
        let [a,b,c,d]=weights.raw[index].map(M31::reduce_u64);
        K{c0:aspis_core::field::CM31{a,b},c1:aspis_core::field::CM31{a:c,b:d}}
    }
    impl BatchedWeights {
        fn finish_pinned(&self,weights:&mut[K]) {for (i,w) in weights.iter_mut().enumerate(){*w=self.value(i);}}
    }
    #[test]
    fn publication_batched_value_matches_pin() {
        let mut values = alloc::vec![[0;4],[u64::MAX;4],[0x7fff_ffff;4],[1<<34;4]];
        let mut state=0x8912_7364_1234_5678u64;
        for _ in 0..4096 {
            values.push(core::array::from_fn(|_| {state^=state<<13;state^=state>>7;state^=state<<17;state}));
        }
        let weights=BatchedWeights{raw:values,terms:0};
        for i in 0..weights.raw.len() { assert_eq!(weights.value(i),value_pinned(&weights,i)); }
        let mut new=alloc::vec![K::ONE;weights.raw.len()]; let mut old=new.clone();
        weights.finish(&mut new);weights.finish_pinned(&mut old);assert_eq!(new,old);
        for n in 0..4 {
            let weights=BatchedWeights{raw:alloc::vec![[1;4];n],terms:0};
            for length in 0..6 {
                let mut new=alloc::vec![K::ONE;length];let mut old=new.clone();
                let a=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||weights.finish(&mut new)));
                let b=std::panic::catch_unwind(std::panic::AssertUnwindSafe(||weights.finish_pinned(&mut old)));
                assert_eq!(a.is_err(),b.is_err());assert_eq!(new,old);
            }
        }
    }
}

#[cfg(test)]
mod publication_batched_update_pin {
    use super::*;
    fn pin_k(w:[u32;4])->K {K{c0:aspis_core::field::CM31{a:M31(w[0]),b:M31(w[1])},c1:aspis_core::field::CM31{a:M31(w[2]),b:M31(w[3])}}}
fn update_residue_row_pinned(row:&mut [u64;4],power:K,basis:M31,flush:bool) {
    let limbs=[power.c0.a.0,power.c0.b.0,power.c1.a.0,power.c1.b.0];
    for j in 0..4 {
        let old=residue_limb_at(row,j);
        let limb=power_limb_at(&limbs,j);
        row[j]=old+u64::from(limb)*u64::from(basis.0);
    }
    if flush {
        for limb in row {*limb=(*limb&0x7fff_ffff)+(*limb>>31);}
    }
}
    #[test]
    fn publication_batched_update_matches_pin() {
        let mut seed=0x4281_9872_aec9_1743u64;
        for _ in 0..4096 {
            let mut next=|| {seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);seed};
            let row=core::array::from_fn(|_|next()&((1u64<<34)-1));
            let power=pin_k(core::array::from_fn(|_|(next()%u64::from(aspis_core::field::P)) as u32));
            let basis=M31((next()%u64::from(aspis_core::field::P)) as u32);
            for flush in [false,true] {
                let mut new=row;let mut old=row;
                update_residue_row(&mut new,power,basis,flush);
                update_residue_row_pinned(&mut old,power,basis,flush);
                assert_eq!(new,old);
            }
        }
    }
}

impl Prepared {
    #[inline(never)]
    pub fn from_point<H:Digest32>(public:Public<'_>,v:&View<'_>,hash:H,g:&mut [E;29])->Result<Box<Self>,Error>{
        if v.semantic.len()!=SEMANTIC_BYTES {return Err(Error::Parse);}
        let end=SEMANTIC_BYTES-5-29*32;
        Self::from_point_split(public,&v.semantic[..end],&v.semantic[end..],v,hash,g)
    }
    #[inline(never)]
    pub fn from_point_split<H:Digest32>(public:Public<'_>,sem_prefix:&[u8],r26:&[u8],v:&View<'_>,hash:H,g:&mut [E;29])->Result<Box<Self>,Error>{
        use crate::r1_wire as wire;
        use crate::sampler::{circle_sample,CircleRow};
        let end=SEMANTIC_BYTES-5-29*32;
        if sem_prefix.len()!=end || r26.len()!=5+29*32 {return Err(Error::Parse);}
        let (point,values,mut state)=crate::point_verify::read_state(public,sem_prefix,hash).map_err(|_|Error::Semantic)?;
        let end25=5+116*32;
        let r25=&sem_prefix[end-end25..end];
        let endpoint=wire::parse_record(26,r26).map_err(|_|Error::Semantic)?;
        let mut sample=|row:u8,framed:&[u8],kind:CircleRow| {
            let absorbed=hash.digest(&[&state,&[0,0xa0+row],framed]);
            state=hash.digest(&[&absorbed,&[2]]);
            circle_sample(&hash.digest(&[&absorbed,&[1]]),kind)
        };
        let z=[sample(25,r25,CircleRow::First),sample(26,r26,CircleRow::Second)];
        if z[0]==z[1] {return Err(Error::Semantic);}
        let roots=[sem_prefix[..32].try_into().unwrap(),sem_prefix[47..79].try_into().unwrap()];
        let mut t=Transcript::new(hash,state,v.variant);
        let gamma=t.scalar(27,v.y1,true);
        let kappa=t.scalar(28,&v.inactive.to_le_bytes(),false);
        let alpha0=t.scalar(29,v.round0,false);
        let alpha=[alpha0,second_alpha(&mut t,v)];
        let row:u8=if v.variant.folds()==2 {31} else {30};
        let queries=t.queries(row,v.final_message)?;
        let rho=t.scalar_k(row+1,&[]);
        // Reuse this caller-owned scratch array in tx1; it is never serialized.
        *g=powers::<29>(gamma);

        let mut parts=[E::ZERO;7];
        parts[0]=v.inactive;
        for row in 0..4 {
            let mut acc = values[29*row];
            for j in 1..29 { acc = acc.add(g[j].mul(values[29*row+j])); }
            parts[1+row] = acc;
        }
        for (i,bytes) in [endpoint,v.y1].into_iter().enumerate() {
            let mut acc = E::from_qm31(field(bytes,0).c0());
            for j in 1..29 { acc = acc.add(g[j].mul_qm31(field(bytes,j).c0())); }
            parts[5+i] = acc;
        }
        let claim=horner_claim(kappa,parts);
        Ok(Box::new(Self{variant:v.variant,roots,gamma,kappa,alpha,rho,queries,point_alpha:Some(Box::new(point)),semantic_alpha:point.map(|x|x.c0()),z,claim,state:t.state}))
    }
}
