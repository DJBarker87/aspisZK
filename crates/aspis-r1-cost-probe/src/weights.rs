//! UNPROVED COST PROBE. Seven coefficient functionals and their dual folds.
use alloc::{boxed::Box,vec::Vec};
use aspis_core::{field::{QM31 as K,WideExact as E,M31},circle::SecureCirclePoint};
use crate::{transport::{Variant,TAU},verifier::Error};
pub const QUARTER:M31=M31(536870912);
pub const PERM:[usize;4]=[0,3,2,1];
pub fn powers<const N:usize>(x:E)->[E;N]{
 let mut out=[E::ZERO;N];
 let mut p=E::ONE;
 let mut i=0usize;
 while i<N {
  out[i]=p;
  i+=1;
  if i==N { return out; }
  p=if i==1 { x } else { p.mul(x) };
 }
 out
}
pub fn kpowers<const N:usize>(x:K)->[K;N]{
 let mut out=[K::ZERO;N]; let mut p=K::ONE;
 for i in 0..N { out[i]=p; p=p.mul(x); }
 out
}
pub fn double(x:K)->K { x.mul(x).add(x.mul(x)).sub(K::ONE) }
pub fn field(bytes:&[u8],i:usize)->E { E::from_le_bytes(&bytes[i*32..(i+1)*32]).unwrap() }

// Exact S2 coefficient-to-row inactive classification, in first-occurrence order.
// Exhaustive table correspondence is checked against Variant::row and raw(0, _).
const S2_INACTIVE_GROUPS:[u8;64]=[0,1,2,3,4,5,5,6,4,5,5,5,7,7,7,7,7,7,7,4,4,5,5,6,4,5,5,5,7,7,7,4,7,7,7,7,4,5,5,5,4,5,5,5,8,9,10,8,11,2,2,10,4,5,5,6,4,5,5,6,7,7,7,7];
const S2_INACTIVE_MASKS:[u16;12]=[32769,49217,49280,16448,32767,16383,49151,65535,49152,57344,49216,33024];

#[inline(never)]
fn s2_grouped_inactive_pair(f:&[u8],low:&[E;16])->E {
    let mut coefficients=[E::ZERO;12];
    for j in 0..64 {
        let group=S2_INACTIVE_GROUPS[j] as usize;
        coefficients[group]=coefficients[group].add(field(f,j));
    }
    let mut pair=E::ZERO;
    for group in 0..12 {
        let mut weight=E::ZERO;
        for bit in 0..16 {
            let challenge=low[bit];
            if S2_INACTIVE_MASKS[group]&(1<<bit)!=0 {weight=weight.add(challenge);}
        }
        pair=pair.add(coefficients[group].mul(weight));
    }
    pair
}

/// Contract the inactive row after combining coefficients with the same
/// sixteen-entry inactive mask. The zero mask is retained as a group; its
/// subset weight is zero, matching the ungrouped sum.
#[inline(never)]
fn grouped_inactive_pair(weights:&Weights,f:&[u8],low:&[E;16])->E {
    if weights.variant==Variant::S2 && f.len()==64*32 {return s2_grouped_inactive_pair(f,low);}
    let mut group_masks=[0u16;64];
    let mut group_coefficients=[E::ZERO;64];
    let mut groups=0;
    for j in 0..f.len()/32 {
        let mut mask=0u16;
        for s in 0..16 {if weights.raw(0,16*j+s)==K::ONE {mask|=1<<s;}}
        let coefficient=field(f,j);
        let mut group=0;
        while group<groups && group_masks[group]!=mask {group+=1;}
        if group==groups {group_masks[group]=mask;groups+=1;}
        group_coefficients[group]=group_coefficients[group].add(coefficient);
    }
    let mut pair=E::ZERO;
    for group in 0..groups {
        let mask=group_masks[group];
        let mut weight=E::ZERO;
        for s in 0..16 {
            let challenge=low[s];
            if mask&(1<<s)!=0 {weight=weight.add(challenge);}
        }
        pair=pair.add(group_coefficients[group].mul(weight));
    }
    pair
}

/// Build the four two-fold Libra dual weights without per-cell exponentiation.
#[inline(never)]
fn twofold_libra_weights(low:&[E;16],extra:[K;2])->[E;4] {
    let mut powers=[[K::ZERO;28];2];
    for side in 0..2 {
        let mut power=K::ONE;
        for index in 0..28 { powers[side][index]=power; power=power.mul(extra[side]); }
    }
    let mut out=[E::ZERO;4];
    for j in 0..4 {
        let mut weight=E::ZERO;
        for s in 0..16 {
            let index=16*j+s;
            if index<56 { weight=weight.add(low[s].mul_qm31(powers[index/28][index%28])); }
        }
        out[j]=weight;
    }
    out
}

/// Exact factorization of the existing 56-entry Libra row into two 28-entry
/// geometric runs. The 16-entry low tensor is a product of two four-entry
/// tensors; the only cut blocks have lengths 12 and 4 (28 = 16 + 12).
#[inline(never)]
fn factored_s2_libra_weights(ap0:&[E;4],ap1:&[E;4],extra:[K;2])->[E;4] {
    let mut libra_w=[E::ZERO;4];
    for side in 0..2 {
        let q0=K::ONE;
        let q1=q0.mul(extra[side]);
        let q2=q1.mul(extra[side]);
        let q3=q2.mul(extra[side]);
        let _q4=q3.mul(extra[side]);
        let q=[q0,q1,q2,q3];
        let q4=q[2].square();let q8=q4.square();let q12=q8.mul(q4);let q16=q8.square();
        let low=Weights::scalar_factor(&q,ap0);
        let high_powers=[K::ONE,q4,q8,q12];
        let term0=ap1[PERM[0]].mul_qm31(high_powers[0]).mul_m31(QUARTER);
        let term1=ap1[PERM[1]].mul_qm31(high_powers[1]).mul_m31(QUARTER);
        let term2=ap1[PERM[2]].mul_qm31(high_powers[2]).mul_m31(QUARTER);
        let term3=ap1[PERM[3]].mul_qm31(high_powers[3]).mul_m31(QUARTER);
        let terms=[term0,term1,term2,term3];
        let first2=terms[0].add(terms[1]);let first3=first2.add(terms[2]);let all=first3.add(terms[3]);
        if side==0 {
            libra_w[0]=low.mul(all);
            libra_w[1]=low.mul(first3).mul_qm31(q16);
        } else {
            libra_w[1]=libra_w[1].add(low.mul(ap1[PERM[3]].mul_m31(QUARTER)));
            libra_w[2]=low.mul(all).mul_qm31(q4);
            libra_w[3]=low.mul(first2).mul_qm31(q16.mul(q4));
        }
    }
    libra_w
}

fn shared_two_point_guard(w:&Weights,folds:usize)->bool {
    w.variant==Variant::S2 && folds==2 && w.factors[0][2]==w.factors[2][2] && w.factors[0][3]==w.factors[2][3]
 }
fn push_byte_products(pair:&mut crate::fast_pairing::EbyKDot,f:&[u8],scratch:&[K],n:usize)->Result<(),Error>{
  for j in 0..n { match pair.push(field(f,j),scratch[j]) { Ok(()) => {}, Err(_) => return Err(Error::Parse) } }
  Ok(())
 }
fn partial_dot(f:&[u8],common:&[K;16],s:usize)->Result<E,Error>{
  let mut dot=crate::fast_pairing::EbyKDot::new();
  for j in 0..16 { match dot.push(field(f,16*s+j),common[j]) { Ok(()) => {}, Err(_) => return Err(Error::Parse) } }
  Ok(dot.finish())
 }
fn high_dot(partials:&[E;4],coeffs:&[K;4])->Result<E,Error>{
  let mut high=crate::fast_pairing::EbyKDot::new();
  for s in 0..4 { match high.push(partials[s],coeffs[s]) { Ok(()) => {}, Err(_) => return Err(Error::Parse) } }
  Ok(high.finish())
 }
fn process_regular_kinds(w:&Weights,shared_two_point:bool,alpha:&[E],f:&[u8],folds:usize,n:usize,
     ap0:&[E;4],ap1:&[E;4],scratch:&mut Vec<K>,parts:&mut [E;7])->Result<(),Error>{
  if !shared_two_point { process_kind(w,1,alpha,f,folds,n,ap0,ap1,scratch,parts)?; }
  process_kind(w,2,alpha,f,folds,n,ap0,ap1,scratch,parts)?;
  if !shared_two_point { process_kind(w,3,alpha,f,folds,n,ap0,ap1,scratch,parts)?; }
  process_kind(w,5,alpha,f,folds,n,ap0,ap1,scratch,parts)?;
  process_kind(w,6,alpha,f,folds,n,ap0,ap1,scratch,parts)?;
  Ok(())
 }
fn shared_partials(f:&[u8],common:&[K;16])->Result<[E;4],Error>{
  let mut partials=[E::ZERO;4];
  for s in 0..4 { partials[s]=partial_dot(f,common,s)?; }
  Ok(partials)
 }
fn shared_high(partials:&[E;4],w:&Weights,ap0:&[E;4],ap1:&[E;4],parts:&mut [E;7])->Result<(),Error>{
  let high0=high_dot(partials,&w.factors[0][4])?;
  let scale0=Weights::scalar_factor(&w.factors[0][0],ap0)
    .mul(Weights::scalar_factor(&w.factors[0][1],ap1));
  parts[1]=scale0.mul(high0);
  let high2=high_dot(partials,&w.factors[2][4])?;
  let scale2=Weights::scalar_factor(&w.factors[2][0],ap0)
    .mul(Weights::scalar_factor(&w.factors[2][1],ap1));
  parts[3]=scale2.mul(high2);
  Ok(())
 }
fn process_kind(w:&Weights,kind:usize,alpha:&[E],f:&[u8],folds:usize,n:usize,
     ap0:&[E;4],ap1:&[E;4],scratch:&mut Vec<K>,parts:&mut [E;7])->Result<(),Error>{
  if w.variant==Variant::D && kind<4 {
   parts[kind]=w.dense_point_pair(kind,alpha,f)?;
  } else {
   let k=if kind<4 {kind-1}else{kind-2};
   w.tensor(k,folds,scratch);
   let mut scale=Weights::scalar_factor(&w.factors[k][0],ap0);
   if folds==2 {scale=scale.mul(Weights::scalar_factor(&w.factors[k][1],ap1));}
   let mut pair=crate::fast_pairing::EbyKDot::new();
   push_byte_products(&mut pair,f,scratch,n)?;
   parts[kind]=scale.mul(pair.finish());
  }
  Ok(())
 }

pub struct Weights {
    pub variant:Variant,
    pub factors:[[[K;4];5];5],
    pub points:[[K;10];3],
    pub extra:[K;2],
}
impl Weights {
    #[inline(never)]
    fn box_from_parts(variant:Variant,factors:[[[K;4];5];5],points:[[K;10];3],extra:[K;2])->Box<Self> {
        Box::new(Self { variant, factors, points, extra })
    }
    #[inline(never)]
    pub fn new(variant:Variant,alpha:&[K;10],z:&[SecureCirclePoint;2])->Result<Box<Self>,Error> {
        let points=aspis_core::state_only_prefix::r0::statement_points(alpha);
        let extra=[alpha[8],alpha[9]];
        let mut factors=[[[K::ZERO;4];5];5];
        // Absorption complements coordinates 6 and 7, i.e. digit 4.
        const _: () = assert!(TAU[4]==1);
        for k in 0..2 { for d in 0..5 {
            let a=points[k][9-2*TAU[d]]; let b=points[k][8-2*TAU[d]];
            let ab=a.mul(b);
            factors[k][d]=[K::ONE.sub(a).sub(b).add(ab),a.sub(ab),b.sub(ab),ab];
        }}
        factors[2]=factors[0];
        factors[2][4].reverse();
        for k in 0..2 {
            factors[3+k][0]=[K::ONE,z[k].y,z[k].x,z[k].x.mul(z[k].y)];
            let mut x=double(z[k].x);
            for d in 1..5 {
                let y=double(x); factors[3+k][d]=[K::ONE,x,y,x.mul(y)]; x=double(y);
            }
        }
        Ok(Self::box_from_parts(variant, factors, points, extra))
    }
    pub fn raw(&self,kind:usize,j:usize)->K {
        match kind {
            0=>if aspis_core::r0::opening::inactive(self.variant.row(j)).unwrap() {K::ONE} else {K::ZERO},
            4=>if ((64..320).contains(&j) || j>=960) && j%16<14 { self.points[0][if j<320 {(j-64)/32} else {8+(j-960)/32}].pow((j%16+14*((j/16)%2)) as u64) } else {K::ZERO},
            1..=3 if self.variant==Variant::D => {
                let r=self.variant.row(j);
                raw_point_product(&self.points[kind-1],r) // pv-aspis-r2s: the former `(0..10).fold(..)`, a counted loop at the end of this file
            },
            _=> {
                let k=if kind<4 {kind-1}else{kind-2};
                raw_factor_product(&self.factors[k],j) // pv-aspis-r2s: the former `(0..5).fold(..)`, a counted loop at the end of this file
            }
        }
    }
    fn scalar_factor(f:&[K;4],p:&[E;4])->E {
        {let mut v=E::ZERO;let mut s=0;while s<4 {v=v.add(p[PERM[s]].mul_qm31(f[s]));s+=1;} v}.mul_m31(QUARTER)
    }
    fn tensor(&self,k:usize,folds:usize,output:&mut[K]) {
        output[0]=K::ONE;let mut n=1;
        for d in folds..5 {
            for j in (0..n).rev() {
                let x=output[j];
                output[j+0*n]=x.mul(self.factors[k][d][0]);
                output[j+1*n]=x.mul(self.factors[k][d][1]);
                output[j+2*n]=x.mul(self.factors[k][d][2]);
                output[j+3*n]=x.mul(self.factors[k][d][3]);
            }
            n*=4;
        }
    }
    pub fn dual_raw(&self,kind:usize,j:usize,alpha:&[E])->E {
        let p0=powers::<4>(alpha[0]);
        let p1=if alpha.len()==2 {powers::<4>(alpha[1])}else{[E::ONE;4]};
        let width=1usize<<((2*alpha.len()) as u32);
        let mut sum=E::ZERO;
        for s in 0..width {
            let p=p0[PERM[s%4]].mul(p1[PERM[s/4]]);
            sum=sum.add(p.mul_qm31(self.raw(kind,width*j+s)));
        }
        for _ in alpha { sum=sum.mul_m31(QUARTER); }
        sum
    }
    /// Product rows keep a K tensor after their low digits have been folded.
    /// Only the contracted scalar is in E. Sparse rows are handled separately.
    #[inline(never)]
    pub fn pair(&self,alpha:&[E],f:&[u8],kappa:E)->Result<E,Error> {
        let n=f.len()/32; let folds=alpha.len();
        let mut expected_n=1024usize; for _ in 0..folds { expected_n=expected_n>>2u32; } if n!=expected_n {return Err(Error::Parse);}
        let ap0=powers::<4>(alpha[0]);
        let ap1=if folds==2 {powers::<4>(alpha[1])}else{[E::ONE;4]};
        let mut scratch=match aspis_core::r0::heap::filled(n,K::ZERO) { Ok(v) => v, Err(_) => return Err(Error::Allocation) };
        let mut parts=[E::ZERO;7];
        // On S2's two-fold path the high tensor factors for point rows 0 and
        // 2 are identical. Keep the equality guard so arbitrary constructed
        // `Weights` values retain the original per-row fallback.
        let shared_two_point=shared_two_point_guard(self,folds);
        process_regular_kinds(self,shared_two_point,alpha,f,folds,n,&ap0,&ap1,&mut scratch,&mut parts)?;
        if shared_two_point {
            // The two point rows share the d2/d3 coefficients. Preserve the
            // tensor's least-significant-first order: d2 is j mod 4 and d3
            // is j / 4. Each d4 slice then contracts one 16-term EbyKDot.
            let mut common=[K::ZERO;16];
            for j in 0..16 { common[j]=self.factors[0][2][j&3].mul(self.factors[0][3][j>>2u32]); }
            let partials=shared_partials(f,&common)?;
            shared_high(&partials,self,&ap0,&ap1,&mut parts)?;
        }
        if folds==1 {
            let mut dual=[E::ZERO;16];
            for mask in 0..16 {
                let mut weight=E::ZERO;
                for s in 0..4 { if mask&(1usize<<(s as u32))!=0 { weight=weight.add(ap0[PERM[s]]); } }
                dual[mask]=weight.mul_m31(QUARTER);
            }
            let mut groups=[E::ZERO;16];
            for j in 0..n {
                let mut mask=0;
                for s in 0..4 {if self.raw(0,4*j+s)==K::ONE {mask|=1usize<<(s as u32);}}
                groups[mask]=groups[mask].add(field(f,j));
            }
            for m in 1..16 {parts[0]=parts[0].add(groups[m].mul(dual[m]));}
            for side in 0..2 {
                let p=kpowers::<5>(self.extra[side]);
                let scale=Self::scalar_factor(&[p[0],p[1],p[2],p[3]],&ap0);
                let mut power=K::ONE; let mut pair=E::ZERO;
                for j in 0..7 {pair=pair.add(field(f,j+7*side).mul_qm31(power));power=power.mul(p[4]);}
                parts[4]=parts[4].add(pair.mul(scale));
            }
        } else {
            // Two-fold 0/1 row: compute the sixteen challenge products once.
            // Coefficients with the same inactive mask share one subset sum.
            let mut low=[E::ZERO;16];
            for s in 0..16 { low[s]=ap0[PERM[s%4]].mul(ap1[PERM[s/4]]).mul_m31(QUARTER.mul(QUARTER)); }
            parts[0]=grouped_inactive_pair(self,f,&low);
            if self.variant != Variant::S2 {return Err(Error::Parse);}
            for j in 0..20 {parts[4]=parts[4].add(field(f,j).mul(self.dual_raw(4,j,alpha)));}
        }
        #[cfg(feature="prover")]
        for kind in 0..7 {
            for j in 0..1024 {crate::trace::value(6,kind*1024+j,E::from_qm31(self.raw(kind,j)));}
            for j in 0..n {crate::trace::value(7,kind*n+j,self.dual_raw(kind,j,alpha));}
        }
        let k=powers::<7>(kappa);let mut sum=E::ZERO;
        for kind in 0..7 {crate::trace::value(8,kind,parts[kind]);sum=sum.add(k[kind].mul(parts[kind]));}
        Ok(sum)
    }
    #[inline(never)]
    fn dense_point_pair(&self,kind:usize,alpha:&[E],f:&[u8])->Result<E,Error> {
        // D keeps the full eq tensor. Hoist the sixteen shared E products
        // before combining its K entries; no tensor factorization is assumed.
        let mut rows=match aspis_core::r0::heap::filled(1024,K::ZERO) { Ok(v) => v, Err(_) => return Err(Error::Allocation) };
        rows[0]=K::ONE;let mut width=1;
        for b in 0..10 {
            let p=self.points[kind-1][9-b];
            for j in (0..width).rev() {let x=rows[j];rows[j+width]=x.mul(p);rows[j]=x.mul(K::ONE.sub(p));}
            width*=2;
        }
        let a=powers::<4>(alpha[0]);let b=powers::<4>(alpha[1]);
        let mut low=[E::ZERO;16];
        for s in 0..16 { low[s]=a[PERM[s%4]].mul(b[PERM[s/4]]).mul_m31(QUARTER.mul(QUARTER)); }
        let mut pair=E::ZERO;
        for j in 0..64 {
            let mut w=E::ZERO;
            for s in 0..16 {w=w.add(low[s].mul_qm31(rows[self.variant.row(16*j+s)]));}
            pair=pair.add(field(f,j).mul(w));
        }
        Ok(pair)
    }
    pub fn materialize(&self,kappa:E)->Result<Vec<E>,Error> {
        let kp=powers::<7>(kappa);
        let mut w=match aspis_core::r0::heap::filled(1024,E::ZERO) { Ok(v) => v, Err(_) => return Err(Error::Allocation) };
        let mut j=0usize; while j<w.len() { w[j]=self.materialize_at(&kp,j,w[j]); j+=1; } // pv-aspis-r2s: counted loops; one entry is `materialize_at` (end of this file)
        Ok(w)
    }
}

/// Deployed verifier code (`mle_at`). The relation weight vector of the S2
/// two-fold path is `W_j = sum_kind kappa^kind * w_{kind,j}` with `w_{kind,j}`
/// the folded weights `pair` contracts the final message with (so
/// `pair(alpha, f, kappa) = sum_j f_j W_j`).
impl Weights {
    /// The multilinear extension of `W` over the six index bits, at the point
    /// whose equality table is `eq` (`eq[j] = prod_b (r_b if bit b of j else
    /// 1 - r_b)`) and whose per-digit tables are `digits` (`digits[d][m]` is
    /// the same product over bits `2d` and `2d + 1`).
    ///
    /// Rows 1, 2, 3, 5, 6 are products over the three remaining base-four
    /// digits, so their extension is the product of three four-term sums. The
    /// inactive row is constant on twelve groups of positions. The Libra row
    /// is supported on positions 0..4.
    fn row_product(&self,k:usize,digits:&[[E;4];3])->Result<E,Error> {
        let mut product=E::ONE;
        for d in 0..3 {
            let value=digit_dot(&digits[d],&self.factors[k][d+2])?;
            product=if d==0 {value} else {product.mul(value)};
        }
        Ok(product)
    }
    fn product_rows(&self,ap0:&[E;4],ap1:&[E;4],digits:&[[E;4];3],parts:&mut [E;7])->Result<(),Error> {
        const KINDS:[usize;5]=[1,2,3,5,6];
        let mut shared=E::ONE;
        for k in 0..5 {
            if k==2 && self.factors[0][..4]==self.factors[2][..4] {
                parts[3]=shared.mul(digit_dot(&digits[2],&self.factors[2][4])?);
                continue;
            }
            let scale=Self::scalar_factor(&self.factors[k][0],ap0).mul(Self::scalar_factor(&self.factors[k][1],ap1));
            if k==0 {
                shared=scale.mul(digit_dot(&digits[0],&self.factors[0][2])?)
                            .mul(digit_dot(&digits[1],&self.factors[0][3])?);
                parts[1]=shared.mul(digit_dot(&digits[2],&self.factors[0][4])?);
            } else {
                parts[KINDS[k]]=scale.mul(self.row_product(k,digits)?);
            }
        }
        Ok(())
    }
    /// The inactive row through its tensor form.
    fn inactive_tensor(ap0:&[E;4],ap1:&[E;4],groups:&[E;12])->Result<E,Error> {
        let s0=groups[0].add(groups[1]);
        let s1=s0.add(groups[4]);
        let s2=s1.add(groups[5]);
        let s3=s2.add(groups[6]);
        let s4=s3.add(groups[7]);
        let s5=groups[4].add(groups[5]);
        let s6=s5.add(groups[6]);
        let s7=s6.add(groups[7]);
        let s8=groups[1].add(groups[3]);
        let s9=s8.add(groups[4]);
        let s10=s9.add(groups[5]);
        let s11=s10.add(groups[6]);
        let s12=s11.add(groups[7]);
        let s13=s12.add(groups[10]);
        let s14=groups[2].add(groups[4]);
        let s15=s14.add(groups[5]);
        let s16=s15.add(groups[6]);
        let s17=s16.add(groups[7]);
        let s18=s7.add(groups[11]);
        let s19=s7.add(groups[9]);
        let s20=groups[1].add(groups[2]);
        let s21=s20.add(groups[3]);
        let s22=s21.add(groups[4]);
        let s23=s22.add(groups[7]);
        let s24=s23.add(groups[8]);
        let s25=s24.add(groups[9]);
        let s26=s25.add(groups[10]);
        let s27=s0.add(groups[2]);
        let s28=s27.add(groups[6]);
        let s29=s28.add(groups[7]);
        let s30=s29.add(groups[8]);
        let s31=s30.add(groups[9]);
        let s32=s31.add(groups[10]);
        let s33=s32.add(groups[11]);
        let s34=ap0[PERM[1]].add(ap0[PERM[2]]);
        let s35=s34.add(ap0[PERM[3]]);
        let s36=s4.add(s7.mul(s35));
        let s37=ap0[PERM[0]].add(ap0[PERM[1]]);
        let s38=s7.mul(s37).add(s13.mul(ap0[PERM[2]]));
        let s39=s38.add(s17.mul(ap0[PERM[3]]));
        let s40=s18.add(s7.mul(s35));
        let s41=s7.add(s19.mul(ap0[PERM[1]]));
        let s42=s41.add(s26.mul(ap0[PERM[2]]));
        let s43=s42.add(s33.mul(ap0[PERM[3]]));
        let s44=s36.add(s39.mul(ap1[PERM[1]]));
        let s45=s44.add(s40.mul(ap1[PERM[2]]));
        let s46=s45.add(s43.mul(ap1[PERM[3]]));
        let total=s46;
        Ok(total.mul_m31(QUARTER.mul(QUARTER)))
    }
    #[inline(never)]
    pub fn mle_at(&self,alpha:&[E],kappa:E,eq:&[E;64],digits:&[[E;4];3])->Result<E,Error> {
        if self.variant!=Variant::S2||alpha.len()!=2 {return Err(Error::Parse);}
        let ap0=powers::<4>(alpha[0]);
        let ap1=powers::<4>(alpha[1]);
        let mut parts=[E::ZERO;7];
        self.product_rows(&ap0,&ap1,digits,&mut parts)?;
        let groups=inactive_groups(eq);
        parts[0]=Self::inactive_tensor(&ap0,&ap1,&groups)?;
        parts[4]=mask_weight(&ap0,&ap1,&self.points[0],eq);
        Ok(kappa_sum(kappa,&parts))
    }
}
fn inactive_groups(eq:&[E;64])->[E;12] {
    let mut groups=[E::ZERO;12];
    for j in 0..64 { let g=S2_INACTIVE_GROUPS[j] as usize; groups[g]=groups[g].add(eq[j]); }
    groups
}
fn kappa_sum(kappa:E,parts:&[E;7])->E {
    let mut sum=parts[6];
    for kind in (0..6).rev(){sum=sum.mul(kappa).add(parts[kind]);}
    sum
}
fn digit_dot(digits:&[E;4],factors:&[K;4])->Result<E,Error> {
    let mut dot=crate::fast_pairing::EbyKDot::new();
    for m in 0..4 { match dot.push(digits[m],factors[m]) { Ok(()) => {}, Err(_) => return Err(Error::Parse) } }
    Ok(dot.finish())
}
fn perm_dot(ap:&[E;4],m:&[E;16],base:usize)->Result<E,Error> {
    let mut dot=crate::fast_pairing::EbyEDot::new();
    for a in 0..4 { match dot.push(ap[PERM[a]],m[a+base]) { Ok(()) => {}, Err(_) => return Err(Error::Parse) } }
    Ok(dot.finish())
}
fn libra_at(libra:&[E;4],eq:&[E;64])->Result<E,Error> {
    let mut dot=crate::fast_pairing::EbyEDot::new();
    for j in 0..4 { match dot.push(libra[j],eq[j]) { Ok(()) => {}, Err(_) => return Err(Error::Parse) } }
    Ok(dot.finish())
}

/// FUTURE-VERSION EXPERIMENT (profiling builds only): `Weights::pair` on the
/// S2 two-fold path with a mark after each stage. Same operations in the same
/// order as `pair`; the equality is tested on the saved fixtures.
#[cfg(feature="detail-phases")]
impl Weights {
    #[inline(never)]
    pub fn pair_marked(&self,alpha:&[E],f:&[u8],kappa:E,mark:&dyn Fn(u8))->Result<E,Error> {
        let n=f.len()/32; let folds=alpha.len();
        if self.variant!=Variant::S2||folds!=2||n!=64 {return Err(Error::Parse);}
        let ap0=powers::<4>(alpha[0]);
        let ap1=powers::<4>(alpha[1]);
        let mut scratch=match aspis_core::r0::heap::filled(n,K::ZERO) { Ok(v) => v, Err(_) => return Err(Error::Allocation) };
        let mut parts=[E::ZERO;7];
        let shared_two_point=shared_two_point_guard(self,folds);
        mark(0);
        process_regular_kinds(self,shared_two_point,alpha,f,folds,n,&ap0,&ap1,&mut scratch,&mut parts)?;
        mark(1);
        if shared_two_point {
            let mut common=[K::ZERO;16];
            for j in 0..16 { common[j]=self.factors[0][2][j&3].mul(self.factors[0][3][j>>2u32]); }
            let partials=shared_partials(f,&common)?;
            shared_high(&partials,self,&ap0,&ap1,&mut parts)?;
        }
        mark(2);
        let mut low=[E::ZERO;16];
        for s in 0..16 { low[s]=ap0[PERM[s%4]].mul(ap1[PERM[s/4]]).mul_m31(QUARTER.mul(QUARTER)); }
        parts[0]=grouped_inactive_pair(self,f,&low);
        mark(3);
        for j in 0..20 {parts[4]=parts[4].add(field(f,j).mul(self.dual_raw(4,j,alpha)));}
        mark(4);
        let k=powers::<7>(kappa);let mut sum=E::ZERO;
        for kind in 0..7 {sum=sum.add(k[kind].mul(parts[kind]));}
        mark(5);
        Ok(sum)
    }
}

#[cfg(test)]
mod s2_inactive_table_tests {
    use super::*;
    #[test]
    fn all_s2_inactive_table_entries_match_reference() {
        for j in 0..64 {
            let group=S2_INACTIVE_GROUPS[j] as usize;
            assert!(group<S2_INACTIVE_MASKS.len());
            for bit in 0..16 {
                assert_eq!((S2_INACTIVE_MASKS[group]>>bit)&1!=0,
                    aspis_core::r0::opening::inactive(Variant::S2.row(16*j+bit)).unwrap());
            }
        }
        // Equality of each coefficient's scalar factor establishes the
        // regrouping identity independently of particular message values.
        for bit in 0..16 {
            let low=core::array::from_fn(|i|if i==bit {E::ONE}else{E::ZERO});
            for j in 0..64 {
                let mut f=alloc::vec![0u8;64*32];f[j*32..(j+1)*32].copy_from_slice(&E::ONE.to_le_bytes());
                let expected=if aspis_core::r0::opening::inactive(Variant::S2.row(16*j+bit)).unwrap(){E::ONE}else{E::ZERO};
                assert_eq!(s2_grouped_inactive_pair(&f,&low),expected);
            }
        }
    }
}

#[cfg(test)]
mod libra_factor_tests {
    use super::*;
    #[test]
    fn factored_libra_matches_all_four_original_weights() {
        let mut state=0x13198a2e03707344u64;
        let mut field=|| {state=state.wrapping_mul(6364136223846793005).wrapping_add(1);(state%u64::from(aspis_core::field::P)) as u32};
        for case in 0..512 {
            let mut value=||E::from_limbs(core::array::from_fn(|_|match case {0=>0,1=>1,2=>aspis_core::field::P-1,_=>field()})).unwrap();
            let ap0=core::array::from_fn(|_|value());let ap1=core::array::from_fn(|_|value());
            let extra=[value().c0(),value().c0()];
            let low=core::array::from_fn(|s|ap0[PERM[s%4]].mul(ap1[PERM[s/4]]).mul_m31(QUARTER.mul(QUARTER)));
            assert_eq!(factored_s2_libra_weights(&ap0,&ap1,extra),twofold_libra_weights(&low,extra),"case {case}");
        }
    }
}

/// Differential test of `Weights::scalar_factor` against its frozen body (commit 3d700effcabe, weights.rs 237-239).
/// The frozen body is kept verbatim; adapted only by its name (a free function in place of an associated one).
#[cfg(test)]
mod differential_scalar_factor {
    extern crate std;
    use super::*;
    use aspis_core::field::{CM31, P};

    fn frozen_scalar_factor(f:&[K;4],p:&[E;4])->E {
        (0..4).fold(E::ZERO,|v,s|v.add(p[PERM[s]].mul_qm31(f[s]))).mul_m31(QUARTER)
    }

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
        fn k(&mut self) -> K {
            K { c0: CM31 { a: M31(self.limb()), b: M31(self.limb()) }, c1: CM31 { a: M31(self.limb()), b: M31(self.limb()) } }
        }
        fn e(&mut self) -> E {
            E::from_limbs(core::array::from_fn(|_| self.limb())).unwrap()
        }
    }

    #[test]
    fn same_result_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x5ca1_0000_0000_000f);
        let mut cases = 0usize;
        let ks = [K::ZERO, K::ONE, K { c0: CM31 { a: M31(P - 1), b: M31(P - 1) }, c1: CM31 { a: M31(P - 1), b: M31(P - 1) } }];
        let es = [E::ZERO, E::ONE, E::from_limbs([P - 1; 8]).unwrap(), E::from_limbs([P - 2; 8]).unwrap()];
        // One factor and one value at an edge, the others random (each position of both arrays).
        for slot in 0..4 {
            for &k in &ks {
                for &e in &es {
                    let mut f: [K; 4] = core::array::from_fn(|_| rng.k());
                    let mut p: [E; 4] = core::array::from_fn(|_| rng.e());
                    f[slot] = k;
                    p[slot] = e;
                    assert_eq!(Weights::scalar_factor(&f, &p), frozen_scalar_factor(&f, &p), "{f:?} {p:?}");
                    cases += 1;
                }
            }
        }
        // All four at one edge.
        for &k in &ks {
            for &e in &es {
                assert_eq!(Weights::scalar_factor(&[k; 4], &[e; 4]), frozen_scalar_factor(&[k; 4], &[e; 4]));
                cases += 1;
            }
        }
        for _ in 0..200_000 {
            let f: [K; 4] = core::array::from_fn(|_| rng.k());
            let p: [E; 4] = core::array::from_fn(|_| rng.e());
            assert_eq!(Weights::scalar_factor(&f, &p), frozen_scalar_factor(&f, &p), "{f:?} {p:?}");
            cases += 1;
        }
        assert_eq!(cases, 4 * 3 * 4 + 3 * 4 + 200_000);
        std::println!("differential_scalar_factor: {cases} cases, {} ms", start.elapsed().as_millis());
    }
}

/// Differential test of `Weights::inactive_tensor` (round 2a: `1<<(bit as u32)`) against its frozen body.
/// Frozen source: commit bbda463e20c, crates/aspis-r1-cost-probe/src/weights.rs, lines 390-399, kept verbatim; adapted only by `#[inline(never)]`, by its name, and by being a free function in place of an associated one.
#[cfg(test)]
mod differential_inactive_tensor {
    extern crate std;
    use super::*;
    use aspis_core::field::{CM31, P};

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
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    fn payload(e: std::boxed::Box<dyn core::any::Any + Send>) -> std::string::String {
        e.downcast_ref::<&str>().map(|s| std::string::ToString::to_string(s))
            .or_else(|| e.downcast_ref::<std::string::String>().cloned()).unwrap_or_default()
    }
    /// Run `f` with panic output suppressed (the hook is restored afterwards; run with --test-threads 1).
    fn quiet<T>(f: impl FnOnce() -> T) -> T {
        let _hook_guard = crate::differential_hook::LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let previous = std::panic::take_hook();
        std::panic::set_hook(std::boxed::Box::new(|_| {}));
        let result = f();
        std::panic::set_hook(previous);
        result
    }
    /// Run both, return the common value or the common panic message (None for a value: Ok). A one-sided panic fails.
    fn both<T: PartialEq + core::fmt::Debug>(new: impl FnOnce() -> T, old: impl FnOnce() -> T, what: &dyn core::fmt::Debug) -> Option<std::string::String> {
        match (std::panic::catch_unwind(std::panic::AssertUnwindSafe(new)), std::panic::catch_unwind(std::panic::AssertUnwindSafe(old))) {
            (Ok(a), Ok(b)) => {
                assert_eq!(a, b, "{what:?}");
                None
            }
            (Err(a), Err(b)) => {
                let (a, b) = (payload(a), payload(b));
                assert_eq!(a, b, "{what:?}");
                Some(a)
            }
            (a, b) => panic!("panic behaviour differs at {what:?}: new ok {} old ok {}", a.is_ok(), b.is_ok()),
        }
    }

    #[inline(never)]
        fn frozen_inactive_tensor(ap0:&[E;4],ap1:&[E;4],groups:&[K;12])->Result<E,Error> {
            let mut m=[K::ZERO;16];
            for g in 0..12 { for bit in 0..16 { if S2_INACTIVE_MASKS[g]&(1<<bit)!=0 {m[bit]=m[bit].add(groups[g]);} } }
            let mut total=E::ZERO;
            for b in 0..4 {
                let inner=perm_dot(ap0,&m,4*b)?;
                total=total.add(ap1[PERM[b]].mul(inner));
            }
            Ok(total.mul_m31(QUARTER.mul(QUARTER)))
        }

    const LIMBS: [u32; 8] = [0, 1, 2, P - 1, P - 2, 1 << 30, (1 << 30) - 1, 777];

    fn limb(rng: &mut Rng, mode: usize) -> u32 {
        match mode {
            0 => LIMBS[rng.below(8) as usize],
            1 => (rng.next() % u64::from(P)) as u32,
            // outside the canonical range
            _ => if rng.below(2) == 0 { [P, P + 1, u32::MAX, 1 << 31][rng.below(4) as usize] } else { rng.next() as u32 },
        }
    }
    fn random_k(rng: &mut Rng, mode: usize) -> K {
        K { c0: CM31 { a: M31(limb(rng, mode)), b: M31(limb(rng, mode)) }, c1: CM31 { a: M31(limb(rng, mode)), b: M31(limb(rng, mode)) } }
    }
    fn random_e(rng: &mut Rng, mode: usize) -> E {
        E::new(random_k(rng, mode), random_k(rng, mode))
    }

    #[test]
    fn same_total_as_frozen_body() {
        let start = std::time::Instant::now();
        let mut rng = Rng(0x2a05_0000_0000_0001);
        // [Ok, Err, panic in both]
        let mut seen = [0usize; 3];
        let mut cases = 0usize;
        quiet(|| {
            let check = |ap0: &[E; 4], ap1: &[E; 4], groups: &[K; 12], seen: &mut [usize; 3], cases: &mut usize| {
                let (new, old) = (
                    std::panic::catch_unwind(|| Weights::inactive_tensor(std::hint::black_box(ap0), ap1, groups)),
                    std::panic::catch_unwind(|| frozen_inactive_tensor(std::hint::black_box(ap0), ap1, groups)),
                );
                match (new, old) {
                    (Ok(a), Ok(b)) => {
                        assert_eq!(a, b);
                        seen[usize::from(a.is_err())] += 1;
                    }
                    (Err(a), Err(b)) => {
                        assert_eq!(payload(a), payload(b));
                        seen[2] += 1;
                    }
                    (a, b) => panic!("panic behaviour differs: new ok {} old ok {}", a.is_ok(), b.is_ok()),
                }
                *cases += 1;
            };
            // each of the 12 groups alone nonzero, at each edge value (so each mask, every bit 0..15, is exercised alone)
            for group in 0..12 {
                for &v in &LIMBS {
                    let mut groups = [K::ZERO; 12];
                    groups[group] = K { c0: CM31 { a: M31(v), b: M31(v) }, c1: CM31 { a: M31(v), b: M31(v) } };
                    let (ap0, ap1) = ([E::ONE; 4], [E::ONE; 4]);
                    check(&ap0, &ap1, &groups, &mut seen, &mut cases);
                }
            }
            for round in 0..60_000 {
                let mode = round % 3;
                let ap0 = [random_e(&mut rng, mode), random_e(&mut rng, mode), random_e(&mut rng, mode), random_e(&mut rng, mode)];
                let ap1 = [random_e(&mut rng, mode), random_e(&mut rng, mode), random_e(&mut rng, mode), random_e(&mut rng, mode)];
                let groups: [K; 12] = core::array::from_fn(|_| { let m = if rng.below(4) == 0 { 0 } else { mode }; random_k(&mut rng, m) });
                check(&ap0, &ap1, &groups, &mut seen, &mut cases);
            }
        });
        assert_eq!(cases, 12 * 8 + 60_000);
        assert!(seen[0] > 20_000, "{seen:?}");
        std::println!("differential_inactive_tensor: {cases} cases (Ok {}, Err {}, panic in both {}), {} ms", seen[0], seen[1], seen[2], start.elapsed().as_millis());
    }
}

/// pv-aspis-r2s: the product of `Weights::raw` for kinds 1..=3 of variant D
/// (the former `(0..10).fold(K::ONE, ..)`): over b = 0..10 in order, the factor
/// `1 - points[9-b]` when bit b of `r` is zero and `points[9-b]` otherwise.
fn raw_point_product(points:&[K;10],r:usize)->K {
    let mut v=K::ONE;
    let mut b=0usize;
    // pv-r3a (merge): `shift` is `b` counted as a `u32`; the shift amount is not a cast of the index.
    let mut shift=0u32;
    while b<10 {
        v=v.mul(if r&(1usize<<shift)==0 {K::ONE.sub(points[9-b])}else{points[9-b]});
        b+=1;
        shift+=1;
    }
    v
}
/// pv-aspis-r2s: the product of `Weights::raw` for the factored kinds (the
/// former `(0..5).fold(K::ONE, ..)`): over d = 0..5 in order, the entry of
/// `factors[d]` selected by base-4 digit d of `j`.
fn raw_factor_product(factors:&[[K;4];5],j:usize)->K {
    let mut v=K::ONE;
    let mut d=0usize;
    // pv-r3a (merge): `shift` is `2*d` counted as a `u32`; the shift amount is not a cast of the index.
    let mut shift=0u32;
    while d<5 {
        v=v.mul(factors[d][(j>>shift)&3]);
        d+=1;
        shift+=2;
    }
    v
}
impl Weights {
    /// pv-aspis-r2s: one entry of `materialize` (the former inner loop over
    /// the seven kinds): `start` plus, in order of kind, `kp[kind] * raw(kind, j)`.
    fn materialize_at(&self,kp:&[E;7],j:usize,start:E)->E {
        let mut v=start;
        let mut kind=0usize;
        while kind<7 {
            v=v.add(kp[kind].mul_qm31(self.raw(kind,j)));
            kind+=1;
        }
        v
    }
    /// Bodies of `raw` and `materialize` at 6eccfb5dfa2, kept only for the
    /// differential test of the pv-aspis-r2s rewrites.
    #[cfg(test)]
    fn raw_old(&self,kind:usize,j:usize)->K {
        match kind {
            0=>if aspis_core::r0::opening::inactive(self.variant.row(j)).unwrap() {K::ONE} else {K::ZERO},
            4=>if j<56 { self.extra[j/28].pow((j%28) as u64) } else {K::ZERO},
            1..=3 if self.variant==Variant::D => {
                let r=self.variant.row(j);
                (0..10).fold(K::ONE,|v,b|v.mul(if r&(1<<b)==0 {K::ONE.sub(self.points[kind-1][9-b])}else{self.points[kind-1][9-b]}))
            },
            _=> {
                let k=if kind<4 {kind-1}else{kind-2};
                (0..5).fold(K::ONE,|v,d|v.mul(self.factors[k][d][(j>>(2*d))&3]))
            }
        }
    }
    #[cfg(test)]
    fn materialize_old(&self,kappa:E)->Result<Vec<E>,Error> {
        let kp=powers::<7>(kappa);
        let mut w=match aspis_core::r0::heap::filled(1024,E::ZERO) { Ok(v) => v, Err(_) => return Err(Error::Allocation) };
        for (j,v) in w.iter_mut().enumerate() {for kind in 0..7 {*v=v.add(kp[kind].mul_qm31(self.raw_old(kind,j)));}}
        Ok(w)
    }
}
#[cfg(test)]
mod pv_aspis_r2s_tests {
    use super::*;
    /// `raw` for every kind and index and `materialize`, for the three
    /// variants, on weights with pseudo-random factors, points and extras.
    #[test]
    fn pv_aspis_r2s_raw_and_materialize_match_old_bodies() {
        let mut state=0x9e37_79b9_7f4a_7c15u64;
        let mut next=move|| { state^=state<<13; state^=state>>7; state^=state<<17; M31((state%u64::from(aspis_core::field::P)) as u32) };
        for case in 0..6 {
            let mut k=|| K { c0: aspis_core::field::CM31::new(next(),next()), c1: aspis_core::field::CM31::new(next(),next()) };
            let factors:[[[K;4];5];5]=core::array::from_fn(|_|core::array::from_fn(|_|core::array::from_fn(|_|k())));
            let points:[[K;10];3]=core::array::from_fn(|_|core::array::from_fn(|_|k()));
            let extra=[k(),k()];
            let kappa=E::from_limbs(core::array::from_fn(|_|(k().c0.a.0))).unwrap();
            let weights=Weights { variant:[Variant::S1,Variant::S2,Variant::D][case%3], factors, points, extra };
            for kind in 0..7 { for j in 0..1024 { assert!(weights.raw(kind,j)==weights.raw_old(kind,j),"case {case} kind {kind} j {j}"); } }
            assert!(weights.materialize(kappa).unwrap()==weights.materialize_old(kappa).unwrap(),"case {case}");
        }
    }
}

/// pv-r3a: `Weights::raw` and `Weights::materialize` against their bodies at 4e8dec876c7, kept verbatim
/// (with `self` written `w`).
#[cfg(test)]
mod pv_r3a_weights_pinned {
    use super::*;
    /// `Variant::row` at 4e8dec876c7 (with `self` written `v`), so that the pinned `raw` shares no rewritten
    /// callee with `raw`.
    fn row_base(v:Variant, j:usize) -> usize {
        if v == Variant::D { return aspis_core::r0::transport::COEFFICIENT_TO_ROW[j] as usize; }
        let mut out=0;
        for d in 0..5 { out |= ((j>>(2*d))&3) << (2*TAU[d]); }
        out
    }
    /// `aspis_core::r0::opening::inactive` at 4e8dec876c7 (the error value written as `()`).
    fn inactive_base(r: usize) -> Result<bool, ()> {
        if r >= 1024 {
            return Err(());
        }
        Ok((aspis_core::r0::opening::COPY_ACTIVE_ROW_MASKS[r / 16] >> (r % 16)) & 1 == 0)
    }
    fn raw_pinned(w:&Weights,kind:usize,j:usize)->K {
        match kind {
            0=>if inactive_base(row_base(w.variant,j)).unwrap() {K::ONE} else {K::ZERO},
            4=>if j<56 { w.extra[j/28].pow((j%28) as u64) } else {K::ZERO},
            1..=3 if w.variant==Variant::D => {
                let r=row_base(w.variant,j);
                (0..10).fold(K::ONE,|v,b|v.mul(if r&(1<<b)==0 {K::ONE.sub(w.points[kind-1][9-b])}else{w.points[kind-1][9-b]}))
            },
            _=> {
                let k=if kind<4 {kind-1}else{kind-2};
                (0..5).fold(K::ONE,|v,d|v.mul(w.factors[k][d][(j>>(2*d))&3]))
            }
        }
    }
    fn materialize_pinned(this:&Weights,kappa:E)->Result<Vec<E>,Error> {
        let kp=powers::<7>(kappa);
        let mut w=match aspis_core::r0::heap::filled(1024,E::ZERO) { Ok(v) => v, Err(_) => return Err(Error::Allocation) };
        for (j,v) in w.iter_mut().enumerate() {for kind in 0..7 {*v=v.add(kp[kind].mul_qm31(raw_pinned(this,kind,j)));}}
        Ok(w)
    }
    #[test]
    fn raw_and_materialize_match_pinned() {
        let mut state=0x243f6a8885a308d3u64;
        let mut limb=move|| {state=state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);((state>>20)%u64::from(aspis_core::field::P)) as u32};
        for case in 0..12usize {
            let mut value=|| E::from_limbs(core::array::from_fn(|_|match case {0=>0,1=>1,2=>aspis_core::field::P-1,_=>limb()})).unwrap();
            let alpha:[K;10]=core::array::from_fn(|_|value().c0());
            let z=[SecureCirclePoint{x:value().c0(),y:value().c0()},SecureCirclePoint{x:value().c0(),y:value().c0()}];
            let kappa=value();
            for variant in [Variant::S1,Variant::S2,Variant::D] {
                let w=Weights::new(variant,&alpha,&z).unwrap();
                for kind in 0..7 {
                    for j in 0..1024 { assert_eq!(w.raw(kind,j),raw_pinned(&w,kind,j),"case {case} kind {kind} j {j}"); }
                }
                let got=w.materialize(kappa).unwrap();
                let want=materialize_pinned(&w,kappa).unwrap();
                assert_eq!(got.len(),1024);
                assert!(got==want,"case {case}");
            }
        }
    }
}

#[cfg(test)]
mod publication_weights_shift_pin {
    use super::*;
    fn pin_k(w:[u32;4])->K {K{c0:aspis_core::field::CM31{a:M31(w[0]),b:M31(w[1])},c1:aspis_core::field::CM31{a:M31(w[2]),b:M31(w[3])}}}
    impl Weights {
    fn dual_raw_pinned(&self,kind:usize,j:usize,alpha:&[E])->E {
        let p0=powers::<4>(alpha[0]);
        let p1=if alpha.len()==2 {powers::<4>(alpha[1])}else{[E::ONE;4]};
        let width=1<<(2*alpha.len());
        let mut sum=E::ZERO;
        for s in 0..width {
            let p=p0[PERM[s%4]].mul(p1[PERM[s/4]]);
            sum=sum.add(p.mul_qm31(self.raw(kind,width*j+s)));
        }
        for _ in alpha { sum=sum.mul_m31(QUARTER); }
        sum
    }
    }
    #[test]
    fn publication_weights_dual_matches_pin() {
        let mut seed=0xa751_be34_c927_1863u64;
        for _ in 0..8 {
            let mut next=|| {seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);M31((seed%u64::from(aspis_core::field::P)) as u32)};
            let alpha=core::array::from_fn(|_|pin_k(core::array::from_fn(|_|next().0)));
            let z=core::array::from_fn(|_|SecureCirclePoint{x:pin_k(core::array::from_fn(|_|next().0)),y:pin_k(core::array::from_fn(|_|next().0))});
            let challenges=core::array::from_fn::<_,2,_>(|_|E::from_qm31(pin_k(core::array::from_fn(|_|next().0))));
            for variant in [Variant::S1,Variant::S2,Variant::D] {
                let table=Weights::new(variant,&alpha,&z).unwrap();
                for n in [1usize,2] {for kind in 0..7 {for j in 0..(1024>>(2*n)) {
                    assert_eq!(table.dual_raw(kind,j,&challenges[..n]),table.dual_raw_pinned(kind,j,&challenges[..n]));
                }}}
            }
        }
    }
}

// Two aligned blocks per coordinate. Each block uses 14 entries.
#[inline(never)]
fn mask_weight(a:&[E;4], b:&[E;4], point:&[K;10], eq:&[E;64])->E {
    let mut sum=E::ZERO;
    for i in 0..10 {
        let x=point[i];
        let x2=x.square();
        let x4=x2.square();
        let x8=x4.square();
        let first=a[PERM[0]].add(a[PERM[1]].mul_qm31(x));
        let low=first.add(a[PERM[2]].add(a[PERM[3]].mul_qm31(x)).mul_qm31(x2));
        let high=b[PERM[0]].add(b[PERM[1]].mul_qm31(x4)).add(b[PERM[2]].mul_qm31(x8));
        let x12=x4.mul(x8);
        let block=low.mul(high).add(first.mul(b[PERM[3]]).mul_qm31(x12));
        let slot=if i<8 {4+2*i} else {44+2*i};
        let pair=eq[slot].add(eq[slot+1].mul_qm31(x12.mul(x2)));
        sum=sum.add(block.mul(pair));
    }
    sum.mul_m31(QUARTER.mul(QUARTER))
}
// BEGIN POINT WEIGHTS
// S2 stores the five pairs of Boolean variables in TAU order.
pub struct PointWeights {
    base:Box<Weights>,
    points:[[E;10];3],
}
impl PointWeights {
    pub fn new(alpha:[E;10],z:&[SecureCirclePoint;2])->Result<Self,Error> {
        use aspis_statement::pool_v1::point_poseidon::{successor_point,xor12_point};
        Ok(Self {
            base:Weights::new(Variant::S2,&[K::ZERO;10],z)?,
            points:[alpha,successor_point(&alpha),xor12_point(&alpha)],
        })
    }
    pub fn raw(&self,kind:usize,j:usize)->E {
        match kind {
            1..=3 => {
                let row=Variant::S2.row(j);
                self.points[kind-1].iter().enumerate().fold(E::ONE,|p,(i,x)|{
                    p.mul(if row&(512>>i)==0 {E::ONE.sub(*x)} else {*x})
                })
            }
            4 => {
                if j%16>=14 {return E::ZERO;}
                let i=match j {64..=319=>(j-64)/32,960..=1023=>8+(j-960)/32,_=>return E::ZERO};
                self.points[0][i].pow((j%16+14*((j/16)%2)) as u64)
            }
            _ => E::from_qm31(self.base.raw(kind,j))
        }
    }
    pub fn materialize(&self,kappa:E)->Vec<E> {
        (0..1024).map(|j| kappa_sum(kappa,&core::array::from_fn(|k|self.raw(k,j)))).collect()
    }
    #[cfg(feature="prover")]
    pub fn mle_at(&self,fold:[E;2],kappa:E,r:[E;6])->Result<E,Error>{
        let a=powers::<4>(fold[0]);
        let b=powers::<4>(fold[1]);
        let digits:[[E;4];3]=core::array::from_fn(|d|{
            let x=r[2*d]; let y=r[2*d+1]; let xy=x.mul(y);
            [E::ONE.sub(x).sub(y).add(xy),x.sub(xy),y.sub(xy),xy]
        });
        let eq=core::array::from_fn(|j|digits[0][j&3].mul(digits[1][(j>>2)&3]).mul(digits[2][j>>4]));
        self.at_table(fold,kappa,r,&eq,&digits)
    }
    #[inline(never)]
    pub fn at_table(&self,fold:[E;2],kappa:E,r:[E;6],eq:&[E;64],digits:&[[E;4];3])->Result<E,Error>{
        let a=powers::<4>(fold[0]);
        let b=powers::<4>(fold[1]);
        let mut parts=[E::ZERO;7];
        parts[0]=Weights::inactive_tensor(&a,&b,&inactive_groups(eq))?;
        parts[4]=point_mask_weight(&a,&b,&self.points[0],eq);
        for k in 0..2 {
            let f=&self.base.factors[3+k];
            parts[5+k]=Weights::scalar_factor(&f[0],&a).mul(Weights::scalar_factor(&f[1],&b))
                .mul(self.base.row_product(3+k,digits)?);
        }
        // At the first two digits evaluate the bilinear interpolation of
        // the four permuted powers. The other three digits factor by bit.
        let scale=|q:&[E;10],d:usize,p:&[E;4]|{
            let x=q[9-2*TAU[d]]; let y=q[8-2*TAU[d]];
            let lo=E::ONE.add(x.mul(p[3].sub(E::ONE)));
            let hi=p[2].add(x.mul(p[1].sub(p[2])));
            lo.add(y.mul(hi.sub(lo))).mul_m31(QUARTER)
        };
        let factors=r.map(|t|t.add(t).sub(E::ONE));
        for k in 0..2 {
            let q=&self.points[k];
            let mut product=scale(q,0,&a).mul(scale(q,1,&b));
            let mut flipped=E::ZERO;
            for i in 0..6 {
                let x=q[9-2*TAU[2+i/2]-i%2];
                let weight=E::ONE.sub(r[i]).add(x.mul(factors[i]));
                if k==0 && i>=4 {
                    if i==4 {flipped=product;}
                    flipped=flipped.mul(E::ONE.sub(weight));
                }
                product=product.mul(weight);
            }
            parts[1+k]=product;
            if k==0 {parts[3]=flipped;}
        }
        Ok(kappa_sum(kappa,&parts))
    }
}
fn point_mask_weight(a:&[E;4], b:&[E;4], point:&[E;10], eq:&[E;64])->E {
    let mut sum=E::ZERO;
    for i in 0..10 {
        let x=point[i];
        let px=aspis_statement::pool_v1::point_field::Prepared::new(x);
        let x2=px.mul(x);
        let x4=x2.square();
        let x8=x4.square();
        let first=a[PERM[0]].add(px.mul(a[PERM[1]]));
        let low=first.add(a[PERM[2]].add(px.mul(a[PERM[3]])).mul(x2));
        let high=b[PERM[0]].add(b[PERM[1]].mul(x4)).add(b[PERM[2]].mul(x8));
        let x12=x4.mul(x8);
        let block=low.mul(high).add(first.mul(b[PERM[3]]).mul(x12));
        let slot=if i<8 {4+2*i} else {44+2*i};
        let pair=eq[slot].add(eq[slot+1].mul(x12.mul(x2)));
        sum=sum.add(block.mul(pair));
    }
    sum.mul_m31(QUARTER.mul(QUARTER))
}

impl PointWeights {
    pub fn dual_raw(&self,kind:usize,j:usize,alpha:&[E])->E {
        let a=powers::<4>(alpha[0]);
        let b=powers::<4>(alpha[1]);
        (0..16).fold(E::ZERO,|sum,s|sum.add(
            a[PERM[s%4]].mul(b[PERM[s/4]]).mul(self.raw(kind,16*j+s))
        )).mul_m31(QUARTER.mul(QUARTER))
    }
}
