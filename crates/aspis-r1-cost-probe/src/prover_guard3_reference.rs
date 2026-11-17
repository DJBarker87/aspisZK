use std::{vec,vec::Vec,format};
use aspis_core::r0::CodeField;
// Fixture arithmetic only. Source weight association is checked by capture.rs.
use aspis_core::field::{M31,QM31 as K};
use aspis_core::state_only_hiding as hiding;
use std::time::Instant;
pub const N:usize=1292; // 4 + 10*108 + 208; terminal is checked as a derived row.
#[derive(Clone)]
pub struct Basis {pub rows:Vec<Option<Vec<M31>>>,pub rank:usize}
impl Basis {
 pub fn new()->Self{Self::dimension(N)}
 pub fn dimension(n:usize)->Self{Self{rows:vec![None;n],rank:0}}
 pub fn insert(&mut self,mut v:Vec<M31>)->Option<usize>{
  let mut end=v.iter().rposition(|x|*x!=M31::ZERO).map_or(0,|j|j+1);
  for i in 0..v.len(){if i>=end{break}let x=v[i];if x==M31::ZERO{continue}if let Some(b)=&self.rows[i]{end=end.max(b.len());
   for j in i..b.len(){v[j]=v[j].sub(x.mul(b[j]));}
  }else{let inv=x.inv();for j in i..end{v[j]=v[j].mul(inv)}v.truncate(end);self.rows[i]=Some(v);self.rank+=1;return Some(i)}}None
 }
 pub fn add(&mut self,b:&Self){for row in b.rows.iter().flatten(){let mut v=row.clone();v.resize(N,M31::ZERO);self.insert(v);}}
 pub fn ranks(&self)->Vec<usize>{let mut out=Vec::new();let mut old=0;for hi in std::iter::once(4).chain((1..=10).map(|i|4+108*i)).chain([N]){let n=self.rows[..hi].iter().filter(|x|x.is_some()).count();out.push(n-old);old=n;}out}
}
pub fn limbs(x:K)->[M31;4]{[x.c0.a,x.c0.b,x.c1.a,x.c1.b]}
fn poly(a:K,b:M31,e:usize)->Vec<K>{let mut v=vec![K::ZERO;e+1];v[0]=K::ONE;for d in 0..e{for k in (0..=d+1).rev(){v[k]=v[k].mul(a).add(if k==0{K::ZERO}else{v[k-1].mul_m31(b)});}}v}
fn at(alpha:&[K;10],row:usize)->K{let mut v=K::ONE;for i in 0..10{v=v.mul(if row>>(9-i)&1==0{K::ONE.sub(alpha[i])}else{alpha[i]});}v}
fn tau(j:usize)->usize{let t=[3,4,2,0,1];let mut r=0;for d in 0..5{r|=((j>>(2*d))&3)<<(2*t[d]);}r}
pub fn coefficients(alpha:&[K;10],active:&[u16;64],lane:usize)->Vec<Vec<K>>{
 let dep=(0..1024).find(|&r|active[r>>4]&(1<<(r&15))==0).unwrap();assert_eq!(dep,0);
 let mut out=vec![vec![K::ZERO;271];1024];
 if lane==28{
  for j in 0..56{let r=tau(j);let k=j%28;out[r][0]=out[r][0].add(K::from_m31(M31(if k==0{1024}else{512})));
   if k>0{let i=8+j/28;out[r][1+27*i+k-1]=out[r][1+27*i+k-1].add(K::from_m31(M31(if i==8{2}else{1})));}
  }
 }else{
  let family=if lane==27{16}else{0};let exponent=if lane==27{26}else{[1,3,5,7,9,11,15,17,19,21][lane-16]};let beta=if lane==27{K::ONE}else{hiding::state_only_mask_tower_basis((lane-16)&3)};
  let weights:[M31;10]=core::array::from_fn(|i|M31((3+22*i+family*(17+8*i))as u32));
  for row in 0..1024{let a=(0..10).fold(M31::ZERO,|a,i|if row>>(9-i)&1!=0{a.add(weights[i])}else{a});out[row][0]=beta.mul_m31(a.pow(exponent as u64).add(if lane==27{M31::ONE}else{M31::ZERO}));}
  let mut prefix=vec![K::ONE;1024];
  for i in 0..10{let suffixn=1<<(9-i);let pre=(0..i).fold(K::ZERO,|a,j|a.add(alpha[j].mul_m31(weights[j])));
   let cache:Vec<Vec<K>>=(0..suffixn).map(|s|{let a=(i+1..10).fold(pre,|a,j|if s>>(9-j)&1!=0{a.add(K::from_m31(weights[j]))}else{a});let mut p=poly(a,weights[i],exponent);if lane==27{p[0]=p[0].add(K::ONE)}p}).collect();
   for row in 0..1024{let p=&cache[row&(suffixn-1)];let bit=row>>(9-i)&1;let scale=prefix[row].mul(beta);
    for k in 1..=exponent+1{let v=if bit==0{if k<p.len(){p[k]}else{K::ZERO}}else{K::ZERO}.add(if bit==0{K::ZERO.sub(p[k-1])}else{p[k-1]});out[row][1+27*i+k-1]=scale.mul(v);}
    prefix[row]=prefix[row].mul(if bit==0{K::ONE.sub(alpha[i])}else{alpha[i]});
   }
  }
 }
 // Independent source cells: dependent inactive row omitted, balance inactive only.
 let d=out[dep].clone();for row in 0..1024{if row!=dep&&active[row>>4]&(1<<(row&15))==0{for k in 0..271{out[row][k]=out[row][k].sub(d[k]);}}}out
}
pub fn projections(alpha:&[K;10],active:&[u16;64])->Vec<[K;4]>{
 let points=super::rank5_points(alpha);let dep=0;let mut out=vec![[K::ZERO;4];1024];for r in 0..1024{for j in 0..3{out[r][j]=at(&points[j],r);}for j in 0..56{if tau(j)==r{out[r][3]=out[r][3].add(alpha[8+j/28].pow((j%28)as u64));}}}
 let d=out[dep];for r in 1..1024{if active[r>>4]&(1<<(r&15))==0{for j in 0..4{out[r][j]=out[r][j].sub(d[j]);}}}out
}
pub fn column(c:&[K],pr:&[K;4],lane:usize,limb:usize)->Vec<M31>{let beta=hiding::state_only_mask_tower_basis(limb);let mut v=vec![M31::ZERO;N];for k in 0..271{v[4*k..4*k+4].copy_from_slice(&limbs(c[k].mul(beta)));}for j in 0..4{let at=1084+16*(lane-16)+4*j;v[at..at+4].copy_from_slice(&limbs(pr[j].mul(beta)));}v}
pub fn measure(label:&str,alpha:&[K;10],active:&[u16;64],row25:bool){
 let start=Instant::now();let pr=projections(alpha,active);let mut fam:[Basis;3]=core::array::from_fn(|_|Basis::new());let mut hashes=Vec::new();let schedule=std::env::var("RANK5_SCHEDULE_OUT").ok();let mut candidates=Vec::new();
 for lane in (16..26).chain([27,28]){let cs=coefficients(alpha,active,lane);let mut digest=super::rank5_hasher();
  let e=if lane<26{[1,3,5,7,9,11,15,17,19,21][lane-16]}else{26};
  let km:Vec<usize>=std::iter::once(0).chain((0..10).flat_map(|i|(1..=if lane<26{e+1}else{27}).filter(move |_|lane!=28||i>=8).map(move|k|1+27*i+k-1))).chain(if row25{271..275}else{271..271}).collect();
  let map:Vec<usize>=km.iter().flat_map(|&k|(0..4).map(move|h|if k<271{4*k+h}else{1084+16*(lane-16)+4*(k-271)+h})).collect();
  let mut small=Basis::dimension(map.len());let mut kb:Vec<Option<Vec<K>>>=vec![None;km.len()];
  for r in 1..1024{
   for limb in 0..if lane<26{1}else{4}{let v=column(&cs[r],&pr[r],lane,limb);super::rank5_hash_update(&mut digest,&v);}
   let mut kv=cs[r].clone();kv.extend_from_slice(&pr[r]);
   let selected=if lane<26{let v:Vec<_>=map.iter().map(|&k|if k<1084{limbs(kv[k/4])[k%4]}else{limbs(pr[r][(k-1084-16*(lane-16))/4])[k%4]}).collect();small.insert(v).is_some()}
   else{let mut v:Vec<_>=km.iter().map(|&k|kv[k]).collect();let mut added=false;for i in 0..v.len(){let x=v[i];if x==K::ZERO{continue}if let Some(b)=&kb[i]{for j in i..v.len(){v[j]=v[j].sub(x.mul(b[j]));}}else{let inv=x.inv();for j in i..v.len(){v[j]=v[j].mul(inv);}kb[i]=Some(v);added=true;break}}added};
   if schedule.is_some()&&selected{for limb in 0..if lane<26{1}else{4}{let mut v=column(&cs[r],&pr[r],lane,limb);v[1084..].fill(M31::ZERO);candidates.push((lane,r,limb,v));}}
  }
  let mut b=Basis::new();if lane<26{for (i,row) in small.rows.into_iter().enumerate(){if let Some(row)=row{let mut v=vec![M31::ZERO;N];for j in i..row.len(){v[map[j]]=row[j];}b.rows[map[i]]=Some(v);b.rank+=1;}}}
  else{for (i,row) in kb.into_iter().enumerate(){if let Some(row)=row{for h in 0..4{let mut v=vec![M31::ZERO;N];let beta=hiding::state_only_mask_tower_basis(h);for j in i..row.len(){let words=limbs(row[j].mul(beta));for l in 0..4{v[map[4*j+l]]=words[l];}}b.rows[map[4*i+h]]=Some(v);b.rank+=1;}}}}
  hashes.push(super::rank5_hash_finish(digest));fam[if lane<26{0}else{lane-26}].add(&b);
 }
 if let Some(path)=schedule{let mut b=Basis::new();let mut cols=vec![None;1084];for (lane,r,limb,v) in candidates{if let Some(p)=b.insert(v){assert!(p<1084);cols[p]=Some((lane,r,limb));}}assert_eq!(b.rank,1084);let text=cols.into_iter().map(|x|{let(l,r,h)=x.unwrap();format!("{l} {r} {h}\n")}).collect::<std::string::String>();std::fs::write(path,text).unwrap();}
 let build=start.elapsed().as_secs_f64();let variants=if row25{vec![("M",1),("G",2),("D",4),("MG",3),("MD",5),("GD",6),("MGD",7)]}else{vec![("MGD",7)]};for (name,mask) in variants{let t=Instant::now();let mut b=Basis::new();for f in 0..3{if mask&(1<<f)!=0{b.add(&fam[f]);}}std::println!("RANK5 label={label} family={name} increments={:?} total={} merge_seconds={:.6}",b.ranks(),b.rank,t.elapsed().as_secs_f64());}
 std::println!("RANK5_COST label={label} build_seconds={build:.6} total_seconds={:.6} hashes={hashes:?}",start.elapsed().as_secs_f64());
}

pub fn cheap(label:&str,alpha:&[K;10],active:&[u16;64],schedule:&str){let t=Instant::now();let pr=projections(alpha,active);let cs:Vec<_>=(16..26).chain([27,28]).map(|lane|coefficients(alpha,active,lane)).collect();let mut b=Basis::new();let mut ok=true;let mut steps=Vec::new();for (j,line) in std::fs::read_to_string(schedule).unwrap().lines().enumerate(){let w:Vec<usize>=line.split_whitespace().map(|x|x.parse().unwrap()).collect();let lane=w[0];let r=w[1];let h=w[2];let c=&cs[if lane<26{lane-16}else{lane-17}][r];let mut v=column(c,&pr[r],lane,h);v[1084..].fill(M31::ZERO);let p=b.insert(v);ok&=p==Some(j);if j==3||(j>=4&&(j-3)%108==0){steps.push(ok);}}std::println!("CHEAP label={label} leading_minor_pass={steps:?} seconds={:.6}",t.elapsed().as_secs_f64());}
