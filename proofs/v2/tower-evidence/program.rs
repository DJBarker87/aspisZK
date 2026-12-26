use aspis_core::field::{M31,CM31,QM31,WideExact};
use solana_program::{account_info::AccountInfo,entrypoint::ProgramResult,pubkey::Pubkey};
solana_program::entrypoint!(entry);
#[inline(never)] fn mark(id:u64){solana_program::log::sol_log_64(0x544f5745,id,0,0,0);solana_program::log::sol_log_compute_units();}
const P:u64=2147483647;
#[inline(always)] fn fold(x:u64)->u64 {(x&P)+(x>>31)}
#[inline(always)] fn red(x:u64)->u32 {let x=fold(fold(x));(if x>=P{x-P}else{x}) as u32}
#[inline(always)] fn mul2_direct(a:[u32;2],b:[u32;2])->[u32;2] {
let a=a.map(u64::from); let b=b.map(u64::from);
[red(fold(a[0]*b[0]+a[1]*(P-b[1]))),red(fold(a[0]*b[1]+a[1]*b[0]))]
}#[inline(always)] fn mul6(a:[u32;6],b:[u32;6])->[u32;6] {
let a=a.map(u64::from); let b=b.map(u64::from);
let r1=red(2*b[2]+P-b[3]) as u64;
let s1=red(b[2]+2*b[3]) as u64;
let r2=red(2*b[4]+P-b[5]) as u64;
let s2=red(b[4]+2*b[5]) as u64;
[red(fold(a[0]*b[0]+a[1]*(P-b[1])+a[2]*r2+a[3]*(P-s2))+fold(a[4]*r1+a[5]*(P-s1))),red(fold(a[0]*b[1]+a[1]*b[0]+a[2]*s2+a[3]*r2)+fold(a[4]*s1+a[5]*r1)),red(fold(a[0]*b[2]+a[1]*(P-b[3])+a[2]*b[0]+a[3]*(P-b[1]))+fold(a[4]*r2+a[5]*(P-s2))),red(fold(a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0])+fold(a[4]*s2+a[5]*r2)),red(fold(a[0]*b[4]+a[1]*(P-b[5])+a[2]*b[2]+a[3]*(P-b[3]))+fold(a[4]*b[0]+a[5]*(P-b[1]))),red(fold(a[0]*b[5]+a[1]*b[4]+a[2]*b[3]+a[3]*b[2])+fold(a[4]*b[1]+a[5]*b[0]))]
}#[inline(always)] fn mul12(a:[u32;12],b:[u32;12])->[u32;12] {
let a=a.map(u64::from); let b=b.map(u64::from);
let r1=red(2*b[2]+P-b[3]) as u64;
let s1=red(b[2]+2*b[3]) as u64;
let r2=red(2*b[4]+P-b[5]) as u64;
let s2=red(b[4]+2*b[5]) as u64;
let r3=red(2*b[6]+P-b[7]) as u64;
let s3=red(b[6]+2*b[7]) as u64;
let r4=red(2*b[8]+P-b[9]) as u64;
let s4=red(b[8]+2*b[9]) as u64;
let r5=red(2*b[10]+P-b[11]) as u64;
let s5=red(b[10]+2*b[11]) as u64;
[red(fold(a[0]*b[0]+a[1]*(P-b[1])+a[2]*r5+a[3]*(P-s5))+fold(a[4]*r4+a[5]*(P-s4)+a[6]*r3+a[7]*(P-s3))+fold(a[8]*r2+a[9]*(P-s2)+a[10]*r1+a[11]*(P-s1))),red(fold(a[0]*b[1]+a[1]*b[0]+a[2]*s5+a[3]*r5)+fold(a[4]*s4+a[5]*r4+a[6]*s3+a[7]*r3)+fold(a[8]*s2+a[9]*r2+a[10]*s1+a[11]*r1)),red(fold(a[0]*b[2]+a[1]*(P-b[3])+a[2]*b[0]+a[3]*(P-b[1]))+fold(a[4]*r5+a[5]*(P-s5)+a[6]*r4+a[7]*(P-s4))+fold(a[8]*r3+a[9]*(P-s3)+a[10]*r2+a[11]*(P-s2))),red(fold(a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0])+fold(a[4]*s5+a[5]*r5+a[6]*s4+a[7]*r4)+fold(a[8]*s3+a[9]*r3+a[10]*s2+a[11]*r2)),red(fold(a[0]*b[4]+a[1]*(P-b[5])+a[2]*b[2]+a[3]*(P-b[3]))+fold(a[4]*b[0]+a[5]*(P-b[1])+a[6]*r5+a[7]*(P-s5))+fold(a[8]*r4+a[9]*(P-s4)+a[10]*r3+a[11]*(P-s3))),red(fold(a[0]*b[5]+a[1]*b[4]+a[2]*b[3]+a[3]*b[2])+fold(a[4]*b[1]+a[5]*b[0]+a[6]*s5+a[7]*r5)+fold(a[8]*s4+a[9]*r4+a[10]*s3+a[11]*r3)),red(fold(a[0]*b[6]+a[1]*(P-b[7])+a[2]*b[4]+a[3]*(P-b[5]))+fold(a[4]*b[2]+a[5]*(P-b[3])+a[6]*b[0]+a[7]*(P-b[1]))+fold(a[8]*r5+a[9]*(P-s5)+a[10]*r4+a[11]*(P-s4))),red(fold(a[0]*b[7]+a[1]*b[6]+a[2]*b[5]+a[3]*b[4])+fold(a[4]*b[3]+a[5]*b[2]+a[6]*b[1]+a[7]*b[0])+fold(a[8]*s5+a[9]*r5+a[10]*s4+a[11]*r4)),red(fold(a[0]*b[8]+a[1]*(P-b[9])+a[2]*b[6]+a[3]*(P-b[7]))+fold(a[4]*b[4]+a[5]*(P-b[5])+a[6]*b[2]+a[7]*(P-b[3]))+fold(a[8]*b[0]+a[9]*(P-b[1])+a[10]*r5+a[11]*(P-s5))),red(fold(a[0]*b[9]+a[1]*b[8]+a[2]*b[7]+a[3]*b[6])+fold(a[4]*b[5]+a[5]*b[4]+a[6]*b[3]+a[7]*b[2])+fold(a[8]*b[1]+a[9]*b[0]+a[10]*s5+a[11]*r5)),red(fold(a[0]*b[10]+a[1]*(P-b[11])+a[2]*b[8]+a[3]*(P-b[9]))+fold(a[4]*b[6]+a[5]*(P-b[7])+a[6]*b[4]+a[7]*(P-b[5]))+fold(a[8]*b[2]+a[9]*(P-b[3])+a[10]*b[0]+a[11]*(P-b[1]))),red(fold(a[0]*b[11]+a[1]*b[10]+a[2]*b[9]+a[3]*b[8])+fold(a[4]*b[7]+a[5]*b[6]+a[6]*b[5]+a[7]*b[4])+fold(a[8]*b[3]+a[9]*b[2]+a[10]*b[1]+a[11]*b[0]))]
}#[inline(always)] fn mul5(a:[u32;5],b:[u32;5])->[u32;5] {
let a=a.map(u64::from);let b=b.map(u64::from);
let c0=fold(a[0]*b[0]);
let c1=fold(a[0]*b[1]+a[1]*b[0]);
let c2=fold(a[0]*b[2]+a[1]*b[1]+a[2]*b[0]);
let c3=fold(a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0]);
let c4=fold(a[0]*b[4]+a[1]*b[3]+a[2]*b[2]+a[3]*b[1])+fold(a[4]*b[0]);
let c5=fold(a[1]*b[4]+a[2]*b[3]+a[3]*b[2]+a[4]*b[1]);
let c6=fold(a[2]*b[4]+a[3]*b[3]+a[4]*b[2]);
let c7=fold(a[3]*b[4]+a[4]*b[3]);
let c8=fold(a[4]*b[4]);
[red(1*c0+6*c5),red(1*c1+1*c5+6*c6),red(1*c2+1*c6+6*c7),red(1*c3+1*c7+6*c8),red(1*c4+1*c8)]
}#[inline(always)] fn mul1(a:[u32;1],b:[u32;1])->[u32;1]{let z=M31(a[0]).mul(M31(b[0]));[z.0] }
#[inline(always)] fn sq1(a:[u32;1])->[u32;1]{let z=M31(a[0]).mul(M31(a[0]));[z.0] }
#[inline(always)] fn mul2(a:[u32;2],b:[u32;2])->[u32;2]{let z=CM31::new(M31(a[0]),M31(a[1])).mul(CM31::new(M31(b[0]),M31(b[1])));[z.a.0,z.b.0] }
#[inline(always)] fn sq2(a:[u32;2])->[u32;2]{let z=CM31::new(M31(a[0]),M31(a[1])).square();[z.a.0,z.b.0] }
#[inline(always)] fn mul4(a:[u32;4],b:[u32;4])->[u32;4]{let z=QM31{c0:CM31::new(M31(a[0]),M31(a[1])),c1:CM31::new(M31(a[2]),M31(a[3]))}.mul(QM31{c0:CM31::new(M31(b[0]),M31(b[1])),c1:CM31::new(M31(b[2]),M31(b[3]))});[z.c0.a.0,z.c0.b.0,z.c1.a.0,z.c1.b.0] }
#[inline(always)] fn sq4(a:[u32;4])->[u32;4]{let z=QM31{c0:CM31::new(M31(a[0]),M31(a[1])),c1:CM31::new(M31(a[2]),M31(a[3]))}.square();[z.c0.a.0,z.c0.b.0,z.c1.a.0,z.c1.b.0] }
#[inline(always)] fn mul8(a:[u32;8],b:[u32;8])->[u32;8]{let z=wide(a).mul(wide(b));z.to_limbs() }
#[inline(always)] fn sq8(a:[u32;8])->[u32;8]{let z=wide(a).square();z.to_limbs() }
#[inline(always)] fn unused_sq2(a:[u32;2])->[u32;2]{let z=CM31::new(M31(a[0]),M31(a[1])).square();[z.a.0,z.b.0]}
#[inline(always)] fn sq5(a:[u32;5])->[u32;5]{mul5(a,a)}
#[inline(always)] fn sq6(a:[u32;6])->[u32;6]{mul6(a,a)}
#[inline(always)] fn sq12(a:[u32;12])->[u32;12]{mul12(a,a)}
#[inline(always)] fn wide(a:[u32;8])->WideExact{WideExact::new(QM31{c0:CM31::new(M31(a[0]),M31(a[1])),c1:CM31::new(M31(a[2]),M31(a[3]))},QM31{c0:CM31::new(M31(a[4]),M31(a[5])),c1:CM31::new(M31(a[6]),M31(a[7]))})}
pub fn entry(_: &Pubkey,_:&[AccountInfo],data:&[u8])->ProgramResult{let seed=data.first().copied().unwrap_or(17) as u32;mark(0);mark(1);
{let mut a:[u32;1]=core::array::from_fn(|i|1234567*(i as u32+seed));let b:[u32;1]=core::array::from_fn(|i|7654321*(i as u32+1));
let raw=a.map(|x|x as u64*2147483646);
mark(100);for _ in 0..128{a=mul1(core::hint::black_box(a),core::hint::black_box(b));}core::hint::black_box(a);mark(101);
mark(102);for _ in 0..128{a=sq1(core::hint::black_box(a));}core::hint::black_box(a);mark(103);
mark(104);for _ in 0..128{a=core::array::from_fn(|j|{let z=core::hint::black_box(a[j])+core::hint::black_box(b[j]);if z>=P as u32{z-P as u32}else{z}});}core::hint::black_box(a);mark(105);
mark(106);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(raw[j])));}core::hint::black_box(a);mark(107);
mark(110);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(a[j]) as u64*core::hint::black_box(b[0]) as u64));}core::hint::black_box(a);mark(111);
mark(112);for _ in 0..128{a=core::hint::black_box(a);}core::hint::black_box(a);mark(113);
let mut acc=[0u64;1];mark(108);for _ in 0..128{let z=mul1(core::hint::black_box(a),core::hint::black_box(b));for j in 0..1{acc[j]+=z[j] as u64;}core::hint::black_box(&mut acc);}let z=acc.map(red);core::hint::black_box(z);mark(109);}
{let mut a:[u32;2]=core::array::from_fn(|i|1234567*(i as u32+seed));let b:[u32;2]=core::array::from_fn(|i|7654321*(i as u32+1));
let raw=a.map(|x|x as u64*2147483646);
mark(200);for _ in 0..128{a=mul2(core::hint::black_box(a),core::hint::black_box(b));}core::hint::black_box(a);mark(201);
mark(202);for _ in 0..128{a=sq2(core::hint::black_box(a));}core::hint::black_box(a);mark(203);
mark(204);for _ in 0..128{a=core::array::from_fn(|j|{let z=core::hint::black_box(a[j])+core::hint::black_box(b[j]);if z>=P as u32{z-P as u32}else{z}});}core::hint::black_box(a);mark(205);
mark(206);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(raw[j])));}core::hint::black_box(a);mark(207);
mark(210);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(a[j]) as u64*core::hint::black_box(b[0]) as u64));}core::hint::black_box(a);mark(211);
mark(212);for _ in 0..128{a=core::hint::black_box(a);}core::hint::black_box(a);mark(213);
let mut acc=[0u64;2];mark(208);for _ in 0..128{let z=mul2(core::hint::black_box(a),core::hint::black_box(b));for j in 0..2{acc[j]+=z[j] as u64;}core::hint::black_box(&mut acc);}let z=acc.map(red);core::hint::black_box(z);mark(209);}
{let mut a:[u32;4]=core::array::from_fn(|i|1234567*(i as u32+seed));let b:[u32;4]=core::array::from_fn(|i|7654321*(i as u32+1));
let raw=a.map(|x|x as u64*2147483646);
mark(400);for _ in 0..128{a=mul4(core::hint::black_box(a),core::hint::black_box(b));}core::hint::black_box(a);mark(401);
mark(402);for _ in 0..128{a=sq4(core::hint::black_box(a));}core::hint::black_box(a);mark(403);
mark(404);for _ in 0..128{a=core::array::from_fn(|j|{let z=core::hint::black_box(a[j])+core::hint::black_box(b[j]);if z>=P as u32{z-P as u32}else{z}});}core::hint::black_box(a);mark(405);
mark(406);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(raw[j])));}core::hint::black_box(a);mark(407);
mark(410);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(a[j]) as u64*core::hint::black_box(b[0]) as u64));}core::hint::black_box(a);mark(411);
mark(412);for _ in 0..128{a=core::hint::black_box(a);}core::hint::black_box(a);mark(413);
let mut acc=[0u64;4];mark(408);for _ in 0..128{let z=mul4(core::hint::black_box(a),core::hint::black_box(b));for j in 0..4{acc[j]+=z[j] as u64;}core::hint::black_box(&mut acc);}let z=acc.map(red);core::hint::black_box(z);mark(409);}
{let mut a:[u32;5]=core::array::from_fn(|i|1234567*(i as u32+seed));let b:[u32;5]=core::array::from_fn(|i|7654321*(i as u32+1));
let raw=a.map(|x|x as u64*2147483646);
mark(500);for _ in 0..128{a=mul5(core::hint::black_box(a),core::hint::black_box(b));}core::hint::black_box(a);mark(501);
mark(502);for _ in 0..128{a=sq5(core::hint::black_box(a));}core::hint::black_box(a);mark(503);
mark(504);for _ in 0..128{a=core::array::from_fn(|j|{let z=core::hint::black_box(a[j])+core::hint::black_box(b[j]);if z>=P as u32{z-P as u32}else{z}});}core::hint::black_box(a);mark(505);
mark(506);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(raw[j])));}core::hint::black_box(a);mark(507);
mark(510);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(a[j]) as u64*core::hint::black_box(b[0]) as u64));}core::hint::black_box(a);mark(511);
mark(512);for _ in 0..128{a=core::hint::black_box(a);}core::hint::black_box(a);mark(513);
let mut acc=[0u64;5];mark(508);for _ in 0..128{let z=mul5(core::hint::black_box(a),core::hint::black_box(b));for j in 0..5{acc[j]+=z[j] as u64;}core::hint::black_box(&mut acc);}let z=acc.map(red);core::hint::black_box(z);mark(509);}
{let mut a:[u32;6]=core::array::from_fn(|i|1234567*(i as u32+seed));let b:[u32;6]=core::array::from_fn(|i|7654321*(i as u32+1));
let raw=a.map(|x|x as u64*2147483646);
mark(600);for _ in 0..128{a=mul6(core::hint::black_box(a),core::hint::black_box(b));}core::hint::black_box(a);mark(601);
mark(602);for _ in 0..128{a=sq6(core::hint::black_box(a));}core::hint::black_box(a);mark(603);
mark(604);for _ in 0..128{a=core::array::from_fn(|j|{let z=core::hint::black_box(a[j])+core::hint::black_box(b[j]);if z>=P as u32{z-P as u32}else{z}});}core::hint::black_box(a);mark(605);
mark(606);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(raw[j])));}core::hint::black_box(a);mark(607);
mark(610);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(a[j]) as u64*core::hint::black_box(b[0]) as u64));}core::hint::black_box(a);mark(611);
mark(612);for _ in 0..128{a=core::hint::black_box(a);}core::hint::black_box(a);mark(613);
let mut acc=[0u64;6];mark(608);for _ in 0..128{let z=mul6(core::hint::black_box(a),core::hint::black_box(b));for j in 0..6{acc[j]+=z[j] as u64;}core::hint::black_box(&mut acc);}let z=acc.map(red);core::hint::black_box(z);mark(609);}
{let mut a:[u32;8]=core::array::from_fn(|i|1234567*(i as u32+seed));let b:[u32;8]=core::array::from_fn(|i|7654321*(i as u32+1));
let raw=a.map(|x|x as u64*2147483646);
mark(800);for _ in 0..128{a=mul8(core::hint::black_box(a),core::hint::black_box(b));}core::hint::black_box(a);mark(801);
mark(802);for _ in 0..128{a=sq8(core::hint::black_box(a));}core::hint::black_box(a);mark(803);
mark(804);for _ in 0..128{a=core::array::from_fn(|j|{let z=core::hint::black_box(a[j])+core::hint::black_box(b[j]);if z>=P as u32{z-P as u32}else{z}});}core::hint::black_box(a);mark(805);
mark(806);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(raw[j])));}core::hint::black_box(a);mark(807);
mark(810);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(a[j]) as u64*core::hint::black_box(b[0]) as u64));}core::hint::black_box(a);mark(811);
mark(812);for _ in 0..128{a=core::hint::black_box(a);}core::hint::black_box(a);mark(813);
let mut acc=[0u64;8];mark(808);for _ in 0..128{let z=wide(core::hint::black_box(a)).opening2_product_folds(wide(core::hint::black_box(b)));for j in 0..8{acc[j]+=z[j] as u64;}core::hint::black_box(&mut acc);}let z=acc.map(red);core::hint::black_box(z);mark(809);}
{let mut a:[u32;12]=core::array::from_fn(|i|1234567*(i as u32+seed));let b:[u32;12]=core::array::from_fn(|i|7654321*(i as u32+1));
let raw=a.map(|x|x as u64*2147483646);
mark(1200);for _ in 0..128{a=mul12(core::hint::black_box(a),core::hint::black_box(b));}core::hint::black_box(a);mark(1201);
mark(1202);for _ in 0..128{a=sq12(core::hint::black_box(a));}core::hint::black_box(a);mark(1203);
mark(1204);for _ in 0..128{a=core::array::from_fn(|j|{let z=core::hint::black_box(a[j])+core::hint::black_box(b[j]);if z>=P as u32{z-P as u32}else{z}});}core::hint::black_box(a);mark(1205);
mark(1206);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(raw[j])));}core::hint::black_box(a);mark(1207);
mark(1210);for _ in 0..128{a=core::array::from_fn(|j|red(core::hint::black_box(a[j]) as u64*core::hint::black_box(b[0]) as u64));}core::hint::black_box(a);mark(1211);
mark(1212);for _ in 0..128{a=core::hint::black_box(a);}core::hint::black_box(a);mark(1213);
let mut acc=[0u64;12];mark(1208);for _ in 0..128{let z=mul12(core::hint::black_box(a),core::hint::black_box(b));for j in 0..12{acc[j]+=z[j] as u64;}core::hint::black_box(&mut acc);}let z=acc.map(red);core::hint::black_box(z);mark(1209);}
Ok(())}
