const P:u64=2147483647;
#[inline(always)] fn fold(x:u64)->u64 {(x&P)+(x>>31)}
#[inline(always)] fn red(x:u64)->u32 {let x=fold(fold(x));(if x>=P{x-P}else{x}) as u32}
#[inline(always)] fn mul2(a:[u32;2],b:[u32;2])->[u32;2] {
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
}fn generic(a:&[u32],b:&[u32],f:&[i128])->Vec<u32>{
let n=a.len();let mut c=vec![0i128;2*n-1];
for i in 0..n {for j in 0..n {c[i+j]+=a[i] as i128*b[j] as i128;}}
for k in (n..c.len()).rev(){let t=c[k];for j in 0..n{c[k-n+j]-=t*f[j];}}
c[..n].iter().map(|x|x.rem_euclid(P as i128) as u32).collect()}
fn main(){assert!(!cfg!(debug_assertions));let mut seed=17u64;
let mut next=||{seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;(seed%P) as u32};
for case in 0..10000 {let a:[u32;2]=core::array::from_fn(|_|if case==0{0}else if case==1{P as u32-1}else{next()});let b:[u32;2]=core::array::from_fn(|_|if case==0{0}else if case==1{P as u32-1}else{next()});let z=mul2(a,b);assert_eq!(z.to_vec(),generic(&a.to_vec(),&b.to_vec(),&[1, 0, 1]));let z=mul2(a,a);assert_eq!(z.to_vec(),generic(&a.to_vec(),&a.to_vec(),&[1, 0, 1]));let z:[u32;2]=core::array::from_fn(|j|{let z=a[j]+b[j];if z>=P as u32{z-P as u32}else{z}});assert_eq!(z.to_vec(),(0..2).map(|j|((a[j] as u64+b[j] as u64)%P) as u32).collect::<Vec<_>>());for j in 0..2{let raw=a[j] as u64*b[j] as u64;assert_eq!(red(raw),(raw%P) as u32);}}
println!("degree 2: 10000 products, squares, additions and reductions passed");
for case in 0..10000 {let a:[u32;5]=core::array::from_fn(|_|if case==0{0}else if case==1{P as u32-1}else{next()});let b:[u32;5]=core::array::from_fn(|_|if case==0{0}else if case==1{P as u32-1}else{next()});let z=mul5(a,b);assert_eq!(z.to_vec(),generic(&a.to_vec(),&b.to_vec(),&[-6, -1, 0, 0, 0, 1]));let z=mul5(a,a);assert_eq!(z.to_vec(),generic(&a.to_vec(),&a.to_vec(),&[-6, -1, 0, 0, 0, 1]));let z:[u32;5]=core::array::from_fn(|j|{let z=a[j]+b[j];if z>=P as u32{z-P as u32}else{z}});assert_eq!(z.to_vec(),(0..5).map(|j|((a[j] as u64+b[j] as u64)%P) as u32).collect::<Vec<_>>());for j in 0..5{let raw=a[j] as u64*b[j] as u64;assert_eq!(red(raw),(raw%P) as u32);}}
println!("degree 5: 10000 products, squares, additions and reductions passed");
for case in 0..10000 {let a:[u32;6]=core::array::from_fn(|_|if case==0{0}else if case==1{P as u32-1}else{next()});let b:[u32;6]=core::array::from_fn(|_|if case==0{0}else if case==1{P as u32-1}else{next()});let z=mul6(a,b);assert_eq!((0..6).map(|j|if j<3{red(z[2*j] as u64+2*P-2*z[2*j+1] as u64)}else{z[2*(j-3)+1]}).collect::<Vec<_>>(),generic(&(0..6).map(|j|if j<3{red(a[2*j] as u64+2*P-2*a[2*j+1] as u64)}else{a[2*(j-3)+1]}).collect::<Vec<_>>(),&(0..6).map(|j|if j<3{red(b[2*j] as u64+2*P-2*b[2*j+1] as u64)}else{b[2*(j-3)+1]}).collect::<Vec<_>>(),&[5, 0, 0, -4, 0, 0, 1]));let z=mul6(a,a);assert_eq!((0..6).map(|j|if j<3{red(z[2*j] as u64+2*P-2*z[2*j+1] as u64)}else{z[2*(j-3)+1]}).collect::<Vec<_>>(),generic(&(0..6).map(|j|if j<3{red(a[2*j] as u64+2*P-2*a[2*j+1] as u64)}else{a[2*(j-3)+1]}).collect::<Vec<_>>(),&(0..6).map(|j|if j<3{red(a[2*j] as u64+2*P-2*a[2*j+1] as u64)}else{a[2*(j-3)+1]}).collect::<Vec<_>>(),&[5, 0, 0, -4, 0, 0, 1]));let z:[u32;6]=core::array::from_fn(|j|{let z=a[j]+b[j];if z>=P as u32{z-P as u32}else{z}});assert_eq!(z.to_vec(),(0..6).map(|j|((a[j] as u64+b[j] as u64)%P) as u32).collect::<Vec<_>>());for j in 0..6{let raw=a[j] as u64*b[j] as u64;assert_eq!(red(raw),(raw%P) as u32);}}
println!("degree 6: 10000 products, squares, additions and reductions passed");
for case in 0..10000 {let a:[u32;12]=core::array::from_fn(|_|if case==0{0}else if case==1{P as u32-1}else{next()});let b:[u32;12]=core::array::from_fn(|_|if case==0{0}else if case==1{P as u32-1}else{next()});let z=mul12(a,b);assert_eq!((0..12).map(|j|if j<6{red(z[2*j] as u64+2*P-2*z[2*j+1] as u64)}else{z[2*(j-6)+1]}).collect::<Vec<_>>(),generic(&(0..12).map(|j|if j<6{red(a[2*j] as u64+2*P-2*a[2*j+1] as u64)}else{a[2*(j-6)+1]}).collect::<Vec<_>>(),&(0..12).map(|j|if j<6{red(b[2*j] as u64+2*P-2*b[2*j+1] as u64)}else{b[2*(j-6)+1]}).collect::<Vec<_>>(),&[5, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 1]));let z=mul12(a,a);assert_eq!((0..12).map(|j|if j<6{red(z[2*j] as u64+2*P-2*z[2*j+1] as u64)}else{z[2*(j-6)+1]}).collect::<Vec<_>>(),generic(&(0..12).map(|j|if j<6{red(a[2*j] as u64+2*P-2*a[2*j+1] as u64)}else{a[2*(j-6)+1]}).collect::<Vec<_>>(),&(0..12).map(|j|if j<6{red(a[2*j] as u64+2*P-2*a[2*j+1] as u64)}else{a[2*(j-6)+1]}).collect::<Vec<_>>(),&[5, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 1]));let z:[u32;12]=core::array::from_fn(|j|{let z=a[j]+b[j];if z>=P as u32{z-P as u32}else{z}});assert_eq!(z.to_vec(),(0..12).map(|j|((a[j] as u64+b[j] as u64)%P) as u32).collect::<Vec<_>>());for j in 0..12{let raw=a[j] as u64*b[j] as u64;assert_eq!(red(raw),(raw%P) as u32);}}
println!("degree 12: 10000 products, squares, additions and reductions passed");
}
