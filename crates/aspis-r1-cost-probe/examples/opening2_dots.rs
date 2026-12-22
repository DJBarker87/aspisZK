use aspis_core::field::{WideExact as E,M31};
use aspis_statement::pool_v1::point_field::{DenseDot,ScalarDot};
fn main(){
    assert!(!cfg!(debug_assertions));
    let mut state=1u64;
    let mut next=||{state^=state<<13;state^=state>>7;state^=state<<17;(state%2147483647) as u32};
    for case in 0..4096 {
        let n=if case==0 {4096}else {case%65};
        let mut dense=DenseDot::new();let mut scalar=ScalarDot::new();
        let mut d=E::ZERO;let mut s=E::ZERO;
        for _ in 0..n {
            let mut x=core::array::from_fn(|_|next());
            let mut y=core::array::from_fn(|_|next());
            let mut w=next();
            if case<3 {x=[if case==1 {0}else{2147483646};8];y=x;w=x[0];}
            let x=E::from_limbs(x).unwrap();let y=E::from_limbs(y).unwrap();let w=M31(w);
            dense.push(x,y);scalar.push(x,w);
            d=d.add(x.opening2_reference_mul(y));s=s.add(x.mul_m31(w));
        }
        assert_eq!(dense.finish(),d);assert_eq!(scalar.finish(),s);
    }
    println!("4096 dense and scalar dot cases agree, including 4096 maximal terms");
}
