use aspis_core::field::WideExact as E;
use aspis_statement::pool_v1::point_field::Prepared;
fn main(){
    assert!(!cfg!(debug_assertions));
    let mut state=1u64;
    let mut next=||{state^=state<<13;state^=state>>7;state^=state<<17;(state%2147483647) as u32};
    for j in 0..4096 {
        let mut x=core::array::from_fn(|_|next());
        let mut y=core::array::from_fn(|_|next());
        if j<16 {x=[if j&1==0 {0}else{2147483646};8];y=[if j&2==0 {0}else{2147483646};8];}
        if j%4==0 {x[4..].fill(0);}else if j%4==1 {x[5..].fill(0);}
        let x=E::from_limbs(x).unwrap();let y=E::from_limbs(y).unwrap();
        assert_eq!(Prepared::new(x).mul(y),x.mul(y));
    }
    println!("4096 prepared eight-limb products agree with generic multiplication");
}
