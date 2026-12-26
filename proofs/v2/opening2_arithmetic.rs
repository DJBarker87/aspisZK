use aspis_core::field::WideExact as E;
fn main(){
    assert!(!cfg!(debug_assertions));
    let mut state=1u64;
    let mut next=||{state^=state<<13;state^=state>>7;state^=state<<17;(state%2147483647) as u32};
    let edges=[0,1,2,1073741823,2147483645,2147483646];
    let mut count=0;
    for i in 0..12000 {
        let mut x=core::array::from_fn(|_|next());
        let mut y=core::array::from_fn(|_|next());
        if i<36 {x=[edges[i/6];8];y=[edges[i%6];8];}
        if i%4==0 {x[4..].fill(0);}else if i%4==1 {x[5..].fill(0);}
        let x=E::from_limbs(x).unwrap();let y=E::from_limbs(y).unwrap();
        assert_eq!(x.mul(y),x.opening2_reference_mul(y));
        assert_eq!(x.square(),x.opening2_reference_mul(x));
        count+=1;
    }
    println!("{count} dense products and squares agree with retained generic kernel");
}
