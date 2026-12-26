from pathlib import Path
examples=Path('crates/aspis-r1-cost-probe/examples')
s=(examples/'copy_rank.rs').read_text()
i=s.index('    // Set each wide challenge')
s=s[:i]+'''
    let claims=sem.claims.map(|r|r.map(E::from_qm31));
    let alpha=sem.alpha.map(E::from_qm31);
    let expected=public.terminal_v2(&sem.claims,&sem.alpha,&sem.challenges,&wide).unwrap();
    assert_eq!(public.terminal_point(&claims,&alpha,&wide).unwrap(),expected);
    let lift=|i|K::from_cm31(CM31::from_m31(M31(i)));
    let mut seed=0x9354_7777_c464_27bfu64;
    let mut draw=||{
        seed ^= seed<<13;
        seed ^= seed>>7;
        seed ^= seed<<17;
        (seed as u32)%2147483647
    };
    // Restrict the multivariate terminal to a line through E. Recover its
    // value at v from evaluations of the original implementation over K.
    const SAMPLES:usize=301;
    for case in 0..3 {
        let x:[E;10]=core::array::from_fn(|_| {
            let [a,b,z,w,c]=core::array::from_fn(|_| draw());
            E::from_limbs([a%(1<<29),(1<<29)+b%(1<<30),z,w,c%(1<<29),0,0,0]).unwrap()
        });
        let y:[[E;29];3]=core::array::from_fn(|_|core::array::from_fn(|_| E::from_limbs(core::array::from_fn(|_|draw())).unwrap()));
        let actual=public.terminal_point(&y,&x,&wide).unwrap();
        let mut result=E::ZERO;
        for i in 0..SAMPLES {
            let at=|a:E|a.c0().add(a.c1().mul_m31(M31(i as u32)));
            let value=public.terminal_v2(&y.map(|r|r.map(at)),&x.map(at),&sem.challenges,&wide).unwrap();
            let mut num=E::ONE;
            let mut den=M31::ONE;
            for j in 0..SAMPLES {
                if j!=i {
                    num=num.mul(E::V.sub(E::from_qm31(lift(j as u32))));
                    den=den.mul(M31(i as u32).sub(M31(j as u32)));
                }
            }
            result=result.add(num.mul(value).mul_m31(den.inv()));
        }
        assert_eq!(actual,result,"case {case}");
    }
    println!("Terminal matched the fixture and three interpolated E evaluations");
}
'''
(examples/'point_check.rs').write_text(s)
