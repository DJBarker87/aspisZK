use aspis_core::field::{QM31, WideExact as E};

fn main() {
    const P: u32 = 2147483647;
    let mut seed = 0x8eed_1247_aa32_f892u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed as u32) % P
    };
    for case in 0..4096 {
        let mut draw = || E::from_limbs(core::array::from_fn(|_| match case {
            0 => 0,
            1 => P - 1,
            2..=1023 => [0, 1, P-2, P-1][next() as usize % 4],
            _ => next(),
        })).unwrap();
        let [a,b,z,w,c,_,_,_] = draw().to_limbs();
        let x = E::from_limbs([a % (1<<29), (1<<29) + b % (1<<30), z,w,c % (1<<29),0,0,0]).unwrap();
        let coefficients: [E; 28] = core::array::from_fn(|_| draw());
        let reference = coefficients.iter().rev().fold(E::ZERO, |a,b| a.mul(x).add(*b));
        let order = |q:E| {
            let [a,b,c,d,e,f,g,h] = q.to_limbs();
            [a,b,e,f,c,d,g,h].map(u64::from)
        };
        assert_eq!(horner_k(x, &coefficients.map(order)), order(reference), "case {case}");
    }
    println!("4096 polynomial evaluations agreed");
}
fn horner_k(alpha: E, p: &[[u64;8];28]) -> [u64;8] {
    const P: u64 = 2147483647;
    let fold = |v:u64| (v & P) + (v >> 31);
    let red = |v:u64| { let v=fold(fold(v)); if v>=P {v-P} else {v} };
    let [x,y,z,w,c,_,_,_] = alpha.to_limbs().map(u64::from);
    let r = red(2*z + P - w);
    let t = red(z + 2*w);
    let mut a = p[27];
    // The two K components occupy slots (0,1,4,5) and (2,3,6,7).
    // x + max(y,P-y) <= P. The remaining factors sum to at most
    // 2P + 3c < 3P, including the wraparound from v^4 = 2 + i.
    for j in (0..27).rev() {
        a = [
            red(a[0]*x+a[1]*(P-y)+a[4]*r+a[5]*(P-t)+2*c*a[6]+c*(P-a[7])+p[j][0]),
            red(a[0]*y+a[1]*x+a[4]*t+a[5]*r+c*a[6]+2*c*a[7]+p[j][1]),
            red(a[2]*x+a[3]*(P-y)+a[6]*r+a[7]*(P-t)+c*a[0]+p[j][2]),
            red(a[2]*y+a[3]*x+a[6]*t+a[7]*r+c*a[1]+p[j][3]),
            red(a[0]*z+a[1]*(P-w)+a[4]*x+a[5]*(P-y)+c*a[2]+p[j][4]),
            red(a[0]*w+a[1]*z+a[4]*y+a[5]*x+c*a[3]+p[j][5]),
            red(a[2]*z+a[3]*(P-w)+a[6]*x+a[7]*(P-y)+c*a[4]+p[j][6]),
            red(a[2]*w+a[3]*z+a[6]*y+a[7]*x+c*a[5]+p[j][7]),
        ];
    }
    a
}
