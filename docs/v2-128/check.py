"""Generate a Rust differential test with an independent polynomial product."""
from kernel import kernel
for n in (2,3,4):
    print(kernel(n))
print(kernel(4,True).replace("horner8","lazy8"))
print("""
const P:i128=2147483647;
fn main() {
    let mut seed = 47u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 32) % (P as u64)
    };
""")
for n in (2,3,4,5):
    name = 'lazy8' if n==5 else 'horner'+str(2*n)
    n=min(n,4)
    print("""
    {
        const N:usize = DEG;
        for case in 0..10000 {
            let mut v = || match case { 0 => 0, 1 => P as u64 - 1, _ => next() };
            let x = [();2*N].map(|_|v());
            let p = [();28].map(|_|[();2*N].map(|_|v()));
            let mut a = [0i128;2*N];
            for row in p.iter().rev() {
                let mut c = row.map(i128::from);
                for i in 0..N {
                    for j in 0..N {
                        let (r,s) = (a[2*i],a[2*i+1]);
                        let (u,v) = (x[2*j] as i128,x[2*j+1] as i128);
                        let (h,k) = (r*u-s*v,r*v+s*u);
                        let idx = 2*((i+j)%N);
                        let (h,k) = if i+j>=N {(2*h-k,h+2*k)} else {(h,k)};
                        c[idx]+=h;
                        c[idx+1]+=k;
                    }
                }
                a = c.map(|z|z.rem_euclid(P));
            }
            assert_eq!(a, DIM(x,&p).map(i128::from));
        }
        println!("degree {} passed 10000 cases",2*N);
    }""".replace('DEG',str(n)).replace('DIM',name))
print('}')
