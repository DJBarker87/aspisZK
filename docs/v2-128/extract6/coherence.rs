// Independent of the compression transform. Invert the 108 right hand
// sides of assembleRowM2 separately on each aligned 256-fibre block.
use std::collections::HashSet;

const P: u64 = 2147483647;
const N: usize = 1 << 21;
const WIDTH: usize = 108;

fn plus(x: u64, y: u64) -> u64 { (x + y) % P }
fn minus(x: u64, y: u64) -> u64 { (x + P - y) % P }
fn times(x: u64, y: u64) -> u64 { x * y % P }
fn double(x: u64) -> u64 { minus(times(x, 2*x), 1) }

fn inverse(x: u64) -> u64 {
    assert_ne!(x, 0);
    let mut a = x;
    for i in (0..30).rev() {
        a = times(a,a);
        if i != 1 { a = times(a,x); }
    }
    assert_eq!(times(a,x),1);
    a
}

fn point(index: u32) -> (u64,u64) {
    let (mut x, mut y) = (1,0);
    let mut g = (2,1268011823);
    let mut n = 128 + 512 * (index.reverse_bits() >> 11);
    while n > 0 {
        if n % 2 == 1 {
            (x,y) = (minus(times(x,g.0),times(y,g.1)), plus(times(x,g.1),times(y,g.0)));
        }
        g = (double(g.0), times(2*g.0,g.1));
        n >>= 1;
    }
    (x,y)
}

// The clearing factors cancel in Cost3.decodeC1LeafScaledM3 followed
// by Cost2.circleInv4M2. Check both inverses at each point.
fn row(q: usize, k: &[u8], dest: &mut [u64]) -> u64 {
    let (x,y) = point(q as u32);
    for mut d in [plus(1,x),minus(1,x)] {
        for _ in 0..9 { d = times(d,d); }
        assert_eq!(times(times(65536,inverse(d)),times(32768,d)),1);
    }
    let scales = [1,y,x,times(x,y)].map(|v| inverse(4*v % P));
    for j in 0..27 {
        let [a,b,c,d] = std::array::from_fn(|i| {
            let p = 2 + 128*i + 4*j;
            u32::from_le_bytes(k[p..p+4].try_into().unwrap()) as u64
        });
        let (r,s,t,u) = (plus(a,b),minus(a,b),plus(d,c),minus(d,c));
        for (i,v) in [plus(r,t),plus(s,u),minus(r,t),minus(s,u)].into_iter().enumerate() {
            dest[j*4+i] = times(v,scales[i]);
        }
    }
    double(x)
}

// f(z) = g(2z²-1) + z h(2z²-1). The low bit indexes g versus h.
// At the next level concatenate both right hand sides and solve again.
fn solve(nodes: &mut [u64;256], rhs: &mut [u64]) {
    let mut width = WIDTH;
    for round in 0..8 {
        for (i,rows) in rhs.chunks_exact_mut(width*2).enumerate() {
            let x = nodes[i*2];
            assert_eq!(plus(x,nodes[i*2+1]),0);
            let inv = inverse(plus(x,x));
            nodes[i] = double(x);
            let (g,h) = rows.split_at_mut(width);
            for j in 0..width {
                let (a,b) = (g[j],h[j]);
                g[j] = times(plus(a,b),1<<30);
                h[j] = times(minus(a,b),inv);
            }
        }
        width = (WIDTH*2) << round;
    }
}

pub fn check(path: &str) {
    let mut first = Vec::new();
    let mut block = vec![0;256*WIDTH];
    let mut nodes = [0;256];
    let mut seen = HashSet::with_capacity(3*N);
    let (mut q,mut parents) = (0,0);
    super::visit(path, |k,d| {
        if parents == N-1 { return; }
        if k.len() < 36 { return; }
        let fresh = seen.insert(d);
        if k.len() == 546 && k[..2] == [16,113] {
            assert!(fresh && q < N);
            let i = q % 256;
            nodes[i] = row(q,k,&mut block[i*WIDTH..]);
            q += 1;
            if q % 256 == 0 {
                solve(&mut nodes,&mut block);
                if q == 256 { first.extend_from_slice(&block); }
                assert!(block == first, "coefficient mismatch ending at {q}");
            }
        } else if q > 0 && k.len() == 66 && k[..2] == [82,2] {
            assert!(fresh);
            parents += 1;
        }
    });
    assert_eq!((q,parents),(N,N-1));
    println!("C1 {q} leaves {parents} parents, {} equal systems of 256 by {WIDTH}",q/256);
}
