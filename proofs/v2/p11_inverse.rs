// Select pivot rows and columns, then invert their square intersection.
use std::io::{self, Read};
const P: u64 = 2147483647;

fn inverse(mut x: u64) -> u64 {
    let mut z = 1;
    for i in 0..31 {
        if ((P-2) >> i) & 1 == 1 { z = z*x % P; }
        x = x*x % P;
    }
    z
}

fn pivot(a: &mut [Vec<u64>], r: usize, j: usize) {
    let inv = inverse(a[r][j]);
    assert_ne!(inv, 0);
    for x in &mut a[r] { *x = *x*inv % P; }
    let v = a[r].clone();
    for (i, row) in a.iter_mut().enumerate() {
        if i == r || row[j] == 0 { continue; }
        let m = P-row[j];
        for (x,y) in row.iter_mut().zip(&v) { *x = (*x + m*y) % P; }
    }
}

fn main() {
    let mut b = Vec::new();
    io::stdin().read_to_end(&mut b).unwrap();
    let mut w = b.chunks_exact(4).map(|v| u32::from_le_bytes(v.try_into().unwrap()) as usize);
    let (m,n) = (w.next().unwrap(), w.next().unwrap());
    let raw: Vec<Vec<u64>> = (0..m).map(|_| (0..n).map(|_| w.next().unwrap() as u64).collect()).collect();
    assert!(w.next().is_none() && raw.iter().flatten().all(|&x| x<P));
    let mut a = raw.clone();
    let mut rows = (0..m).collect::<Vec<_>>();
    let mut cols = Vec::new();
    for j in 0..n {
        let r = cols.len();
        if let Some(i) = (r..m).find(|&i| a[i][j]!=0) {
            rows.swap(i,r);
            a.swap(i,r);
            cols.push(j);
            pivot(&mut a,r,j);
        }
    }
    let r = cols.len();
    rows.truncate(r);
    let mut c: Vec<Vec<_>> = rows.iter().enumerate().map(|(k,&i)|
        cols.iter().map(|&j| raw[i][j]).chain((0..r).map(|j| (j==k) as u64)).collect()).collect();
    for i in 0..r { pivot(&mut c,i,i); }
    println!("{rows:?}\n{cols:?}");
    for j in 0..r { println!("{:?}",c.iter().map(|v| v[r+j]).collect::<Vec<_>>()); }
}
