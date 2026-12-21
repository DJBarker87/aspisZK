// Invert the first 256 fibres of each tree, then expand in callback order.
// The optional output is a byte stream, suitable for cmp against the recording.
use sha2::{Digest, Sha256};
use std::{env, fs, io::{self, Write, BufWriter}};
const P: u64 = 2147483647;
const N: usize = 1 << 21;
type Hash = [u8;32];
fn word(s: &[u8]) -> usize {u32::from_le_bytes(s[..4].try_into().unwrap()) as usize}
fn add(a:u64,b:u64)->u64 { (a+b)%P }
fn sub(a:u64,b:u64)->u64 { (a+P-b)%P }
fn mul(a:u64,b:u64)->u64 { a*b%P }
fn inv(x:u64)->u64 {
    assert_ne!(x,0);
    (0..31).rev().fold(1,|r,k| mul(mul(r,r),if (P-2)>>k&1==1{x}else{1}))
}
fn xy(q:usize)->(u64,u64){
    let n=128+512*((q as u32).reverse_bits() as u64>>11);
    (0..31).rev().fold((1,0),|(x,y),k|{
        let (a,b)=(sub(mul(x,x),mul(y,y)),mul(2*x,y));
        if n>>k&1==0 {(a,b)} else {(sub(2*a,mul(b,1268011823)),add(2*b,mul(a,1268011823)))}
    })
}
fn twice(x:u64)->u64 { sub(mul(2*x,x),1) }

// Interleave the four lanes as 1, y, x, xy. Folded leaves already
// contain four consecutive line evaluations, without a circle transform.
fn circle(row:&mut [u64],q:usize,inverse:bool) {
    let (x,y)=xy(q);
    let d=row.len()/4;
    let factors=[1,y,x,mul(x,y)].map(|a|if inverse{inv(4*a%P)}else{a});
    for j in 0..d {
        let [a,b,c,e]=std::array::from_fn(|i|mul(row[i*d+j],if inverse{1}else{factors[i]}));
        let t=[add(add(a,b),add(c,e)),sub(add(a,e),add(b,c)),
            sub(add(a,b),add(c,e)),sub(add(a,c),add(b,e))];
        // The inverse Walsh matrix is the transpose.
        let u=if inverse {t} else {[t[0],t[3],t[1],t[2]]};
        for i in 0..4 {row[i*d+j]=mul(u[i],if inverse{factors[i]}else{1});}
    }
}

fn transform(a:&mut [u64],start:usize,inverse:bool){
    let width=a.len()/256;
    let xs:Vec<_>=(0..256).map(|i|twice(xy(start+i).0)).collect();
    let mut tmp=vec![0;a.len()];
    for step in 0..8 {
        let k=if inverse{step}else{7-step};
        let m=128>>k;
        for j in 0..m {
            let mut t=xs[j<<(k+1)];
            for _ in 0..k {t=twice(t);}
            if inverse {t=inv(2*t%P);}
            for g in 0..1<<k {
                let i=(j*(2<<k)+g)*width;
                let l=i+(width<<k);
                for r in 0..width {
                    let (u,v)=(a[i+r],a[l+r]);
                    (tmp[i+r],tmp[l+r])=if inverse{
                        (mul(add(u,v),1<<30),mul(sub(u,v),t))
                    }else{(add(u,mul(t,v)),sub(u,mul(t,v)))};
                }
            }
        }
        a.copy_from_slice(&tmp);
    }
}

struct Stream {
    sha: Sha256, out:BufWriter<Box<dyn Write>>, calls:usize, bytes:usize
}
impl Stream {
    fn push(&mut self,s:&[u8]){
        self.sha.update(s);
        self.out.write_all(s).unwrap();
        self.bytes+=s.len();
    }
    fn query(&mut self,s:&[u8])->Hash{
        let digest:Hash=Sha256::digest(s).into();
        self.push(&(s.len() as u32).to_le_bytes());
        self.push(s);
        self.push(&digest);
        self.calls+=1;
        digest
    }
    fn literal(&mut self,mut s:&[u8]){
        while !s.is_empty(){
            let n=word(s);
            let msg=&s[4..4+n];
            assert_eq!(self.query(msg),s[4+n..36+n]);
            s=&s[36+n..];
        }
    }
    fn reduce(&mut self,src:&mut [Hash])->Hash{
        let mut input=[0;66];
        input[..2].copy_from_slice(&[0x52,2]);
        let mut n=src.len();
        while n>1 {
            for j in 0..n/2 {
                input[2..34].copy_from_slice(&src[2*j]);
                input[34..].copy_from_slice(&src[2*j+1]);
                src[j]=self.query(&input);
            }
            n/=2;
        }
        src[0]
    }
    fn tree(&mut self,tag:u8,size:usize,s:&[u8])->Hash{
        let folded=tag==0x72;
        let mut salt=[0;36];
        salt[..32].copy_from_slice(&s[4..36]);
        let mut leaf=vec![0;size+34];
        leaf[..2].copy_from_slice(&[16,tag]);
        let mut a=Vec::new();
        for (q,rec) in s.chunks_exact(size+142).take(if folded{64}else{256}).enumerate(){
            let mut row:Vec<_>=rec[78..78+size].chunks_exact(4).map(|b|word(b) as u64).collect();
            assert!(row.iter().all(|&v|v<P));
            if !folded {circle(&mut row,q,true);}
            a.extend(row);
        }
        transform(&mut a,0,true);
        let mut top=Vec::new();
        let mut level=Vec::new();
        let mut buf=a.clone();
        let mut q=0;
        while q<N {
            if !folded || q<N/4 {
                buf.copy_from_slice(&a);
                transform(&mut buf,if folded{4*q}else{q},false);
            }else{buf.fill(0);}
            for row in buf.chunks_exact_mut(size/4) {
                if !folded {circle(row,q,false);}
                salt[32..].copy_from_slice(&(q as u32).to_le_bytes());
                let answer=self.query(&salt);
                for (b,&v) in leaf[2..2+size].chunks_exact_mut(4).zip(row.iter()){
                    b.copy_from_slice(&(v as u32).to_le_bytes());
                }
                leaf[2+size..].copy_from_slice(&answer);
                if q<256 {
                    let i=q*(size+142);
                    assert_eq!(salt,s[i+4..i+40]);
                    assert_eq!(answer,s[i+40..i+72]);
                    assert_eq!(&leaf[..],&s[i+76..i+110+size],"leaf {q}");
                }
                let digest=self.query(&leaf);
                if q<256 {
                    let i=q*(size+142)+110+size;
                    assert_eq!(digest,s[i..i+32]);
                }
                level.push(digest);
                q+=1;
            }
            if level.len()==if folded{256}else{1024}{
                for block in level.chunks_exact_mut(256){top.push(self.reduce(block));}
                level.clear();
            }
        }
        self.reduce(&mut top)
    }
}
fn main(){
    let raw=fs::read(env::args().nth(1).unwrap()).unwrap();
    let mut s=raw.as_slice();
    let out:Box<dyn Write>=match env::args().nth(2) {
        None=>Box::new(io::sink()),Some(path)=>Box::new(fs::File::create_new(path).unwrap())};
    let mut stream=Stream{sha:Sha256::new(),calls:0,bytes:0,out:BufWriter::with_capacity(1<<20,out)};
    for (tag,size) in [(0x71,512),(0xf1,160),(0x72,160)]{
        let n=word(s);
        stream.literal(&s[4..4+n]);
        s=&s[4+n..];
        let m=256*(size+142);
        let start=stream.calls;
        let root=stream.tree(tag,size,&s[..m]);
        assert_eq!(root,s[m..m+32]);
        println!("{tag:x} {start} {} {}",stream.calls-1,root.map(|v|format!("{v:02x}")).concat());
        s=&s[m+32..];
    }
    stream.literal(s);
    stream.out.flush().unwrap();
    println!("{} {} {:x}",stream.calls,stream.bytes,stream.sha.finalize());
}
