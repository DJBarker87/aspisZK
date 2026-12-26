// Host experiment. The PCS must authenticate the 116 evaluations returned here.
use aspis_core::{Digest32,field::{WideExact as E,QM31}};
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::r1_wire::{self as wire,Error};

#[inline(never)]
pub fn read_state<H:Digest32>(public:Public<'_>, bytes:&[u8],hash:H)->Result<([E;10],alloc::vec::Vec<E>,[u8;32]),Error>{
    let public_bytes=public.public_bytes().map_err(|_|Error::Public)?;
    let root=bytes.get(..32).ok_or(Error::Length{row:0})?;
    let mut state=hash.digest(&[wire::DOMAIN,b"v2-point-five",&[0],&(public_bytes.len() as u32).to_le_bytes(),&public_bytes,root]);
    let mut wide=[E::ZERO;15];
    let mut alpha=[E::ZERO;10];
    let mut running=E::ZERO;
    let mut at=32;
    for row in 0..15u8 {
        let end=at+5+wire::row_shape(row).ok_or(Error::InvalidRow)?.1;
        let record=bytes.get(at..end).ok_or(Error::Length{row})?;
        let payload=wire::parse_record(row,record)?;
        let absorbed=hash.digest(&[&state,&[0,0xa0+row],record]);
        let block=hash.digest(&[&absorbed,&[1]]);
        let sample=crate::sampler::ordinary_sample(&block);
        state=hash.digest(&[&absorbed,&[2]]);
        at=end;
        match row {
            0..=1=>wide[13+row as usize]=sample,
            2=>wide[12]=sample,
            _=>{
                wide[(row-3) as usize]=sample;
                if row==14 {running=wire::decode_values::<1>(row,payload)?[0];}
            }
        }
    }
    for row in 15..25u8 {
        let end=at+5+28*32;
        let record=bytes.get(at..end).ok_or(Error::Length{row})?;
        if record[0]!=2 { return Err(Error::Tag{row}); }
        if record[1..5]!=(28u32*32).to_le_bytes() { return Err(Error::Length{row}); }
        let payload=&record[5..];
        let absorbed=hash.digest(&[&state,&[0,0xa0+row],record]);
        let block=hash.digest(&[&absorbed,&[1]]);
        let sample=crate::sampler::ordinary_sample(&block);
        state=hash.digest(&[&absorbed,&[2]]);
        at=end;
        let i=(row-15) as usize;
        let [a,b,z,w,c,_,_,_]=sample.to_limbs();
        let x=E::from_limbs([a&0x1fff_ffff,(b&0x3fff_ffff)+0x2000_0000,z,w,c&0x1fff_ffff,0,0,0]).ok_or(Error::Public)?;
        alpha[i]=x;
        running=wide_round(row,payload,running,x)?;
    }
    let tail=&bytes[at..];
    let (tag,size)=wire::row_shape(25).unwrap();
    if tail.len()!=size+5 || tail[0]!=tag || tail[1..5]!=(size as u32).to_le_bytes() {
        return Err(Error::Length{row:25});
    }
    let values=decode_row25(&tail[5..])?;
    let claims:&[[E;29];3]=values[..87].as_chunks::<29>().0.try_into().unwrap();
    let terminal=public.terminal_point(claims,&alpha,&wide).map_err(|_|Error::Public)?;
    let mask=values[115].add(E::V.mul(values[114]));
    if running!=mask.add(wide[11].mul(terminal)) {return Err(Error::Terminal);}
    Ok((alpha,values,state))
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

pub fn read<H:Digest32>(public:Public<'_>,bytes:&[u8],hash:H)->Result<([E;10],[E;116]),Error>{
    let (alpha,values,_)=read_state(public,bytes,hash)?;
    Ok((alpha,values.try_into().unwrap()))
}

#[inline(never)]
fn decode_row25(payload:&[u8])->Result<alloc::vec::Vec<E>,Error> {
    use aspis_core::field::{M31, CM31};
    const ONES: u64 = 0x0000_0001_0000_0001;
    const HIGHS: u64 = 0x8000_0000_8000_0000;
    let mut values = aspis_core::r0::heap::filled(116, E::ZERO).map_err(|_| Error::Allocation)?;
    let mut bad = 0u64;
    for (dst, b) in values.iter_mut().zip(payload.chunks_exact(32)) {
        let w0 = u64::from_le_bytes(b[0..8].try_into().unwrap());
        let w1 = u64::from_le_bytes(b[8..16].try_into().unwrap());
        let w2 = u64::from_le_bytes(b[16..24].try_into().unwrap());
        let w3 = u64::from_le_bytes(b[24..32].try_into().unwrap());
        bad |= (w0 | w0.wrapping_add(ONES)) | (w1 | w1.wrapping_add(ONES))
             | (w2 | w2.wrapping_add(ONES)) | (w3 | w3.wrapping_add(ONES));
        *dst = E::new(
            QM31 { c0: CM31::new(M31(w0 as u32), M31((w0 >> 32) as u32)), c1: CM31::new(M31(w1 as u32), M31((w1 >> 32) as u32)) },
            QM31 { c0: CM31::new(M31(w2 as u32), M31((w2 >> 32) as u32)), c1: CM31::new(M31(w3 as u32), M31((w3 >> 32) as u32)) },
        );
    }
    if bad & HIGHS != 0 {
        for (value, b) in payload.chunks_exact(32).enumerate() {
            if E::from_le_bytes(b).is_none() { return Err(Error::NonCanonical{row:25,value}); }
        }
    }
    Ok(values)
}
#[inline(never)]
fn wide_round(row:u8, bytes:&[u8], running:E, alpha:E)->Result<E,Error>{
    // Load each limb once via u64 words and check canonicality (< P) in the same pass.
    const ONES: u64 = 0x0000_0001_0000_0001;
    const HIGHS: u64 = 0x8000_0000_8000_0000;
    let mut p = [[0u64;8];28];
    let mut sums = [0u64;8];
    let mut bad = 0u64;
    for (i, b) in bytes.chunks_exact(32).enumerate() {
        let w0 = u64::from_le_bytes(b[0..8].try_into().unwrap());
        let w1 = u64::from_le_bytes(b[8..16].try_into().unwrap());
        let w2 = u64::from_le_bytes(b[16..24].try_into().unwrap());
        let w3 = u64::from_le_bytes(b[24..32].try_into().unwrap());
        bad |= (w0 | w0.wrapping_add(ONES)) | (w1 | w1.wrapping_add(ONES))
             | (w2 | w2.wrapping_add(ONES)) | (w3 | w3.wrapping_add(ONES));
        p[i] = [w0 & 0xffff_ffff, w0 >> 32, w2 & 0xffff_ffff, w2 >> 32, w1 & 0xffff_ffff, w1 >> 32, w3 & 0xffff_ffff, w3 >> 32];
        for k in 0..8 { sums[k] += p[i][k]; }
    }
    if bad & HIGHS != 0 {
        for (value, b) in bytes.chunks_exact(32).enumerate() {
            if E::from_le_bytes(b).is_none() { return Err(Error::NonCanonical{row,value}); }
        }
    }
    let order = |q:E| {
        let [a,b,c,d,e,f,g,h] = q.to_limbs();
        [a,b,e,f,c,d,g,h].map(u64::from)
    };
    let want = order(running);
    for k in 0..8 {
        if aspis_core::field::M31::reduce_u64(sums[k]+p[0][k]).0 as u64 != want[k] {
            return Err(Error::Boundary {round:(row-15) as usize});
        }
    }
    let [a,b,e,f,c,d,g,h] = horner_k(alpha, &p);
    E::from_limbs([a,b,c,d,e,f,g,h].map(|x|x as u32)).ok_or(Error::Public)
}
