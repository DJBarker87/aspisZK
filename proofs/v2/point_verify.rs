// Host experiment. The PCS must authenticate the 116 evaluations returned here.
use aspis_core::{Digest32,field::{WideExact as E,QM31}};
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::r1_wire::{self as wire,Error};

pub fn read<H:Digest32>(public:Public<'_>, bytes:&[u8],hash:H)->Result<([E;10],[E;116]),Error>{
    let public_bytes=public.public_bytes().map_err(|_|Error::Public)?;
    let root=bytes.get(..32).ok_or(Error::Length{row:0})?;
    let mut state=hash.digest(&[wire::DOMAIN,b"v2-point-five",&[0],&(public_bytes.len() as u32).to_le_bytes(),&public_bytes,root]);
    let mut wide=[E::ZERO;15];
    let mut alpha=[E::ZERO;10];
    let mut running=E::ZERO;
    let mut at=32;
    for row in 0..25 {
        let end=at+5+wire::row_shape(row).ok_or(Error::InvalidRow)?.1;
        let record=bytes.get(at..end).ok_or(Error::Length{row})?;
        let payload=wire::parse_record(row,record)?;
        let absorbed=hash.digest(&[&state,&[0,0xa0+row],record]);
        let block=hash.digest(&[&absorbed,&[1]]);
        let sample=aspis_core::r0_transcript::ordinary_sample(&block);
        state=hash.digest(&[&absorbed,&[2]]);
        at=end;
        match row {
            0..=1=>wide[13+row as usize]=sample,
            2=>wide[12]=sample,
            3..=14=>{
                wide[(row-3) as usize]=sample;
                if row==14 {running=wire::decode_values::<1>(row,payload)?[0];}
            }
            _=>{
                let i=(row-15) as usize;
                let [a,b,z,w,c,_,_,_]=sample.to_limbs();
                let x=E::from_limbs([a&0x1fff_ffff,(b&0x3fff_ffff)+0x2000_0000,z,w,c&0x1fff_ffff,0,0,0]).ok_or(Error::Public)?;
                alpha[i]=x;
                let p=wire::decode_values::<28>(row,payload)?;
                if p.iter().fold(p[0],|a,b|a.add(*b))!=running {return Err(Error::Boundary{round:i});}
                let order=p.map(|q|{
                    let [a,b,c,d,e,f,g,h]=q.to_limbs();
                    [a,b,e,f,c,d,g,h].map(u64::from)
                });
                let [a,b,e,f,c,d,g,h]=horner_k(x,&order);
                running=E::from_limbs([a,b,c,d,e,f,g,h].map(|v|v as u32)).ok_or(Error::Public)?;
            }
        }
    }
    let tail=&bytes[at..];
    let (tag,size)=wire::row_shape(25).unwrap();
    if tail.len()!=size+5 || tail[0]!=tag || tail[1..5]!=(size as u32).to_le_bytes() {
        return Err(Error::Length{row:25});
    }
    let values=wire::decode_values::<116>(25,&tail[5..])?;
    let claims=core::array::from_fn(|i|core::array::from_fn(|j|values[29*i+j]));
    let terminal=public.terminal_point(&claims,&alpha,&wide).map_err(|_|Error::Public)?;
    let mask=values[115].add(E::V.mul(values[114]));
    if running!=mask.add(wide[11].mul(terminal)) {return Err(Error::Terminal);}
    Ok((alpha,values))
}
