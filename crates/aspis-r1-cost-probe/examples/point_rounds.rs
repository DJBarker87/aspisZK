
use aspis_prover::{r0_fixture,HOST_HASH};
use aspis_r1_cost_probe::{prover,transport::Variant};
fn main(){
    assert!(!cfg!(debug_assertions));
    for withdrawal in [true,false] {
        let f=r0_fixture::prepare_with_fee(withdrawal,37);
        let bytes=prover::prove_point_fixture(f.public(),&f.compiled,Variant::S2,HOST_HASH,&[1;32]).unwrap();
        let read=|b:&[u8]|aspis_r1_cost_probe::point_verify::read(f.public(),b,aspis_core::digest::LegacyHashFn(HOST_HASH));
        let (alpha,_)=read(&bytes).unwrap();
        assert!(alpha.iter().all(|x|x.c1()!=aspis_core::field::QM31::ZERO));
        let mut offset=32;
        for row in 0..25 {
            let n=aspis_r1_cost_probe::r1_wire::row_shape(row).unwrap().1;
            if row>=15 {
                for limb in [0,16] {
                    let mut other=bytes.clone();
                    other[offset+5+limb]^=1;
                    assert!(read(&other).is_err());
                }
            }
            offset+=5+n;
        }
        for index in [0,26,27,114,115] {
            let mut other=bytes.clone();
            other[offset+5+32*index+16]^=1;
            assert!(read(&other).is_err());
        }
        assert!(read(&bytes[..bytes.len()-1]).is_err());
        let mut extra=bytes.clone();
        extra.push(0);
        assert!(read(&extra).is_err());
        println!("Accepted wide terminal and rejected 27 changes");
        println!("withdrawal={withdrawal} through row 25 bytes={} digest={:02x?}",bytes.len(),HOST_HASH(&[&bytes]));
    }
}
