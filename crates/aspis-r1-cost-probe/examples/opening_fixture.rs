use aspis_prover::{r0_fixture,HOST_HASH};
use aspis_r1_cost_probe::{prover,transport::Variant,verifier::candidate::one_tx,compact};
use aspis_core::digest::LegacyHashFn;
fn main(){
    assert!(!cfg!(debug_assertions));
    let withdrawal=std::env::args().nth(1).unwrap()=="withdrawal";
    let name=if withdrawal {"withdrawal"} else {"transfer"};
    let f=r0_fixture::prepare_with_fee(withdrawal,37);
    let hash=LegacyHashFn(HOST_HASH);
    let path=format!("point-{name}.compact");
    let raw=if std::path::Path::new(&path).exists() {
        std::fs::read(&path).unwrap()
    } else {
        let raw=prover::prove_point_fixture(f.public(),&f.compiled,Variant::S2,HOST_HASH,&[1;32]).unwrap();
        std::fs::write(&path,&raw).unwrap();
        raw
    };
    assert_eq!(raw.len(),102039);
    let proof=one_tx::pack(f.public(),&raw,hash).unwrap();
    assert_eq!(proof.len(),102763);
    let check=|bytes:&[u8]|one_tx::verify_unobserved(f.public(),bytes,hash);
    check(&proof).unwrap();
    let at=compact::OFF_SEMANTIC+9181+5;
    let mut count=0;
    for j in 0..116 {
        for offset in [0,16] {
            let mut changed=proof.clone();
            changed[at+32*j+offset]^=1;
            assert!(check(&changed).is_err(),"claim {j} offset {offset}");
            count+=1;
        }
    }
    for offset in [0,compact::OFF_SEMANTIC,compact::OFF_SEMANTIC+47,compact::OFF_Y1,compact::OFF_INACTIVE,compact::OFF_ROUND0,compact::OFF_FOLDED_ROOT,compact::OFF_ROUND1,compact::OFF_FINAL,compact::OFF_OPENINGS,compact::OFF_NODES,one_tx::format::OFF_CERTIFICATE,proof.len()-1] {
        let mut changed=proof.clone();
        changed[offset]^=1;
        assert!(check(&changed).is_err(),"byte {offset}");
        count+=1;
    }
    assert!(check(&proof[1..]).is_err());
    let other=r0_fixture::prepare_with_fee(withdrawal,0);
    assert!(one_tx::verify_unobserved(other.public(),&proof,hash).is_err());
    println!("{name} verified {} bytes, rejected {} changes, digest {:02x?}",proof.len(),count+2,HOST_HASH(&[&proof]));
    std::fs::write(format!("point-{name}.bin"),proof).unwrap();
}
