// Status: target not yet established. Test-only decode diagnostic; nothing proved.
use aspis_statement::pool_v1::decode_pool_v1_pair_forest_terminal_result_v1 as decode;
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let good = std::fs::read(&args[1]).unwrap();
    assert_eq!(good.len(), 792);
    let bad = [255u8; 792];
    assert!(decode(&bad).is_err());
    println!("bad decode: rejected");
    assert!(decode(&good).is_ok());
    println!("recorded result: decodes");
    let mut mismatch = good.clone(); mismatch[8] ^= 1;
    assert!(decode(&mismatch).is_ok());
    println!("master-byte mismatch: decodes");
    let mut old = good; old[100] ^= 1;
    assert!(decode(&old).is_err());
    println!("preliminary nullifier-byte mismatch: fails decode (not the final case)");
}
