#![allow(dead_code, unused_imports)]
mod local_payment_v2;
mod keys_v2;
mod envelope_v2;
mod note_format_v2;
mod pq_address_v2;
mod history_v2;
mod received_v2;
mod scan_resolve_v2;
use aspis_pq_notes::{XWingDecapsulationKey,XWingPublicKey};
use local_payment_v2::{hex, unhex_fixed};
use note_format_v2::NoteOpening24;
use keys_v2::*;
use sha2::{Sha256,Digest};
use base64::{Engine,engine::general_purpose::URL_SAFE_NO_PAD as URL};
type Handle = [u8;32];
include!("invoice.rs");

#[test]
fn parity_note() {
    use envelope_v2::{encode_plaintext,decode_plaintext};
    let mut owner = [0u8;40];
    let mut salt = owner;
    for i in 0..10 {
        owner[4*i..4*i+4].copy_from_slice(&(2147483646-i as u32).to_le_bytes());
        salt[4*i..4*i+4].copy_from_slice(&(i as u32).to_le_bytes());
    }
    let op = NoteOpening24::new(owner,1073741823,2147483646,salt).unwrap();
    let p = *encode_plaintext(&op);
    assert_eq!(p.as_slice(), [b"ASPN\x02\x18\0\0".as_slice(),&owner,
        &1073741823u32.to_le_bytes(),&2147483646u32.to_le_bytes(),&salt].concat());
    for i in 0..96 {
        for x in 0..=255 {
            let mut b = p;
            b[i] = x;
            let valid = b[..8] == p[..8] && (8..96).step_by(4).all(|j|
                u32::from_le_bytes(b[j..j+4].try_into().unwrap()) <
                    if j==48 {1073741824} else {2147483647});
            let decoded = decode_plaintext(&b);
            assert_eq!(decoded.is_ok(),valid);
            if let Ok(v) = decoded { assert_eq!(*encode_plaintext(&v),b); }
        }
    }
}

fn frame(prefix:&str, mut data:Vec<u8>) -> String {
    data.extend_from_slice(&Sha256::digest(&data)[..4]);
    format!("{prefix}{}",URL.encode(data))
}

#[test]
fn parity_view() {
    for full in [false,true] {
        let mut v = ViewKeys {xwing_seed:[1;32],change_key:[2;32],tag_key:full.then_some([3;32]),
            owners:vec![[4;40];2],issue_owners:vec![[5;40]]};
        let (prefix,other) = if full {(FVK_PREFIX,IVK_PREFIX)} else {(IVK_PREFIX,FVK_PREFIX)};
        let mut data = vec![2,full as u8];
        data.extend([1;32]); data.extend([2;32]);
        if full { data.extend([3;32]); }
        let at = data.len();
        data.extend([2,0]); data.extend([4;80]); data.extend([1,0]); data.extend([5;40]);
        let text = encode_ivk(&v).unwrap();
        assert_eq!(text,frame(prefix,data.clone()));
        assert!(decode_ivk(&format!("{text}=")).is_err());
        assert!(decode_ivk(&text.to_uppercase()).is_err());
        let decoded = decode_ivk(&format!(" {text}\n")).unwrap();
        assert_eq!(encode_ivk(&decoded).unwrap(),text);
        assert!(decode_ivk(&frame(other,data.clone())).is_err());
        for n in 0..data.len() {
            assert!(decode_ivk(&frame(prefix,data[..n].to_vec())).is_err());
        }
        for at in [0,1,at,at+1,at+82,at+83] {
            let mut bad = data.clone(); bad[at] = 255;
            assert!(decode_ivk(&frame(prefix,bad)).is_err());
        }
        for start in [at+2,at+42,at+84] {
            for k in (start..start+40).step_by(4) {
                let mut bad = data.clone();
                bad[k..k+4].copy_from_slice(&2147483647u32.to_le_bytes());
                assert!(decode_ivk(&frame(prefix,bad)).is_err());
            }
        }
        let mut raw = URL.decode(&text[prefix.len()..]).unwrap();
        *raw.last_mut().unwrap() ^= 1;
        assert!(decode_ivk(&format!("{prefix}{}", URL.encode(raw))).is_err());
        data.push(0);
        assert!(decode_ivk(&frame(prefix,data)).is_err());
        v.owners.clear(); v.issue_owners.clear();
        let s = encode_ivk(&v).unwrap();
        assert_eq!(encode_ivk(&decode_ivk(&s).unwrap()).unwrap(),s);
        v.owners.resize(65535,[0;40]);
        let s = encode_ivk(&v).unwrap();
        assert_eq!(decode_ivk(&s).unwrap().owners.len(),65535);
        v.owners.push([0;40]);
        assert!(encode_ivk(&v).is_err());
        std::mem::swap(&mut v.owners,&mut v.issue_owners);
        assert!(encode_ivk(&v).is_err());
    }
    let mut old = vec![1]; old.extend([1;64]); old.extend([1,0]); old.extend([2;40]);
    let v = decode_ivk(&frame(IVK_PREFIX,old.clone())).unwrap();
    assert_eq!(v.owners,vec![[2;40]]);
    assert!(v.tag_key.is_none() && v.issue_owners.is_empty());
    assert!(decode_ivk(&frame(FVK_PREFIX,old)).is_err());
}

#[test]
fn parity_invoice() {
    let (p,d) = ([1;32],[2;32]);
    let pk = XWingDecapsulationKey::from_seed([3;32]).public_key();
    let address = KeyTree::new(KeyScheme::TreeV1,&[7;32]).address(0).unwrap().encode();
    let mut h = [0xab;32]; h[0]=10;
    let s = token(&p,&d,&address,h,pk);
    let check = |x:&str| parse(x,&address,&p,&d);
    assert_eq!(s.len(),2566);
    let (back,k) = check(&s).unwrap();
    assert!(h==back && k==pk);
    for i in 0..s.len() {
        let mut bad = s.clone();
        bad.replace_range(i..i+1,"!");
        assert!(check(&bad).is_err());
    }
    assert!(parse(&s,"different",&p,&d).is_err());
    assert!(parse(&s,&address,&d,&p).is_err());
    assert!(check(&s[..s.len()-1]).is_err());
    assert!(check(&(s.clone()+"0")).is_err());
    assert!(check(&format!("{}{}",&s[..134],"ff".repeat(1216))).is_err());
    let mut alt = format!("{}{}",&s[..69],s[69..].to_uppercase());
    assert!(check(&alt).unwrap()==(h,pk));
    alt.replace_range(69..70,"+");
    assert!(check(&alt).unwrap()==(h,pk));
}

#[test]
fn parity_identity() {
    use aspis_core::digest::Digest32;
    use note_format_v2::derive_identity_key_24_with_digest;
    #[derive(Clone,Copy)]
    struct Tape(u32);
    impl Digest32 for Tape {
        fn digest(&self, parts:&[&[u8]]) -> [u8;32] {
            assert_eq!(parts[0],b"aspis:v2:identity-nullifier-key:w24:v1");
            assert_eq!(parts[2],&[23;32]);
            let ctr=u32::from_le_bytes(parts[1].try_into().unwrap());
            let mut data=[0;32];
            for j in 0..8 {
                let i=8*ctr+j as u32;
                let x=if i<16 && (self.0>>i)&1==1 {u32::MAX} else {0x80000000+i};
                data[4*j..4*j+4].copy_from_slice(&x.to_le_bytes());
            }
            data
        }
    }
    for flags in 0..65536 {
        let words=derive_identity_key_24_with_digest(&[23;32],Tape(flags));
        let expected:Vec<_>=(0..).filter(|&i| i>=16 || ((flags>>i)&1)==0).take(10).collect();
        assert_eq!(words.map(|x|x.0).as_slice(),expected);
    }
}

#[test]
fn parity_history() {
    use history_v2::{spent_inputs, SpendEvent, spent_tag};
    use serde_json::json;
    use std::collections::BTreeMap;
    let tag_key = [71;32];
    let cms = [[1;40],[2;40],[3;40]];
    let tags = cms.map(|cm| spent_tag(&tag_key,&cm));
    assert!(tags[0]!=tags[1] && tags[1]!=tags[2] && tags[0]!=tags[2]);
    for mask in 0..8 {
        let mut notes = vec![json!({"commitment":"bad"}),json!({})];
        for (j,cm) in cms.iter().enumerate() {
            if mask & (1<<j) != 0 {
                notes.push(json!({"commitment":hex(cm)}));
                notes.push(json!({"commitment":hex(cm)}));
            }
        }
        for bits in 0..1024usize {
            let events:Vec<_> = (0..5).map(|i| SpendEvent {
                signature:String::new(), slot:5-i, withdrawal:false, nullifier:[0;40],
                recipient_cm:None,change_cm:[0;40],fee:0,amount:None,destination:None,
                tag: tags.get((bits>>(2*i))&3).copied()
            }).collect();
            let mut last = BTreeMap::new();
            for j in 0..3 {
                if mask & (1<<j) != 0 {
                    if let Some(i) = events.iter().rposition(|e| e.tag==Some(tags[j])) {
                        last.insert(cms[j],i);
                    }
                }
            }
            assert_eq!(spent_inputs(&events,&notes,&tag_key),last);
        }
    }
}

#[test]
fn parity_scan() {
    use scan_resolve_v2::{Decoded24,Resolver,resolve_decoded};
    use serde_json::json;
    let t = KeyTree::new(KeyScheme::TreeV1,&[37;32]);
    let mut rows = Vec::new();
    for (id,d,payload) in [(1,60,true),(2,40,true),(3,20,true),(3,0,false),(4,81,true)] {
        let op = NoteOpening24::new(t.owner_addr(d).unwrap(),d,1,[0;40]).unwrap();
        rows.push(Decoded24 {event_id:id,cm:op.commitment_bytes(),opening:op,
            from_payload:payload,change_kind:false,meta:json!({})});
    }
    for i in 0..5 {
        for j in 0..5 {
            if i==j {continue;}
            for k in 0..5 {
                if k==i || k==j {continue;}
                for l in 0..5 {
                    if l==i || l==j || l==k {continue;}
                    let m = 10-i-j-k-l;
                    let order = [i,j,k,l,m];
                    let input = order.map(|a|rows[a].clone());
                    let got = resolve_decoded(&input,&Resolver::Tree(&t),0);
                    let mut seen = false;
                    let mut expected = Vec::new();
                    for a in order {
                        if a==2 {seen=true;}
                        if a!=4 && !(a==3 && seen) {expected.push(rows[a].cm);}
                    }
                    assert_eq!(got.high_water,60);
                    assert_eq!(got.notes.iter().map(|n|n.commitment).collect::<Vec<_>>(),expected);
                    assert_eq!(got.unresolved.len(),1);
                    assert_eq!(got.unresolved[0].cm,rows[4].cm);
                }
            }
        }
    }
}
