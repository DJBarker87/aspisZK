#![allow(dead_code)]
mod old_ids {
//! Compile-time deployment addresses. No decoder is called by the program.

pub(crate) const fn program_id(value: &str) -> Result<[u8; 32], &'static str> {
    const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let input = value.as_bytes();
    if input.is_empty() || input.len() > 44 {
        return Err("expected a base58 32-byte program id");
    }
    let mut bytes = [0u8; 32];
    let mut i = 0;
    while i < input.len() {
        let mut digit = 0;
        while digit < ALPHABET.len() && ALPHABET[digit] != input[i] {
            digit += 1;
        }
        if digit == ALPHABET.len() {
            return Err("invalid base58 character");
        }
        let mut carry = digit as u32;
        let mut j = bytes.len();
        while j > 0 {
            j -= 1;
            carry += bytes[j] as u32 * 58;
            bytes[j] = carry as u8;
            carry >>= 8;
        }
        if carry != 0 {
            return Err("program id exceeds 32 bytes");
        }
        i += 1;
    }
    let mut leading_ones = 0;
    while leading_ones < input.len() && input[leading_ones] == b'1' {
        leading_ones += 1;
    }
    let mut leading_zeros = 0;
    while leading_zeros < bytes.len() && bytes[leading_zeros] == 0 {
        leading_zeros += 1;
    }
    if leading_ones != leading_zeros {
        return Err("program id must decode to exactly 32 bytes");
    }
    Ok(bytes)
}

pub(crate) const fn deployment_id(value: Option<&str>, default: [u8; 32]) -> [u8; 32] {
    match value {
        None => default,
        Some(value) => match program_id(value) {
            Ok(bytes) => bytes,
            Err(error) => panic!("{}", error),
        },
    }
}


}
mod new_ids {
//! Compile-time deployment addresses. No decoder is called by the program.
//!
//! The decoder written so that the translator takes it (no early return inside a loop, no index in a
//! loop condition, no formatted panic): the base58 digit by ASCII range, the decoding loop stopped by an error code,
//! the leading-character scans as loops with a flag. Same result for every input; only the compile-time panic
//! message of `deployment_id` is a fixed text (the decoder's own message is in `program_id`'s error value).

/// The base58 digit of `c` (alphabet `1-9 A-H J-N P-Z a-k m-z`), or 58 if `c` is not a base58 character.
pub(crate) const fn base58_digit(c: u8) -> usize {
    match c {
        b'1'..=b'9' => (c - b'1') as usize,
        b'A'..=b'H' => (c - b'A') as usize + 9,
        b'J'..=b'N' => (c - b'J') as usize + 17,
        b'P'..=b'Z' => (c - b'P') as usize + 22,
        b'a'..=b'k' => (c - b'a') as usize + 33,
        b'm'..=b'z' => (c - b'm') as usize + 44,
        _ => 58,
    }
}

/// `bytes * 58 + digit` over the big-endian 32-byte value, and the carry out of the top byte.
pub(crate) const fn mul_add_58(mut bytes: [u8; 32], digit: u32) -> ([u8; 32], u32) {
    let mut carry = digit;
    let mut j = 32;
    while j > 0 {
        j -= 1;
        carry += bytes[j] as u32 * 58;
        bytes[j] = carry as u8;
        carry >>= 8u32;
    }
    (bytes, carry)
}

/// The number of leading `b'1'` characters of `input`.
pub(crate) const fn leading_ones(input: &[u8]) -> usize {
    let mut k = 0;
    let mut go = true;
    while go && k < input.len() {
        if input[k] == b'1' { k += 1; } else { go = false; }
    }
    k
}

/// The number of leading zero bytes of `bytes`.
pub(crate) const fn leading_zeros(bytes: [u8; 32]) -> usize {
    let mut k = 0;
    let mut go = true;
    while go && k < 32 {
        if bytes[k] == 0 { k += 1; } else { go = false; }
    }
    k
}

pub(crate) const fn program_id(value: &str) -> Result<[u8; 32], &'static str> {
    let input = value.as_bytes();
    let n = input.len();
    if n == 0 || n > 44 {
        return Err("expected a base58 32-byte program id");
    }
    let mut bytes = [0u8; 32];
    // 0: no error; 1: invalid character; 2: more than 32 bytes. The loop stops at the first error, at the character
    // where the frozen loop returned.
    let mut error = 0u8;
    let mut i = 0;
    while error == 0 && i < n {
        let digit = base58_digit(input[i]);
        if digit == 58 {
            error = 1;
        } else {
            let (next, carry) = mul_add_58(bytes, digit as u32);
            bytes = next;
            if carry != 0 {
                error = 2;
            }
        }
        i += 1;
    }
    if error == 1 {
        return Err("invalid base58 character");
    }
    if error == 2 {
        return Err("program id exceeds 32 bytes");
    }
    if leading_ones(input) != leading_zeros(bytes) {
        return Err("program id must decode to exactly 32 bytes");
    }
    Ok(bytes)
}

pub(crate) const fn deployment_id(value: Option<&str>, default: [u8; 32]) -> [u8; 32] {
    match value {
        None => default,
        Some(value) => match program_id(value) {
            Ok(bytes) => bytes,
            Err(_) => panic!("ASPIS_R1_*_PROGRAM_ID is not a base58 32-byte program id"),
        },
    }
}


}

fn main() {
    let alpha: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut s: u64 = 0x1234_5678_9abc_def1;
    let mut next = move || { s ^= s << 13; s ^= s >> 7; s ^= s << 17; s };
    fn enc(bytes: &[u8; 32]) -> std::string::String {
        let mut digits: std::vec::Vec<u8> = std::vec::Vec::new();
        let alpha: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
        for &b in bytes.iter() { let mut carry = b as u32; for d in digits.iter_mut() { carry += (*d as u32) << 8; *d = (carry % 58) as u8; carry /= 58; } while carry > 0 { digits.push((carry % 58) as u8); carry /= 58; } }
        let mut out = std::string::String::new();
        for &b in bytes.iter() { if b == 0 { out.push('1'); } else { break; } }
        for d in digits.iter().rev() { out.push(alpha[*d as usize] as char); }
        out
    }
    let (mut ok, mut err, mut rt) = (0u64, 0u64, 0u64);
    // 1. round trips: random 32-byte values (with 0..5 leading zero bytes, and sparse values), both decoders must return the bytes
    for i in 0..300000u64 {
        let mut b = [0u8; 32];
        let z = (next() % 6) as usize;
        for k in z..32 { b[k] = match next() % 4 { 0 => 0, 1 => 255, _ => next() as u8 }; }
        if i % 7 == 0 { b = [0u8; 32]; b[31 - (next() % 32) as usize] = next() as u8; }
        let t = enc(&b);
        let a = new_ids::program_id(&t); let o = old_ids::program_id(&t);
        assert_eq!(a, o, "{t}"); if a == Ok(b) { rt += 1; }
        // one-character mutations of a valid string
        let mut v = t.clone().into_bytes();
        if !v.is_empty() { let p = (next() as usize) % v.len(); v[p] = match next() % 3 { 0 => alpha[(next() % 58) as usize], 1 => b'1', _ => b"0OIl+/ \xff"[(next() % 8) as usize] }; }
        if let Ok(m) = std::str::from_utf8(&v) { let a = new_ids::program_id(m); let o = old_ids::program_id(m); assert_eq!(a, o, "{m}"); if a.is_ok() { ok += 1 } else { err += 1 } }
        // truncations and extensions
        let mut w = t.clone(); w.push(alpha[(next() % 58) as usize] as char); assert_eq!(new_ids::program_id(&w), old_ids::program_id(&w), "{w}");
        let w2 = &t[..t.len() - 1]; assert_eq!(new_ids::program_id(w2), old_ids::program_id(w2), "{w2}");
    }
    // 2. random strings of every length 0..=46 with a prefix of k ones
    for _ in 0..600000u64 {
        let k = (next() % 14) as usize; let n = (next() % 47) as usize;
        let mut t = std::string::String::new(); for _ in 0..k.min(n) { t.push('1'); }
        while t.len() < n { t.push(alpha[match next() % 5 { 0 => 57, 1 => 0, _ => (next() % 58) as usize }] as char); }
        let a = new_ids::program_id(&t); let o = old_ids::program_id(&t); assert_eq!(a, o, "{t}"); if a.is_ok() { ok += 1 } else { err += 1 }
    }
    // 3. all 2-char and a sample of all-byte single chars; all 256 byte values as a 1-char string where valid utf8
    for c in 0..=255u8 { if let Ok(m) = std::str::from_utf8(&[c]) { assert_eq!(new_ids::program_id(m), old_ids::program_id(m)); } }
    for id in ["4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1", "9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q", "37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt", "GqZzWuGT"] {
        assert_eq!(new_ids::program_id(id), old_ids::program_id(id), "{id}");
        println!("{id} -> {:?}", new_ids::program_id(id).map(|b| b.iter().map(|x| format!("{:02x}", x)).collect::<std::string::String>()));
    }
    // 4. const evaluation of both decoders on the two devnet strings (compile-time path)
    const A: [u8; 32] = match new_ids::program_id("4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1") { Ok(b) => b, Err(_) => panic!() };
    const B: [u8; 32] = match old_ids::program_id("4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1") { Ok(b) => b, Err(_) => panic!() };
    assert_eq!(A, B);
    println!("roundtrip-equal {rt}, mutated ok {ok} err {err}: all equal");
}
