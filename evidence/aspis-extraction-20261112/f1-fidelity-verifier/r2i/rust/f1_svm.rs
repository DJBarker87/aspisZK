//! F1 (round 2h rerun), TEST ONLY: a binary placed in this lane's copy of tools/r1-cost-probe (src/bin/), never in
//! the repository's source. It runs a verifier ELF in LiteSVM 0.16 (the runtime of the round gate's replay tools)
//! on one program-level fixture (F1PX, fixtures/f1_fixtures.py): the fixture's accounts at the fixture's lamports,
//! owners and data, the clock at the recorded slot, the instruction sent top-level to the verifier with the
//! fixture's signer and writable flags, a separate funded fee payer, devnet's rent, a 1,400,000 compute-unit limit
//! and a 256 KiB heap frame. Signature verification off. Prints one JSON line: result, the program's log lines,
//! return data, compute units, and every fixture account afterwards (lamports, data sha256, all-zero flag).
//!
//! usage: f1_svm <verifier.so> <fixture.f1px> <out.json>   (clock from F1_CLOCK, as f1_host)
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{account_meta::AccountMeta, Instruction};
use solana_message::Message;
use solana_program::pubkey::Pubkey as LegacyPubkey;
use solana_transaction::Transaction;
use std::{env, fs, str::FromStr};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}
fn address(s: &str) -> Address {
    Address::new_from_array(LegacyPubkey::from_str(s).unwrap().to_bytes())
}
struct Rd<'a> { b: &'a [u8], p: usize }
impl<'a> Rd<'a> {
    fn bytes(&mut self, n: usize) -> &'a [u8] { let s = &self.b[self.p..self.p + n]; self.p += n; s }
    fn le(&mut self, n: usize) -> u64 { self.bytes(n).iter().enumerate().fold(0u64, |a, (i, &x)| a | (x as u64) << (8 * i)) }
    fn k32(&mut self) -> [u8; 32] { self.bytes(32).try_into().unwrap() }
}
struct Acc { key: Address, owner: Address, lamports: u64, rent_epoch: u64, signer: bool, writable: bool, exec: bool, data: Vec<u8> }

fn main() {
    assert!(!cfg!(debug_assertions), "release build only");
    let a: Vec<String> = env::args().collect();
    assert_eq!(a.len(), 4, "usage: f1_svm <verifier.so> <fixture.f1px> <out.json>");
    let elf = fs::read(&a[1]).unwrap();
    let blob = fs::read(&a[2]).unwrap();
    let mut rd = Rd { b: &blob, p: 0 };
    assert_eq!(rd.bytes(4), b"F1PX");
    assert_eq!(rd.le(4), 1);
    let program_id = Address::new_from_array(rd.k32());
    let n = rd.le(4) as usize;
    let accs: Vec<Acc> = (0..n).map(|_| {
        let key = Address::new_from_array(rd.k32());
        let owner = Address::new_from_array(rd.k32());
        let lamports = rd.le(8);
        let rent_epoch = rd.le(8);
        let (signer, writable, exec) = (rd.le(1) != 0, rd.le(1) != 0, rd.le(1) != 0);
        let (lb, db) = (rd.le(1), rd.le(1));
        assert!(lb == 0 && db == 0, "held borrows are not representable in a transaction");
        let dn = rd.le(4) as usize;
        Acc { key, owner, lamports, rent_epoch, signer, writable, exec, data: rd.bytes(dn).to_vec() }
    }).collect();
    let dn = rd.le(4) as usize;
    let data = rd.bytes(dn).to_vec();
    assert_eq!(rd.p, blob.len());
    let slot: u64 = env::var("F1_CLOCK").expect("F1_CLOCK").split(',').next().unwrap().trim().parse().unwrap();

    let mut svm = LiteSVM::new().with_sigverify(false);
    svm.warp_to_slot(slot);
    // devnet's rent (as tools/r1-cost-probe/src/bin/one_tx_replay.rs sets it)
    let mut rent = Vec::with_capacity(17);
    rent.extend_from_slice(&2_540u64.to_le_bytes());
    rent.extend_from_slice(&2.0f64.to_le_bytes());
    rent.push(50);
    svm.set_account(address("SysvarRent111111111111111111111111111111111"), Account { lamports: 1_009_200, data: rent, owner: address("Sysvar1111111111111111111111111111111111111"), executable: false, rent_epoch: u64::MAX }).unwrap();
    svm.add_program(program_id, &elf).unwrap();
    for x in &accs {
        svm.set_account(x.key, Account { lamports: x.lamports, data: x.data.clone(), owner: x.owner, executable: x.exec, rent_epoch: x.rent_epoch }).unwrap();
    }
    let payer = Address::new_from_array(Sha256::digest(b"aspis f1_svm fee payer").into());
    assert!(!accs.iter().any(|x| x.key == payer));
    svm.set_account(payer, Account { lamports: 10_000_000_000, data: vec![], owner: address("11111111111111111111111111111111"), executable: false, rent_epoch: u64::MAX }).unwrap();
    let metas: Vec<AccountMeta> = accs.iter().map(|x| if x.writable { AccountMeta::new(x.key, x.signer) } else { AccountMeta::new_readonly(x.key, x.signer) }).collect();
    let ix = Instruction { program_id, accounts: metas, data };
    let ixs = [ComputeBudgetInstruction::set_compute_unit_limit(1_400_000), ComputeBudgetInstruction::request_heap_frame(256 * 1024), ix];
    let message = Message::new_with_blockhash(&ixs, Some(&payer), &svm.latest_blockhash());
    let (result, meta) = match svm.send_transaction(Transaction::new_unsigned(message)) {
        Ok(m) => ("Ok(())".to_string(), m),
        Err(e) => {
            // TransactionError::InstructionError(2, <InstructionError>) -> Err(<InstructionError>)
            let t = format!("{:?}", e.err);
            let inner = t.strip_prefix("InstructionError(2, ").and_then(|s| s.strip_suffix(')')).map(|s| s.to_string()).unwrap_or(t);
            (format!("Err({inner})"), e.meta)
        }
    };
    let logs: Vec<String> = meta.logs.iter().filter_map(|l| l.strip_prefix("Program log: ").map(|s| format!("\"{}\"", s.replace('"', "\\\"")))).collect();
    let ret = if meta.return_data.data.is_empty() { "null".to_string() } else { format!("\"{}\"", hex(&meta.return_data.data)) };
    let after: Vec<String> = accs.iter().map(|x| {
        let (l, d) = match svm.get_account(&x.key) { Some(acc) => (acc.lamports, acc.data), None => (0, vec![]) };
        format!("{{\"key\":\"{}\",\"lamports\":{},\"data_sha256\":\"{}\",\"zero\":{}}}", hex(&x.key.to_bytes()), l, hex(&Sha256::digest(&d)), d.iter().all(|&b| b == 0))
    }).collect();
    let line = format!("{{\"fixture\":\"{}\",\"mode\":\"svm\",\"result\":\"{}\",\"logs\":[{}],\"return_data\":{},\"cu\":{},\"after\":[{}],\"elf_sha256\":\"{}\"}}\n",
        a[2].rsplit('/').next().unwrap(), result, logs.join(","), ret, meta.compute_units_consumed, after.join(","), hex(&Sha256::digest(&elf)));
    fs::write(&a[3], line).unwrap();
}
