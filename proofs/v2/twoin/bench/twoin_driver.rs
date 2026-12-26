//! Runs a micro-benchmark program once in LiteSVM and prints the compute-unit readings it logs.
//! usage: twoin_driver <program.so> [arg-byte]
use anyhow::{anyhow, Result};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::{v1, VersionedMessage};
use solana_program::pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let elf = std::fs::read(&args[1])?;
    let arg: u8 = args.get(2).map(|s| s.parse().unwrap()).unwrap_or(0);
    let pid = Pubkey::new_from_array([0x61; 32]);
    let mut s = LiteSVM::new();
    let mut cb = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    cb.compute_unit_limit = 1_400_000;
    cb.heap_size = 256 * 1024;
    s = s.with_compute_budget(cb);
    s.add_program(Address::new_from_array(pid.to_bytes()), &elf).map_err(|e| anyhow!("{e:?}"))?;
    let payer = Keypair::new();
    s.airdrop(&payer.pubkey(), 10_000_000_000).map_err(|e| anyhow!("{e:?}"))?;
    let ix = Instruction { program_id: Address::new_from_array(pid.to_bytes()), accounts: vec![], data: vec![arg] };
    let config = v1::TransactionConfig::empty()
        .with_priority_fee(0)
        .with_compute_unit_limit(1_400_000)
        .with_loaded_accounts_data_size_limit(8 * 1024 * 1024)
        .with_heap_size(256 * 1024);
    let msg = VersionedMessage::V1(v1::Message::try_compile_with_config(&payer.pubkey(), &[ix], s.latest_blockhash(), config)?);
    let tx = VersionedTransaction::try_new(msg, &[&payer])?;
    match s.send_transaction(tx) {
        Ok(res) => {
            println!("total_cu {}", res.compute_units_consumed);
            for l in &res.logs {
                println!("{l}");
            }
        }
        Err(e) => {
            println!("failed {:?}", e.err);
            for l in &e.meta.logs {
                println!("{l}");
            }
        }
    }
    Ok(())
}
