//! Local simulation of instruction 14. No network or wallet access.
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_compute_budget::compute_budget::ComputeBudget;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Message;
use solana_transaction::Transaction;

fn main() {
    let root = std::path::PathBuf::from(std::env::args().nth(1).expect("build directory"));
    let modes: &[&str] = if std::env::args().nth(2).as_deref() == Some("--variants") {
        &["tight-base", "final-pair-expansion", "fold-shared"]
    } else {
        &["baseline", "observed"]
    };
    for &mode in modes {
        let elf = std::fs::read(root.join(mode).join("aspis_r1_cost_probe_program.so")).unwrap();
        for kind in ["transfer", "withdrawal"] {
            let read = |part| std::fs::read(format!("review/{kind}.{part}.bin")).unwrap();
            let mut budget = ComputeBudget::new_with_defaults(false);
            budget.compute_unit_limit = 1_400_000;
            budget.heap_size = 256 * 1024;
            let mut svm = LiteSVM::new()
                .with_compute_budget(budget)
                .with_sigverify(false);
            let [payer, program, proof, public, scratch] =
                [70, 71, 72, 73, 74].map(|n| Address::new_from_array([n; 32]));
            svm.set_account(
                payer,
                Account {
                    lamports: 1_000_000_000,
                    ..Account::default()
                },
            )
            .unwrap();
            svm.add_program(program, &elf).unwrap();
            for (key, data) in [
                (proof, read("packed")),
                (public, read("public")),
                (scratch, vec![0; 32]),
            ] {
                svm.set_account(
                    key,
                    Account {
                        lamports: 1_000_000_000,
                        data,
                        owner: program,
                        executable: false,
                        rent_epoch: 0,
                    },
                )
                .unwrap();
            }
            let ix = Instruction {
                program_id: program,
                accounts: vec![
                    AccountMeta::new_readonly(proof, false),
                    AccountMeta::new_readonly(public, false),
                    AccountMeta::new(scratch, false),
                ],
                data: vec![14],
            };
            let mut tx = Transaction::new_unsigned(Message::new(&[ix], Some(&payer)));
            tx.message.recent_blockhash = svm.latest_blockhash();
            let meta = svm.simulate_transaction(tx).unwrap().meta;
            println!("{mode} {kind} {}", meta.compute_units_consumed);
            for line in meta.logs {
                println!("{line}");
            }
        }
    }
}
