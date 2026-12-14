use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_message::{Message,VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;
fn main(){let args:Vec<_>=std::env::args().collect();let id=Address::new_from_array([77;32]);let payer=Address::new_from_array([78;32]);
let mut svm=LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
let mut budget=solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);budget.compute_unit_limit=1_400_000;svm=svm.with_compute_budget(budget);
svm.add_program(id,&std::fs::read(&args[1]).unwrap()).unwrap();svm.airdrop(&payer,1_000_000_000).unwrap();
for seed in [17u8,23,31]{let ix=Instruction{program_id:id,accounts:vec![],data:vec![seed]};let msg=VersionedMessage::Legacy(Message::new(&[ix],Some(&payer)));let tx=VersionedTransaction{signatures:vec![Default::default()],message:msg};
let result=svm.send_transaction(tx);let meta=match result{Ok(m)=>m,Err(e)=>panic!("{e:?}")};println!("SEED {seed} CU {}",meta.compute_units_consumed);for log in meta.logs{println!("{log}");}}}
