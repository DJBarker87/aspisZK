"""Apply after opening_signed.sh; select the signed budget at runtime."""
from pathlib import Path
p=Path('stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs')
s=p.read_text()
s=s.replace('transaction(&s, ix.clone(), 1_400_000)?','transaction(&s, ix.clone(), if std::env::var_os("DIAG").is_some(){2_000_000}else{1_299_999})?')
s=s.replace('"transaction_cu":measured.compute_units_consumed,','"return_data_hex":measured.return_data.data.iter().map(|b|format!("{b:02x}")).collect::<String>(),"proof_bytes":one_tx::format::PROOF_BYTES,"signature_verification":true,"signed_cu_limit":if std::env::var_os("DIAG").is_some(){2_000_000}else{1_299_999},"transaction_cu":measured.compute_units_consumed,')
assert '.with_sigverify(false)' not in s
assert '1_299_999' in s
p.write_text(s)

# A raised diagnostic budget may be needed to obtain complete component brackets.
s=p.read_text().replace('b.compute_unit_limit=2_000_000','b.compute_unit_limit=u64::from(diagnostic_limit())').replace('{2_000_000}else{1_299_999}', '{diagnostic_limit()}else{1_299_999}')
s+='\nfn diagnostic_limit()->u32 { std::env::var("DIAG_CU").ok().map(|x|x.parse().unwrap()).unwrap_or(2_000_000) }\n'
p.write_text(s)
# Preserve atomicity evidence when the strict budget is exhausted.
s=p.read_text().replace('let rejections:Vec<serde_json::Value> = vec![];', 'let mut rejections:Vec<serde_json::Value> = vec![];')
s=s.replace('                let measured = match s.send_transaction(tx) {','                let before_payment=snapshot(&s,&keys);\n                let measured = match s.send_transaction(tx) {')
a='Err(e)=>{eprintln!("FAIL {:?} cu={} logs={:?}",e.err,e.meta.compute_units_consumed,e.meta.logs);continue;}'
b='''Err(e)=>{
                        ensure!(snapshot(&s,&keys)==before_payment,"failed payment changed protected state");
                        rejections.push(serde_json::json!({"operation":if withdrawal {"withdrawal"}else{"transfer"},"fee":fee,"transaction_cu":e.meta.compute_units_consumed,"proof_bytes":one_tx::format::PROOF_BYTES,"proof_sha256":f.proof_sha,"protected_state_unchanged":true,"return_data_hex":e.meta.return_data.data.iter().map(|b|format!("{b:02x}")).collect::<String>(),"error":format!("{:?}",e.err),"logs":e.meta.logs}));
                        eprintln!("FAIL {:?} cu={}",e.err,e.meta.compute_units_consumed);continue;
                    }'''
assert a in s
p.write_text(s.replace(a,b))
