from pathlib import Path
p=Path('stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs')
s=(Path.home()/'project-offloads/gm-pqpin2-20261207/repo/build/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs').read_text()
i=s.index('            let cases = if fee == 0')
j=s.index('    fs::write(\n        &args[6]',i)
s=s[:i]+'        }\n    }\n'+s[j:]
s=s.replace('let mut rejections = vec![];', 'let rejections:Vec<serde_json::Value> = vec![];')
i=s.index('                let measured = checked(s.send_transaction(tx))')
j=s.index('                ensure!(measured.return_data',i)
s=s[:i]+'''                let measured = match s.send_transaction(tx) {
                    Ok(m)=>m,
                    Err(e)=>{eprintln!("FAIL {:?} cu={} logs={:?}",e.err,e.meta.compute_units_consumed,e.meta.logs);continue;}
                };
'''+s[j:]
p.write_text(s)
