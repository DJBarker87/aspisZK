# Status: target not yet established
from pathlib import Path
import os
w=Path('/home/dombarker/project-offloads/future-version-20261111'); p=w/'f3f/src/tools/r1-cost-probe/src/bin/f3_sbf.rs'; t=p.read_text()
a=t.index('    let all: Value ='); b=t.index('        let run =',a)
t=t[:a]+'''    let pool_elf = fs::read(&args[2])?;
    let f3_elf = fs::read(&args[3])?;
    let deployed_elf = fs::read(&args[4])?;
    let out = Path::new(&args[6]);
    ensure!(!out.exists(), "output exists"); fs::create_dir_all(out)?;
    let mut inputs = String::new(); let mut records = vec![];
    let manifest: Value = serde_json::from_slice(&fs::read(&args[1])?)?;
    for specpath in manifest.as_array().context("manifest array")? {
        let spec: Value = serde_json::from_slice(&fs::read(specpath.as_str().unwrap())?)?;
        let pool_id = spec["pool_program"].as_str().unwrap().to_string();
        let verifier_id = spec["verifier"]["program"].as_str().unwrap().to_string();
        let operation = spec["name"].as_str().unwrap();
        let ix=&spec["instruction"];
        let instruction=Instruction { program_id: address(&pool_id)?,
          accounts: ix["accounts"].as_array().unwrap().iter().map(|m| {
            let key=address(m["key"].as_str().unwrap())?; let signer=m["is_signer"].as_bool().unwrap();
            Ok(if m["is_writable"].as_bool().unwrap() {AccountMeta::new(key,signer)} else {AccountMeta::new_readonly(key,signer)})
          }).collect::<Result<Vec<_>>>()?, data:unhex(ix["data_hex"].as_str().unwrap())? };
        let payer=address(spec["payer"].as_str().unwrap())?; let slot=spec["slot"].as_u64().unwrap();
        let accounts2=spec["accounts"].as_array().unwrap().iter().map(|a| Ok(Recorded {
          key:address(a["key"].as_str().unwrap())?, account:Account {
            lamports:a["lamports"].as_u64().unwrap(), data:unhex(a["data_hex"].as_str().unwrap())?,
            owner:address(a["owner"].as_str().unwrap())?, executable:a["executable"].as_bool().unwrap(),
            rent_epoch:u64::MAX }
        })).collect::<Result<Vec<_>>>()?;
        let list:Vec<(String,String,Option<String>,Option<Vec<u8>>)>=vec![(operation.into(),"accepted replay settlement".into(),None,None)];
''' + t[b:]
a=t.index('                if a.key == proof.key'); b=t.index('                installed.insert',a); t=t[:a]+t[b:]
t=t.replace('let mut account = a.account.clone();','let account = a.account.clone();')
t=t.replace('"transactions_sha256": sha(&fs::read(&args[1])?), "sample_sha256": sha(sample_text.as_bytes()),','"manifest_sha256": sha(&fs::read(&args[1])?),')
t=t.replace('"f3_compute_limit": F3_LIMIT, "verifier_program": verifier_id, "pool_program": pool_id,','"f3_compute_limit": F3_LIMIT,')
t=t.replace('svm.add_program(address(&pool_id)?, &pool_elf)', 'svm.add_program(address(&pool_id)?, &if instrumented { fs::read(env::var("F3_POOL_INS")?)? } else { pool_elf.clone() })')
p=p.with_name('f3_specs.rs'); q=p.with_suffix('.new');q.write_text('// Status: target not yet established\n'+t);os.replace(q,p)
