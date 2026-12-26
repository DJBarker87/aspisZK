from pathlib import Path
p=Path('stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs')
s=p.read_text()
i=s.index('    let (pinned, _) = checked(prover::prove_masked_fixture(')
j=s.index('    let hash = LegacyHashFn',i)
s=s[:i]+'''    let mut seed=1u8;
    let (pinned, _) = loop {
        eprintln!("fixture seed {seed}");
        match prover::prove_masked_fixture(f.public(),&f.compiled,Variant::S2,HOST_HASH,&[seed;32]) {
            Ok(pair)=>break pair,
            Err(aspis_r1_cost_probe::verifier::Error::Rejected) if seed<4 => {eprintln!("fixture rejected"); seed+=1;},
            Err(e)=>return Err(anyhow!("{e:?}"))
        }
    };
'''+s[j:]
p.write_text(s)
