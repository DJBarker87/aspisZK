"""Enable actual transaction signature checks in the isolated LiteSVM harness."""
from pathlib import Path
p=Path('stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs')
s=Path('unsigned.orig').read_text()
start=s.index('pub(crate) const PAYER:')
end=s.index('\n',start)
s=s[:start]+'''
fn signer() -> &'static solana_keypair::Keypair {
    static KEY:std::sync::OnceLock<solana_keypair::Keypair>=std::sync::OnceLock::new();
    KEY.get_or_init(|| {
        use std::os::unix::fs::OpenOptionsExt;
        let path=std::env::var_os("SIM_SIGNER").expect("private simulator key path");
        if std::path::Path::new(&path).exists() {
            return solana_keypair::read_keypair_file(path).unwrap();
        }
        let key=solana_keypair::Keypair::new();
        let mut f=std::fs::OpenOptions::new().write(true).create_new(true).mode(0o600).open(path).unwrap();
        solana_keypair::write_keypair(&key,&mut f).unwrap();
        f.sync_all().unwrap();
        key
    })
}
fn sim_payer() -> Pubkey {
    use solana_signer::Signer;
    Pubkey::new_from_array(signer().pubkey().to_bytes())
}
''' +s[end:]
s=s.replace('PAYER','sim_payer()').replace('.with_sigverify(false)', '.with_sigverify(true)')
i=s.index('    let count = message.header()')
j=s.index('    s.send_transaction(tx)',i)
s=s[:i]+'''    let tx = VersionedTransaction::try_new(message, &[signer()])?;
'''+s[j:]
i=s.index('    let count = message.header()')
j=s.index('\n}',i)
s=s[:i]+'''    Ok(VersionedTransaction::try_new(message, &[signer()])?)'''+s[j:]
if 'LOW_CAP' in __import__('os').environ:
    s=s.replace('1_400_000)?;', '1_299_999)?;').replace('1_399_999)?','1_299_998)?')
p.write_text(s)
