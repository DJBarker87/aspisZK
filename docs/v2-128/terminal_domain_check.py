"""Direct per-query reference for the enlarged-domain packed path, host only."""
from pathlib import Path
p=Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
import os
q=int(os.getenv('COUNT','19'))
length={17:96411,18:96783,19:97955}[q]
s=p.read_text()
assert f'PROOF_BYTES == {length}' in s
i=s.index('    Ok(FoldSums{lhs1',s.index('fn wide_folds('))
j=s.index('\n}',i)
ref=Path('terminal_rho_check.py').read_text()
body=ref[ref.index('    let mut direct=FoldSums'):ref.index('    Ok(direct)')]
if 'fn line_sums(' in s:
    for key in ('lhs1','rhs1','rhs2'):
        body=body.replace(f'combine(low.{key},high.{key})',key)
p.write_text(s[:i]+body+'    Ok(direct)'+s[j:])
driver=Path('terminal_inverse_check.rs').read_text()
driver=driver[:driver.index('    let old =')]+'''    let mut count=0;
    let path=std::env::args().nth(1).unwrap();
    for file in fs::read_dir(&path).unwrap() {
        let mut bytes=fs::read(file.unwrap().path()).unwrap();
        assert_eq!(bytes.len(),N+97955);
''' +driver[driver.index('        let statement'):driver.index('        assert!(check(&previous)')]+'''        for off in [0,16,25863,97190,97191,97574,97575,97954] {
            bytes[N+off]^=1;
            assert!(check(&bytes).is_err());
            bytes[N+off]^=1;
        }
        count+=1;
    }
    println!("{} accepted and {} changes rejected",count,count*8);
    assert_eq!(count,8);
}
'''
cert=length-20*q-384
offsets=[0,16,10055+832*q,cert-1,cert,cert+383,cert+384,length-1]
driver=driver.replace('N+97955',f'N+{length}').replace('[0,16,25863,97190,97191,97574,97575,97954]',str(offsets))
Path('stage/proofs/emission/r1-cost-probe/src/bin/terminal_check.rs').write_text(driver)
