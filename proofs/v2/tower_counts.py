#!/usr/bin/env python3
"""Host-only top-level field-call census. Apply once to a disposable tree."""
from pathlib import Path
import re,json,sys
root=Path(sys.argv[1]);labels=[];copy_mode=len(sys.argv)>2 and sys.argv[2]=='copy'
# Every selected public operation receives a nesting guard. Nested operations
# are excluded so multiplying an E element does not also charge its K children.
for rel in ['crates/aspis-core/src/field.rs','crates/aspis-core/src/field/wide_exact.rs','crates/aspis-statement/src/pool_v1/point_field.rs']:
    p=root/rel
    if not p.exists():continue
    s=p.read_text();typ='';changes=[]
    pat=r'impl(?:<[^\n]*>)?\s+(\w+)[^{]*\{|pub fn (\w+)[^{;]*\{'
    for m in re.finditer(pat,s):
        if m.group(1):typ=m.group(1);continue
        name=m.group(2)
        if name not in ['mul','square','add','sub','neg','double','half','mul_add','mul_m31','mul_qm31','mul_cm31','opening2_product_folds','reduce_u64','push','finish','inv']:continue
        label=typ+'.'+name
        if label not in labels:labels.append(label)
        changes.append((m.end(),f'#[cfg(not(target_os="solana"))] let _tower_guard=aspis_core::tower_counter::enter({labels.index(label)});' if 'aspis-statement' in rel else f'#[cfg(not(target_os="solana"))] let _tower_guard=crate::tower_counter::enter({labels.index(label)});'))
    for i,t in reversed(changes):s=s[:i]+t+s[i:]
    p.write_text(s)
core=root/'crates/aspis-core/src/lib.rs';core.write_text(core.read_text()+'\npub mod tower_counter;\n')
(root/'crates/aspis-core/src/tower_counter.rs').write_text('''use core::sync::atomic::{AtomicU64,AtomicUsize,Ordering::Relaxed};
static DEPTH:AtomicUsize=AtomicUsize::new(0);
pub static COUNTS:[AtomicU64;256]=[const{AtomicU64::new(0)};256];
pub struct Guard;
pub fn enter(id:usize)->Guard{if DEPTH.fetch_add(1,Relaxed)==0{COUNTS[id].fetch_add(1,Relaxed);}Guard}
impl Drop for Guard{fn drop(&mut self){DEPTH.fetch_sub(1,Relaxed);}}
pub fn snapshot()->[u64;256]{core::array::from_fn(|i|COUNTS[i].load(Relaxed))}
''')
(root/'tower-count-labels.json').write_text(json.dumps(labels,indent=2)+'\n')
# Bracket the same terminal and opening components used in the CU profiles.
helper='''
#[inline(never)] fn tower_mark(id:u64){extern crate std;std::println!("TOWER_COUNT {} {:?}",id,aspis_core::tower_counter::snapshot());}
'''
files={
'crates/aspis-statement/src/pool_v1/point_terminal.rs':[
('    let selectors = Selectors::boxed_at_point(point);','    tower_mark(100);\n    let selectors = Selectors::boxed_at_point(point);\n    tower_mark(101);'),
('    let semantic = semantic_packed','    tower_mark(102);\n    let semantic = semantic_packed'),('    let h1_z =','    tower_mark(103);\n    let h1_z ='),('    let prepared_theta =','    tower_mark(104);\n    let prepared_theta ='),('    Ok((\n        composition.add','    tower_mark(105);\n    Ok((\n        composition.add')],
'crates/aspis-r1-cost-probe/src/one_tx.rs':[
('    let w=wide_batch(&mut p,hash)?;','    tower_mark(30);\n    let w=wide_batch(&mut p,hash)?;\n    tower_mark(31);'),
('    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;','    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;\n    tower_mark(32);'),
('    let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;','    tower_mark(40);\n    let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;'),
('    let w_at=weights.at_table(p.alpha,p.kappa,r,eq,&digits)?;','    let w_at=weights.at_table(p.alpha,p.kappa,r,eq,&digits)?;\n    tower_mark(41);')],
'crates/aspis-r1-cost-probe/src/point_verify.rs':[
('                running=wide_round(row,payload,running,x)?;','                tower_mark(20);\n                running=wide_round(row,payload,running,x)?;\n                tower_mark(21);')]
}
if copy_mode:
    # Bracket strings are shared with the retained COPY attribution overlay.
    import subprocess
    subprocess.run([sys.executable,'opening2_copy_profile.py'],cwd=root,check=True)
    for rel in ['crates/aspis-r1-cost-probe/src/r1_semantic.rs','crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs','crates/aspis-r1-cost-probe/src/one_tx.rs']:
        p=root/rel;s=p.read_text().replace('#[cfg(not(target_os="solana"))] let _=id;', '#[cfg(not(target_os="solana"))] {extern crate std;std::println!("TOWER_COUNT {} {:?}",id,aspis_core::tower_counter::snapshot());}')
        p.write_text(s)
    (root/'crates/aspis-r1-cost-probe/examples/tower_copy.rs').write_text('''use aspis_prover::{r0_fixture,HOST_HASH};
use aspis_core::digest::LegacyHashFn;
use aspis_r1_cost_probe::verifier::candidate::one_tx;
fn main(){assert!(!cfg!(debug_assertions));let f=r0_fixture::prepare_with_fee(true,37);
let raw=std::fs::read("fixtures-copy/withdrawal.bin").unwrap();let proof=&raw[1948..];assert_eq!(proof.len(),100907);
println!("TOWER_START {:?}",aspis_core::tower_counter::snapshot());
let statement=aspis_statement::pool_v1::decode_pool_v1_pair_forest_terminal_statement_v1(&raw[..1948]).unwrap();
one_tx::verify_unobserved(statement.semantic_public(),proof,LegacyHashFn(HOST_HASH)).unwrap();
println!("TOWER_TOTAL {:?}",aspis_core::tower_counter::snapshot());}
''')
    sys.exit(0)
for rel,edits in files.items():
    p=root/rel;s=p.read_text()
    for a,b in edits:
        assert a in s,(rel,a);s=s.replace(a,b)
    p.write_text(s+helper)
# Reuse the cached fixture and stop after one native verification.
p=root/'crates/aspis-r1-cost-probe/examples/opening_fixture.rs';s=p.read_text();i=s.index('    let at=compact::OFF_SEMANTIC');s=s[:i]+'    println!("TOWER_TOTAL {:?}",aspis_core::tower_counter::snapshot());\n}\n';s=s.replace('    check(&proof).unwrap();','    println!("TOWER_START {:?}",aspis_core::tower_counter::snapshot());\n    check(&proof).unwrap();');p.write_text(s)
