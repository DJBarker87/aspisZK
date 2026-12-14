"""Diagnostic-only CU brackets. Apply to a copy of the measured source."""
from pathlib import Path
helper='''
#[inline(never)]
fn opening_mark(id:u64) {
    #[cfg(target_os="solana")]
    unsafe {
        // SBF v3 static syscall addresses: Murmur3(name, 0), as in solana-define-syscall.
        let sol_log_64_:extern "C" fn(u64,u64,u64,u64,u64)=core::mem::transmute(1546269048usize);
        let sol_log_compute_units_:extern "C" fn()=core::mem::transmute(1387942038usize);
        sol_log_64_(0x50524f46,id,0,0,0);
        sol_log_compute_units_();
    }
    #[cfg(not(target_os="solana"))] let _=id;
}
'''
def edit(path, edits):
    p=Path(path); s=p.read_text()
    for a,b in edits:
        assert a in s,(path,a)
        s=s.replace(a,b)
    p.write_text(s+helper)
src='crates/aspis-r1-cost-probe/src/'
pool='crates/aspis-statement/src/pool_v1/'
edit(src+'point_verify.rs',[
('    let public_bytes=', '    opening_mark(10);\n    let public_bytes='),
('                running=wide_round(row,payload,running,x)?;', '''                if row==15 {
                    let mut acc=wide[0];
                    opening_mark(80);
                    for _ in 0..32 {acc=core::hint::black_box(acc).mul(core::hint::black_box(wide[1]));}
                    core::hint::black_box(acc);
                    opening_mark(81);
                    let prepared=aspis_statement::pool_v1::point_field::Prepared::new(wide[1]);
                    opening_mark(82);
                    for _ in 0..32 {acc=prepared.mul(core::hint::black_box(acc));}
                    core::hint::black_box(acc);
                    opening_mark(83);
                }
                opening_mark(20);
                running=wide_round(row,payload,running,x)?;
                opening_mark(21);'''),
('    let terminal=', '    opening_mark(11);\n    let terminal='),
('    let mask=', '    opening_mark(12);\n    let mask=')])
edit(pool+'point_terminal.rs',[
('    let selectors = Selectors::boxed_at_point(point);','    opening_mark(100);\n    let selectors = Selectors::boxed_at_point(point);\n    opening_mark(101);'),
('    let semantic = semantic_packed', '    opening_mark(102);\n    let semantic = semantic_packed'),
('    let h1_z =','    opening_mark(103);\n    let h1_z ='),
('    let prepared_theta =','    opening_mark(104);\n    let prepared_theta ='),
('    Ok((\n        composition.add','    opening_mark(105);\n    Ok((\n        composition.add')])
edit(src+'one_tx.rs',[
('    let w=wide_batch(&mut p,hash)?;', '    opening_mark(30);\n    let w=wide_batch(&mut p,hash)?;\n    opening_mark(31);'),
('    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;', '    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;\n    opening_mark(32);'),
('    let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;', '    opening_mark(40);\n    let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;'),
('    let w_at=weights.at_table(p.alpha,p.kappa,r,eq,&digits)?;', '    let w_at=weights.at_table(p.alpha,p.kappa,r,eq,&digits)?;\n    opening_mark(41);'),
('    merged_merkle(proof, &p, &folded_root, hash)?;', '    opening_mark(50);\n    merged_merkle(proof, &p, &folded_root, hash)?;\n    opening_mark(51);')])
