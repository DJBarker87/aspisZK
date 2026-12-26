"""Measure PIN-5 query work independently of Merkle arity and final message length."""
from pathlib import Path

probe = Path('src/crates/aspis-r1-cost-probe/src')
raw = (probe/'f5w24_one_tx.rs').read_text()
weights = (probe/'f5w24_weights.rs').read_text()
body = raw[raw.index('#[inline(never)]\nfn lane_vals_f'):raw.index('#[inline(never)]\nfn finish_relation_round_g')]
body = body.replace('crate::f5w24_format::OPENINGS_BYTES','OPENING_BYTES * QUERIES')
mle = raw[raw.index('#[inline(never)]\nfn query_weight_mle_pairs_f5'):]
body += mle[:mle.index('\n}')+2]
prefix = (Path('multinote/parents.rs').read_text().split('// PINNED_KERNELS')[0]
          + raw[raw.index('use aspis_core::field::decic'):raw.index('use aspis_core::r0')])
prefix += '#[inline(always)]\n'+weights[weights.index('pub fn field_f('):weights.index('pub fn field_g(')]
prefix += '''
fn mark(s: &str) { msg!(s); sol_log_compute_units(); }
#[derive(Debug)]
enum Error { Parse }
const COLS:usize=30;
const BASE_COLS:usize=27;
const C1_POINT_BYTES:usize=128;
const C2_POINT_BYTES:usize=40;
const C1_LEAF_BYTES:usize=512;
const C2_LEAF_BYTES:usize=160;
const FOLDED_LEAF_BYTES:usize=160;
const OPENING_BYTES:usize=928;
'''
for q in (21,18,17):
    code = body.replace('QUERIES == 21', f'QUERIES == {q}').replace('group in 0..7', f'group in 0..{q//3}')
    if q == 17:
        start = code.index('let c = cc[0]')
        end = code.index('let c = cc[2]')
        tail = 'let cc = &ck[15..]; let mm = &mk[15..];' + code[start:end]
        code = code.replace('out[k] = F([\n            red_u64(s0)', tail+'out[k] = F([\n            red_u64(s0)')
        assert tail in code
    prefix += f'mod q{q} {{ use super::*; const QUERIES:usize={q};\n'
    prefix += '''
    pub struct QueryGeometryF5 { inverses:[[M31;5];QUERIES], line_z:[M31;QUERIES] }
    #[inline(never)]
    pub fn bench(bytes:&[u8], g:&[G;COLS], val:F) {
        let circle = alloc::boxed::Box::new([[val;QUERIES];4]);
        let geo = QueryGeometryF5 { inverses:[[M31(val.0[0]);5];QUERIES], line_z:[M31(val.0[1]);QUERIES] };
        let query = core::array::from_fn(|i| i as u32);
        let line = [[val;2];QUERIES];
        let w = [val;QUERIES];
        let digits = [[val;4];3];
        mark("startQ");
        let base = joint_base_g(bytes,g,&circle).unwrap();
        mark("base");
        let out = line_sums_and_cubic_g(bytes,&query,&geo,&w,&line,[g[0],g[1]],base);
        mark("lines");
        let mle = query_weight_mle_pairs_f5(&geo,&[val;6],&digits,&w);
        mark("mle");
        core::hint::black_box((out,mle));
    }
    '''.replace('startQ',f'start{q}') + code + '\n}\n'
prefix += '''
fn entry(_p:&Pubkey,_a:&[AccountInfo],data:&[u8])->ProgramResult {
    let val=F([u32::from(data[0])+1;5]);
    let g=[G::new(val,val);COLS];
    let bytes=vec![data[0]+1;21*928];
    mark("empty");mark("end");
    q21::bench(&bytes,&g,val);
    q18::bench(&bytes[..18*928],&g,val);
    q17::bench(&bytes[..17*928],&g,val);
    Ok(())
}
entrypoint!(entry);
'''
Path('src/programs/twoin-bench/src/lib.rs').write_text(prefix)
