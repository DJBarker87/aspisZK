"""Recompute buffer offsets and compare the writers and the replay reader."""
import ast
import re
import sys
from pathlib import Path
from hashlib import sha256

if not __debug__:
    raise RuntimeError("run without -O")
base = Path(sys.argv[1])/'crates/aspis-r1-cost-probe/src'
def read(name, digest):
    raw = (base/('f5w24_'+name+'.rs')).read_bytes()
    assert sha256(raw).hexdigest() == digest
    return re.sub(r'//[^\n]*','',raw.decode())

fmt = read('format','666b85e47afdca6e8ba1bde9485bfa1a27d092ec2ae480f0ce568c9c90274758')
prove = read('prover','ab1d19f19b34e4a6d6410f366af26f6203acc87a30d60e8c022f6fa71ba99f4d')
verify = read('verify','200cd3b188de108b8a949c226736caf62c6682e72fceeb02533959fe8392c465')
tail = read('one_tx','bdd20a3d79f77834e019c6ffa730745e68bffba8e1a7dbc4eee2862612218630')
values = {}
def number(x):
    if isinstance(x,ast.Name):
        return values[x.id]
    if isinstance(x,ast.Constant) and type(x.value) is int:
        return x.value
    if isinstance(x,ast.Subscript):
        return number(x.value)[number(x.slice)]
    if isinstance(x,ast.BinOp):
        a,b = number(x.left),number(x.right)
        if isinstance(x.op,ast.Add):
            return a+b
        if isinstance(x.op,ast.Mult):
            return a*b
    raise ValueError(ast.dump(x))

for name,exp in re.findall(r'pub const (\w+): (?:usize|\[usize; 3\]) =\s*([^;]+);',fmt):
    if name == 'SLOT_NODES':
        values[name] = ast.literal_eval(exp)
    else:
        values[name] = number(ast.parse(' '.join(exp.split()),mode='eval').body)
    if name == 'PROOF_BYTES':
        break
assert values['QUERIES'] == 21 and values['SLOT_NODES'] == [347,347,307]
assert values['OPENINGS_BYTES'] == 21*928
assert values['NODES_BYTES'] == 1001*32
parts = 'HEADER SEMANTIC OOD INACTIVE ROUND0 FOLDED_ROOT ROUND1 FINAL OPENINGS NODES CERTIFICATE GEOMETRY'.split()
offsets = [values['OFF_'+x] for x in parts]+[values['PROOF_BYTES']]
assert offsets == [0,16,8040,9840,9880,10120,10152,10392,12952,32440,64472,64952,65372]
print('part\tstart\tend\tbytes')
for name,x,y in zip(parts,offsets,offsets[1:]):
    print(name,x,y,y-x,sep='\t')

def ordered(s, *items):
    k = 0
    for token in items:
        k = s.index(token,k)+len(token)

ordered(prove,'t.scalar_f(31, &inactive_bytes, false)','t.scalar_g(32, &c0_bytes, false)',
        'payload33.extend_from_slice(&folded_root);','payload33.extend_from_slice(&c1_bytes);',
        't.scalar_g(33, &payload33, false)','let queries = t.queries(34, &final_bytes)?;',
        'trace_guard_w24(&w, &queries, 3)?;', 'prefix.extend_from_slice(MAGIC);',
        'prefix.push(Variant::S2.tag());','prefix.extend_from_slice(&[0u8; 7]);',
        *['prefix.extend_from_slice(&'+x+');' for x in
          'sem_bytes ood_bytes inactive_bytes c0_bytes folded_root c1_bytes final_bytes'.split()],
        'append_openings(hash, &mut prefix, &queries,','q1, queries, ranks, prefix)',
        'distinct_sorted(&queries, false)','distinct_sorted(&queries, true)',
        *[f'append_slot(&mut prefix, {mp}, SLOT_NODES[{i}])?;' for i,mp in enumerate(['mp_c1','mp_c2','mp_f'])],
        'build_certificate_and_hints_f5(public, &prefix, hash)?;', 'Ok((full, ranks))')
ordered(verify, 'let ood_bytes = &proof[OFF_OOD..OFF_INACTIVE];',
        'let round0 = &proof[OFF_ROUND0..OFF_FOLDED_ROOT];',
        'let folded_and_r1 = &proof[OFF_FOLDED_ROOT..OFF_FINAL];',
        'let final_message = &proof[OFF_FINAL..OFF_OPENINGS];','t.sample_affine_g(30, ood_bytes)',
        't.scalar_f(31, &proof[OFF_INACTIVE..OFF_ROUND0], false)',
        't.scalar_g(32, round0, false)','t.scalar_g(33, folded_and_r1, false)',
        'let queries = t.queries(34, final_message)?;')
ordered(tail, 'if prefix_with_nodes.len() != OFF_CERTIFICATE','buf.extend_from_slice(prefix_with_nodes);',
        'buf.resize(crate::f5w24_format::PROOF_BYTES, 0);',
        'PreparedF5W24::from_proof(public, &buf, hash, &mut g)?;',
        'compute_geometry_hints_f5(&p.queries)?;',
        'buf[OFF_CERTIFICATE..OFF_GEOMETRY].copy_from_slice(&cert);',
        'buf[OFF_GEOMETRY..].copy_from_slice(&hints);','Ok(buf)')
