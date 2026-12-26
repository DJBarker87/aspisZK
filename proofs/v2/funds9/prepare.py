"""Stage just the PIN-5 dependencies of the Pool execution theorems."""
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import subprocess
import sys

v2 = Path(__file__).resolve().parents[1]
out = Path('src')
pool, verifier = map(Path, sys.argv[1:])
if v2 in out.resolve().parents or out.resolve() in (v2, pool.resolve(), verifier.resolve()):
    sys.exit('Use a separate build directory')
for row in (v2 / 'pin18/pin18-raw-lean.sha256').read_text().splitlines():
    digest, path = row.split()
    if path.startswith('prover/'):
        continue
    raw = pool if path.startswith('pool/') else verifier
    if hashlib.sha256((raw / Path(path).name).read_bytes()).hexdigest() != digest:
        sys.exit('Unexpected PIN-5 input ' + path)

joint = runpy.run_path(str(v2 / 'funds4/joint_externals.py'))
joint['EXPECTED_SHAS'].update({
    k: hashlib.sha256((pool / (k + '.lean')).read_bytes()).hexdigest()
    for k in ('Types', 'Funs')
})
sys.argv[1:] = [str(pool), str(out / 'AspisV2Pool')]
joint['main']()
for name in ('TypesExternal_Template', 'Types', 'FunsExternal_Template', 'Funs'):
    f = verifier / (name + '.lean')
    (out / 'AspisV2').mkdir(parents=True, exist_ok=True)
    shutil.copyfile(f, out / 'AspisV2' / f.name.replace('_Template', ''))
for script in ('library', 'library4'):
    subprocess.run([sys.executable, '-B', v2 / ('refine/' + script + '.py'), out], check=True)

for mod in ('funds/DoubleSpend', 'funds2/RuntimeRows24', 'funds2/MarkerUniqueness24',
            'funds2/VaultCustody24', 'funds5/Outer', 'funds5/Handlers'):
    f = Path(mod + '.lean')
    (out / f.parent).mkdir(exist_ok=True)
    shutil.copyfile(v2 / f, out / f)
for f in (v2 / 'funds9').glob('*.lean'):
    shutil.copyfile(f, out / f.name)


def lines(file, *spans):
    src = (v2 / (file + '.lean')).read_text().splitlines(keepends=True)
    return ''.join(''.join(src[i-1:j]) + '\n' for i, j in spans)


# Reuse just the dispatch and exact call inversions, without importing a
# probability model or an earlier proof format.
(out / 'Dispatch.lean').write_text(
    'import funds2.RuntimeRows24\nopen V2.Funds2.RuntimeRows24\n' +
    lines('funds3/WholeDispatch24', (42, 48), (54, 454)) +
    '#print axioms process_instruction_complete_dispatch\n'
    '#print axioms dispatch_pool_instruction_v1_exact\nend V2.Funds3.WholeDispatch24\n')

prep = 'funds5p/PrepVault'
(out / 'Calls.lean').write_text(
    'import funds5.Handlers\n' + lines(prep, (59, 69), (77, 77)).replace(' V2.Sound.Concrete', '') +
    'open V2.Funds2.RuntimeRows24\nabbrev State := PhysicalAccountState24\n' +
    lines('funds5/Selection', (68, 70)) +
    lines(prep, (1285, 1334), (1399, 1523), (1591, 1669), (1674, 1823),
          (2091, 2095), (2101, 2104), (2109, 2129), (2147, 2158), (2163, 2169)) +
    '#print axioms deposit_calls_exact\n#print axioms checkpoint_calls_exact\n'
    '#print axioms terminal_calls_exact\nend V2.Funds5P\n')

# Name the full conclusion of the adapter inversion for use in traces.
adapter = lines('funds5p/Pin3VerifierCpi', (1, 2), (37, 108), (158, 161), (165, 180),
                (191, 442), (448, 478), (763, 765), (770, 770))
adapter = adapter.replace('Pin3VerifierCpi', 'Pin5VerifierCpi').replace('pin3_', 'pin5_')
start = adapter.index('    Slice.len accounts = 7#usize')
end = adapter.index(' := by', start)
body = adapter[start:end]
param = adapter[adapter.index('    (program_id'):adapter.index('    (hOk : AspisV2.r1_pool_adapter')]
adapter = adapter.replace(body, '    Verified program_id accounts data retVec').replace(
    'theorem pin5_process_w24_sound', 'def Verified\n' + param + '    : Prop :=\n' + body +
    '\n\ntheorem pin5_process_w24_sound')
(out / 'Adapter.lean').write_text(adapter)

scope = runpy.run_path(str(v2 / 'funds5/scope_writes.py'))['scope_writes']
writes = scope((v2 / 'funds4/NativePoolHandlers24.lean').read_text())
writes = writes[writes.index('private theorem usize_mul_eq_ok'):writes.index('/-! ## 5. Refined')]
(out / 'Writes.lean').write_text(
    'import funds2.MarkerUniqueness24\nimport funds2.VaultCustody24\n' +
    lines('funds4/NativePoolHandlers24', (58, 64), (66, 66)) + writes +
    '#print axioms write_terminal_state_w24_s1_s2_and_vaults\n'
    '#print axioms validate_exact_native_deposit_delta_sound\n'
    'end V2.Funds4.NativePoolHandlers24\n')

(out / 'Readback.lean').write_text(
    'import Calls\nimport Writes\nopen V2.Funds5P V2.Funds4.NativePoolHandlers24\n' +
    lines('funds5/Decode', (3, 9), (13, 55), (141, 222)) +
    lines('funds5/Master', (17, 21)) +
    'open V2.Funds2.VaultCustody24\n' +
    lines('funds3/SplVaultCustody24', (60, 228)) +
    lines('funds5/Spl', (42, 206)) +
    lines('funds5/Balances', (16, 131)) +
    lines('funds5/Credit', (28, 136), (140, 176)) +
    lines('funds5/Deposit', (36, 40)) +
    lines('funds5/Physical', (18, 28)) +
    lines('funds5/Selection', (72, 86)) +
    lines(prep, (2171, 2426), (2634, 2674), (2681, 2729)) +
    '#print axioms nativeCopy_of_proposed_unsigned_readback\n'
    '#print axioms creditReadback_of_proposed_unsigned_readback\n'
    '#print axioms load_calls\nend V2.Funds5\n')

# Pass the complete call equalities to each physical link. In particular the
# checkpoint image, page slot, request and two plans cannot vary independently.
header = '''import Genesis
set_option autoImplicit false
namespace V2.Funds9
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds4.NativePoolHandlers24 V2.Funds5 V2.Funds5P
'''
links = [header]
calls = (out / 'Calls.lean').read_text()
for name, effect in [
    ('deposit', '''e = .deposit (credits inputs.amount adjusted) ∧
      ∃ prep settled, AtomPoolOwnerWriteRow24 p pre prep ∧
        AtomPoolOwnerWriteRow24 p prep settled ∧ DepositLink p v pre settled a start adjusted ∧
        DepositWritesAt v a inputs mode page settled post'''),
    ('checkpoint', '''e = .checkpoint ∧ v.key ≠ c.key ∧ v.key ≠ m.key ∧
      ∃ prep mid, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
        WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)'''),
    ('terminal', '''e = .spend ⟨reqBytes,masterAI.key,nfBytes,ret,wd,fee⟩ ∧
      DispatchLink a layout reqBytes ret ∧
      ∃ prep mid settled, AtomPoolOwnerWriteRow24 p pre prep ∧ prep v.key = pre v.key ∧
        Leg p masterAI v prep mid wd ∧ Leg p masterAI v mid settled fee ∧
        TerminalWritesAt p v a layout lane.tree.root root idx laneBytes nfBytes settled post''')]:
    start = calls.index('    ∃ ', calls.index('theorem ' + name + '_calls_exact'))
    body = calls[start:calls.index(' := by', start)]
    body = body.replace('∃ ', '∀ ', 2 if name == 'checkpoint' else 1)
    links.append(f'''
def {name}Link (p : PK) (v : Vault) (pre post : State)
    (a : Slice AI) ({"_" if name == "checkpoint" else ""}ix : Bytes) ({"_" if name == "checkpoint" else ""}rent : solana_rent.Rent) (e : Event) : Prop :=
{body} →
      {effect}
''')
links.append('end V2.Funds9\n')
(out / 'Links.lean').write_text(''.join(links))

# Index each of the nine initial writes by both its real destination and image.
indices = ['Slice.index_usize a 0#usize = .ok m']
effects = []
for i in range(9):
    ai, img, size = ('m', 'image', 384) if not i else (f'l{i}', f'b{i}', 928)
    if i:
        indices += [f'Slice.index_usize a {i}#usize = .ok {ai}',
                    f'Slice.index_usize lanes {i-1}#usize = .ok {img}']
    effects += [f'v.key ≠ {ai}.key',
                f'WriteAccountDataEffect24 s{i} s{i+1} {ai} 0#usize {size}#usize (Array.to_slice {img})']
join = ' ∧\n      '.join
names = ['m'] + [f'l{i}' for i in range(1,9)] + [f'b{i}' for i in range(1,9)]
picks = [f'r{i}' for i in range(17)]
states = [f's{i}' for i in range(10)]
hyps = [h for i in range(9) for h in (f'k{i}', f'h{i}')]
with (out / 'Links.lean').open('a') as f:
    f.write(header[header.index('set_option'):] + f'''
def initLink (p : PK) (v : Vault) (pre s9 : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ created image lanes, Genesis p a ix rent image lanes →
    write_initialize_accounts_24 a created image lanes = .ok (.Ok ()) →
    ∀ {' '.join(names)}, {join(indices)} →
    ∃ funding {' '.join(states[:-1])}, e = .init funding ∧ AtomPoolOwnerWriteRow24 p pre s0 ∧
      cash v s0 = cash v pre + funding ∧
      {join(effects)}

theorem init_effect {{p v pre post a ix rent e}} (calls : InitialAt p a ix rent)
    (link : initLink p v pre post a ix rent e) :
    ∃ n, e = .init n ∧ Keeps p pre post ∧ cash v post = cash v pre + n := by
  obtain ⟨created,image,lanes,genesis,call⟩ := calls
  obtain ⟨{','.join(names+picks)},_,_,_,_,_,_,_,_,_,keep⟩ :=
    write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
  obtain ⟨n,{','.join(states[:-1])},eq,atom,bal,{','.join(hyps)}⟩ :=
    link _ _ _ genesis call {' '.join(names)} ⟨{','.join(picks)}⟩
  have after := (keep {'_ '*10} {' '.join('h'+str(i) for i in range(9))}).1
  refine ⟨n,eq,fun k hk => after k (V2.Funds2.MarkerUniqueness24.markerOccupied_preserved_nonPool atom hk),?_⟩
  rw [{', '.join(f'write_frame h{i} k{i}' for i in reversed(range(9)))},bal]

#print axioms init_effect
end V2.Funds9
''')

(out / 'Canonical.lean').write_text('import AspisV2Pool.Funs\n' +
    lines('funds5p/InitState', (28, 41)) +
    'abbrev P24 : Nat := 2 ^ 31 - 1\n' +
    lines('funds3/Poseidon24Match', (167, 169), (483, 501)) +
    lines('funds5p/InitState', (98, 103), (126, 135), (566, 599)) +
    '#print axioms digest24_canonical_of_lt\nend V2.Funds5P.InitState\n')

# Reify the signed test inputs as literal arrays. The proof remains in the
# simulator, identified by its hash. No evaluation of a concrete STARK in Lean.
receipt = json.loads((v2 / 'funds9/withdrawal.json').read_text())
ix = bytes.fromhex(receipt['instruction'])
if hashlib.sha256(ix).hexdigest() != receipt['sha256']['withdrawal.ix']:
    sys.exit('Inconsistent signed instruction')
blob = bytes.fromhex(receipt['return_data'])
if hashlib.sha256(blob).hexdigest() != receipt['sha256']['step3_withdrawal_C1_to_C2.return_data.bin']:
    sys.exit('Inconsistent return data')
values = dict(request=ix[:429], response=blob, serialBytes=ix[237:277],
              profile=ix[8:40], release=ix[40:72])
for key, encoded in receipt['keys'].items():
    values['pk_' + key] = bytes.fromhex(encoded)
for name, hexdata in receipt['spl'].items():
    data = bytes.fromhex(hexdata)
    if hashlib.sha256(data).hexdigest() != receipt['sha256'][name + '.bin']:
        sys.exit('Inconsistent SPL data')
    values[name.replace('-', '_')] = data
with (out / 'Bytes.lean').open('w') as f:
    f.write('import AspisV2Pool.Funs\nopen Aeneas.Std\nset_option maxRecDepth 4096\nnamespace V2.Funds9.Sample\n')
    for name, data in values.items():
        n = len(data)
        f.write(f'def {name} : Array U8 {n}#usize := Array.make {n}#usize [\n')
        f.write(',\n'.join('  ' + ','.join(f'{x}#u8' for x in data[i:i+16])
                          for i in range(0,n,16)) + '] (by rfl)\n')
    limbs = [int.from_bytes(ix[i:i+4], 'little') for i in range(237,277,4)]
    f.write('def nf : Array AspisV2Pool.aspis_core.field.M31 10#usize := Array.make 10#usize [' +
            ','.join(f'{x}#u32' for x in limbs) + ']\nend V2.Funds9.Sample\n')
