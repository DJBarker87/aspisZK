"""Emit small translated computations on the signed PIN-5 images."""
from pathlib import Path
import json
import struct
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]) / "compose6"
out.mkdir(exist_ok=True)
e = here / 'evidence'
trace = json.loads((e / "trace.json").read_bytes())
def blob(k):
    return (e / 'bytes' / k).read_bytes()
def image(i, phase='pre'):
    return blob(trace['pool'][phase]['accounts'][i]['sha256'])
def literal(xs, t='u8'):
    return f"(Array.make {len(xs)}#usize [" + ",".join(f"{x}#{t}" for x in xs) + "])"

header = """noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
open Aeneas Aeneas.Std
namespace V2.Compose.Codec
"""
request = blob(trace['verifier']['pre']['instruction'])
response = blob(trace['verifier']['post']['return_sha256'])
pay = request[113:]
trees = [image(2)[80:], response[40:]]
data = dict(m=image(0), ck=image(1), ln=image(2), reg=image(7), ent=image(8),
            ix=request, ret=response, pay=pay, live=trees[0], after=trees[1], newLane=image(2,'post'),
            k=image(0)[8:40], mint=image(0)[104:136], token=image(0)[136:168],
            profile=request[8:40], release=request[40:72], program=request[72:104],
            dom=image(1)[40:72], dest=pay[168:200], payout=pay[248:280], delivery=pay[280:312],
            binding=response[8:40])
for i in [8,40,72,120,152,184,216]:
    data[f'r{i}'] = image(7)[i:i+32]
for i in [8,40,72,104,136,168,200,232,280]:
    data[f'e{i}'] = image(8)[i:i+32]
digests = [pay[84:124],pay[124:164],pay[204:244]]
for tree in trees:
    digests.extend(tree[i:i+40] for i in range(8,848,40))
digests = list(dict.fromkeys(digests))
def index(b):
    return digests.index(b)
base = ["import compose6.Machine", header]
for n,b in data.items():
    base.append(f"def {n} := {literal(b)}")
for i,b in enumerate(digests):
    base.append(f"def b{i} := {literal(b)}")
    base.append(f"def d{i} := {literal(struct.unpack('<10I',b),'u32')}")
base.append('def seqs := ' + literal([1,1,2,1,1,1,1,1],'u64'))
def emit(n,lines):
    (out/(n+'.lean')).write_text("\n".join(lines+['end V2.Compose.Codec','']))
emit('Bytes6',base)
for ns,side in [('AspisV2Pool','P'),('AspisV2','V')]:
    def start(*imports):
        return ['import compose6.'+n for n in imports]+[header, f'namespace {side}',
                f'open {ns} {ns}.aspis_statement.poseidon24',
                f'open {ns}.aspis_statement.pool_v1.f5w24_types',
                f'open {ns}.aspis_statement.pool_v1.pair_forest_accounts',
                f'open {ns}.aspis_statement.pool_v1.verifier_registry']
    def write(n):
        emit(side+n,lines+[f'end {side}'])
    def prove(name,lhs,rhs,rules=()):
        lines.extend([f'theorem {name} : {lhs} = .ok ({rhs}) := by',
                      '  runCodec ['+', '.join(rules)+']',f'#print axioms {name}'])
    lines = start("Bytes6")
    lines.extend(['''def master : PoolV1PairForestMasterV1 :=
  ⟨254#u8,⟨r8,mint,token,77#u32,dom⟩,⟨3#u8,r120,r40,r72⟩,255#u8,true,2#u64,seqs⟩
def checkpoint : PairForestCheckpoint24 := ⟨r8,dom,1#u64,d0,seqs,254#u8⟩
def payment : PaymentPublic24 :=
  .Withdrawal ⟨r8,dom,1#u64,d0,d1,77#u32,250#u32,dest,d2,37#u32,payout,delivery,0#u32⟩
def terminal : PairForestTerminalRequest24 := ⟨profile,release,program,3#u8,1#u64,payment⟩
def registryRow : VerifierRegistryV2 :=
  ⟨2#u8,255#u8,r8,r40,r72,1#u64,1#u64,r120,r152,r184,255#u8,r216⟩
def entryRow : VerifierRegistryEntryV2 :=
  ⟨.Active,2#u8,254#u8,e8,e40,e72,e104,e136,e168,255#u8,e200,e232,0#u64,18446744073709551615#u64,e280⟩'''])
    for i,t in enumerate(trees):
        ids = [index(t[j:j+40]) for j in range(8,848,40)]
        lines.append(f'def frontier{i} := Array.make 20#usize ['+', '.join(f'd{j}' for j in ids[1:])+']')
        lines.append(f'def tree{i} : IncrementalMerkleTree24 := ⟨{i+1}#u64,d{ids[0]},frontier{i}⟩')
        lines.append(f'def lane{i} : PairForestLaneState24 := ⟨r8,3#u8,255#u8,tree{i}⟩')
    lines.append('def candidate : PairVerifiedAfterstate24 := ⟨2#u64,tree1.root,frontier1⟩')
    write('Values')
    for typ,lhs,rhs in [('Master','decode_pool_v1_pair_forest_master_v1 m.to_slice','master'),
                        ('Registry','decode_verifier_registry_v2 reg.to_slice','registryRow'),
                        ('Entry','decode_verifier_registry_entry_v2 ent.to_slice','entryRow')]:
        lines = start(side+'Values')
        if typ == 'Master':
            lines.insert(0, 'import compose6.Sizes')
            lines.append("""theorem count8 :
    lift (UScalar.cast .U8 POOL_V1_PAIR_FOREST_LANE_COUNT) = .ok 8#u8 := by
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  simp [POOL_V1_PAIR_FOREST_LANE_COUNT]

theorem depth20 :
    lift (UScalar.cast .U8 aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH) = .ok 20#u8 := by
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  simp [aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH]

theorem policyOffset : MASTER_POLICY_OFFSET = .ok 208#usize := by
  unfold MASTER_POLICY_OFFSET MASTER_IDENTITY_OFFSET aspis_statement.pool_v1.format.POOL_V1_IDENTITY_BYTES
  exact V2.Funds2.RuntimeRows24.usize_add_eq_ok _ _ _ rfl

theorem formatOK : POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING = .ok k := by
  runCodec [count8,depth20]

""")
        prove('read'+typ,lhs,'.Ok '+rhs,['count8','formatOK','policyOffset'] if typ == 'Master' else [])
        write(typ)
    for i in range(len(digests)):
        lines = start('Bytes6')
        prove(f'dec{i}',f'decode_digest24_canonical b{i}',f'.Ok d{i}')
        prove(f'valid{i}',f'digest24_canonical d{i}','true')
        if side == 'P':
            prove(f'enc{i}',f'encode_digest24_canonical d{i}',f'b{i}')
        write('Digest'+str(i))
    lines = start(side+'Values',side+'Digest0')
    prove("checkpointOK","PairForestCheckpoint24.decode ck.to_slice",".Ok checkpoint",['dec0'])
    write('Checkpoint')
    lines = start('Chunks',side+'Values',*(side+'Digest'+str(j) for j in range(3)))
    prove("paymentOK","PaymentPublic24.validate payment",".Ok ()",['valid0','valid1','valid2'])
    prove("readPayment","PaymentPublic24.decode pay.to_slice",".Ok payment",['dec0','dec1','dec2','paymentOK'])
    prove("readRequest","PairForestTerminalRequest24.decode ix.to_slice",".Ok terminal",['laneNumber','readPayment', 'vRequest' if side=='V' else 'V2.Funds2.MarkerUniqueness24.terminal_request_24_bytes_eq'])
    if side == 'P':
        prove("writePayment","PaymentPublic24.encode payment",".Ok pay",['enc0','enc1','enc2','paymentOK'])
    write("Request")
    for i,t in enumerate(trees):
        ids = [index(t[j:j+40]) for j in range(8,848,40)]
        src = ['live','after'][i]
        def group():
            return start('Chunks',side+'Values',*(side+'Digest'+str(j) for j in ids))
        lines = group()
        for j in range(21):
            values = [f'd{x}' for x in ids[1:j+1]] + ['(Array.repeat 10#usize 0#u32)']*(20-j)
            lines.append(f'def partial{i}_{j} := Array.make 20#usize [' + ','.join(values)+']')
        def rows(kind,call,args):
            facts = []
            for j in range(21):
                lhs, rhs, helpers = args(j)
                n = f'{kind}{i}_{j}'
                prove(n,f'{call}.body {lhs} {j}#usize',rhs,helpers)
                facts.append(n)
            return facts
        def read(j):
            arg = f'{src}.to_slice partial{i}_{j}'
            if j == 20:
                return arg, f'.done (frontier{i},20#usize)', []
            lines.append(f'def cut{i}_{j} := readRange {src} {48+40*j}#usize {88+40*j}#usize b{ids[j+1]} (by decide) (by decide) rfl')
            return arg, f'.cont (partial{i}_{j+1},{j+1}#usize)',[f'dec{ids[j+1]}',f'cut{i}_{j}']
        facts = rows('row','decode_frontier_loop',read)
        prove('readFront'+str(i),f'decode_frontier {src}.to_slice',f'.Ok frontier{i}',facts[::-1])
        write('Front'+str(i))
        lines = group()
        def validate(j):
            arg = f'{i+1}#u64 tree{i}.root frontier{i}'
            if j == 20:
                return arg, '.done (.Ok ())', []
            return arg, f'.cont {j+1}#usize',[f'valid{ids[j+1]}',f'offset32 {j}#usize {j}#u32 rfl']
        facts = rows('test','IncrementalMerkleTree24.validate_loop',validate)
        prove('validateTree'+str(i),f'IncrementalMerkleTree24.validate tree{i}', '.Ok ()',
              [f'valid{ids[0]}']+facts[::-1])
        write('Validate'+str(i))
        lines = start('Chunks',side+'Front'+str(i),side+'Validate'+str(i))
        prove(f'readTree{i}',f'IncrementalMerkleTree24.decode {src}.to_slice',f'.Ok tree{i}',
              ['vTree' if side=='V' else 'V2.Funds4.NativePoolHandlers24.tree_state_24_bytes_eq', f'dec{ids[0]}',f'readFront{i}',f'validateTree{i}'])
        if i == 0:
            prove('readLane','PairForestLaneState24.decode ln.to_slice','.Ok lane0',['laneNumber','readTree0','vLane' if side=='V' else 'pLane'])
        else:
            prove('readAfter','PairVerifiedAfterstate24.decode after.to_slice','.Ok candidate',['readTree1'])
            if side == 'P':
                prove('readReturn','PairForestTerminalResult24.decode ret.to_slice','.Ok ⟨binding,candidate⟩',['readAfter','V2.Compose.Step3.result_size','V2.Funds4.NativePoolHandlers24.tree_state_24_bytes_eq'])
        write('Tree'+str(i))
    if side == 'P':
        lines = group()
        for j in range(21):
            n = 48+40*j
            lines.append(f'def prefix{j} : Array U8 848#usize := Array.from ' +
                         f'((after.val.take {n}) ++ List.replicate {848-n} 0#u8) ' +
                         '(by rw [List.length_append,List.length_take,List.length_replicate,after.property]; rfl)')
        def encode(j):
            arg = f'frontier1 prefix{j}'
            if j == 20:
                return arg, '.done after', []
            return arg, f'.cont (prefix{j+1},{j+1}#usize)',[f'enc{ids[j+1]}']
        facts = rows('store','IncrementalMerkleTree24.encode_loop',encode)
        prove('writeTree','IncrementalMerkleTree24.encode tree1','after',[f'enc{ids[0]}']+facts[::-1])
        write('Write')
