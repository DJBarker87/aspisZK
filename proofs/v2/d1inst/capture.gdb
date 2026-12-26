set pagination off
set print thread-events off
set debuginfod enabled off
python
import gdb, os, hashlib
case = os.environ['CASE']
assert case in ('withdrawal','transfer')
assert hashlib.sha256(open('v2_record_fixture','rb').read()).hexdigest() == 'c7f33b3dced64ca3c36d0aa3439f5d6c8f5179360807dc60ca52bd9aa6e97df5'
def reg(s): return int(gdb.parse_and_eval('$'+s))
def read(a,n): return bytes(gdb.selected_inferior().read_memory(a,n))
def u64(v,i): return int.from_bytes(v[i:i+8],'little')
end
break *'aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks'
break *'v2_record_fixture::main'+0xa629
python gdb.execute('run '+case)
python
v=read(reg('rdx'),27*24)
assert all(u64(v,i)==u64(v,i+16)==1024 for i in range(0,len(v),24))
cols=[read(u64(v,i+8),4096) for i in range(0,len(v),24)]
assert cols[14][:4]==bytes.fromhex('01005341')
open(case+'.trace','wb').write(b''.join(cols))
end
continue
python
assert reg('rdx') == 65372
proof=read(reg('rsi'),65372)
assert proof.startswith(b'ASPIS5F5')
open(case+'.proof','wb').write(proof)
class HashCalls(gdb.Breakpoint):
 def stop(self):
  n=reg('rdx')
  assert 0<n<=32
  parts=read(reg('rsi'),16*n)
  key=b''.join(read(u64(parts,i),u64(parts,i+8)) for i in range(0,len(parts),16))
  calls.write(len(key).to_bytes(2,'little')+key)
  return False
calls=open(case+'.queries','wb')
HashCalls('*'+hex(reg('pc')+0x686b0-0x60749))
end
continue
python calls.close()
