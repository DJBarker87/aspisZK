#!/usr/bin/env python3
"""Status: target not yet established. Planted adapter checks; no endpoint access."""
import base64, hashlib, importlib.util, json, os, pathlib, sys, tempfile
from solders.keypair import Keypair
from solders.hash import Hash
from solders.transaction import Transaction
from solders.system_program import transfer,TransferParams
from solders.pubkey import Pubkey
root=pathlib.Path(sys.argv[1]);root.mkdir(mode=0o700)
helper=pathlib.Path(sys.argv[2]);private=root/'private';private.mkdir(mode=0o700)
payer=Keypair();payerpath=root/'payer.json';payerpath.write_text(json.dumps(list(bytes(payer))));payerpath.chmod(0o600)
sys.argv=[str(helper),str(private),str(root/'public'),str(payerpath),'plan']
os.environ.pop('ASPIS_RPC_URL',None)
spec=importlib.util.spec_from_file_location('adapter',helper);a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
assert a.url is None
wire=bytes(Transaction.new_signed_with_payer([transfer(TransferParams(from_pubkey=payer.pubkey(),to_pubkey=Keypair().pubkey(),lamports=1))],payer.pubkey(),[payer],Hash.default())).hex()
called=[]
def reject(method,params):
    called.append(method)
    assert method=='simulateTransaction'
    return dict(value=dict(err=dict(InstructionError=[0,'InvalidArgument']),unitsConsumed=77,logs=['ws'+':'+'/'*2+'redaction.invalid/opaque']))
a.rpc=reject;a.planning=False
try:a.send_many([wire,wire],'planted-simulation-failure')
except RuntimeError:pass
else:raise AssertionError('simulation rejection did not stop')
assert called==['simulateTransaction']
rows=json.loads((root/'public/transactions.json').read_text());assert len(rows)==1 and rows[0]['outcome']=='simulation rejected'
assert rows[0]['simulation_logs']==['[endpoint redacted]']
assert rows[0]['signed_bytes_sha256']==hashlib.sha256(bytes.fromhex(wire)).hexdigest()
# Real format positive control and planted mismatching ELF hash.
program=Keypair().pubkey();pd=Pubkey.find_program_address([bytes(program)],Pubkey.from_string('BPFLoaderUpgradeab1e11111111111111111111111'))[0]
body=b'local fixture ELF';raw=(3).to_bytes(4,'little')+bytes(41)+body
loader='BPFLoaderUpgradeab1e11111111111111111111111'
def account(method,params):
    assert method=='getAccountInfo'
    is_program=params[0]==str(program)
    data=(2).to_bytes(4,'little')+bytes(pd) if is_program else raw
    return dict(value=dict(owner=loader,executable=is_program,data=[base64.b64encode(data).decode(),'base64']))
a.rpc=account
positive=a.program_hash(str(program),hashlib.sha256(body).hexdigest(),True)
try:a.program_hash(str(program),'00'*32,True)
except AssertionError:pass
else:raise AssertionError('planted wrong ELF accepted')
report=dict(status='Status: target not yet established',plan_import_without_endpoint='passed',planted_simulation_failure='fired; no send and no second simulation',signed_bytes_hash='matched',non_http_URL_redaction='passed',real_format_hash_control='passed',planted_wrong_elf_hash='fired')
(root/'checks.json').write_text(json.dumps(report,indent=2));print(json.dumps(report))
