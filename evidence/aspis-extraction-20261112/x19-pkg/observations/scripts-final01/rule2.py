#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import pathlib, re, shutil, sys, hashlib
w=pathlib.Path(sys.argv[1]); d=pathlib.Path(sys.argv[2]) if len(sys.argv)>2 else w/'x19/rule2'; d.mkdir(exist_ok=False)
for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
    raw=w/f'x7/runs/d634ff96a62/{prog}/aeneas/raw/{ns}'
    dest=d/'src'/ns; dest.mkdir(parents=True)
    (d/'out'/ns).mkdir(parents=True)
    for m in ['Types','Funs']:
        shutil.copyfile(raw/f'{m}.lean', dest/f'{m}.lean')
    for m in ['TypesExternal','FunsExternal']:
        s=(raw/f'{m}_Template.lean').read_text()
        # Insert only wrapper lines before the first declaration doc comment.
        i=s.index('/-- ')
        (dest/f'{m}.lean').write_text(s[:i]+f'namespace {ns}\n'+s[i:]+f'\nend {ns}\n')
    # Minimal precursor retains the exact raw Pubkey declaration and constructor.
    chunks=[]
    for m,name in [('TypesExternal','solana_pubkey.Pubkey'),('FunsExternal','solana_pubkey.Pubkey.new_from_array')]:
        s=(raw/f'{m}_Template.lean').read_text()
        blocks=re.split(r'(?=/-- )',s)[1:]
        block=next(b for b in blocks if re.search(r'axiom '+re.escape(name)+r'(?:\s|$)',b))
        chunks.append(block)
    (d/'src'/f'{ns}Probe.lean').write_text('module\npublic import Aeneas\n@[expose] public section\nopen Aeneas Aeneas.Std Result ControlFlow Error\n'+f'namespace {ns}\n'+''.join(chunks)+f'\n#check solana_pubkey.Pubkey\n#check solana_pubkey.Pubkey.new_from_array\nend {ns}\n')
(d/'src/JointProbe.lean').write_text('''module
public import AspisX1Probe
public import AspisX2Probe
open Lean Elab Command
set_option pp.fullNames true
#check AspisX1.solana_pubkey.Pubkey
#check AspisX2.solana_pubkey.Pubkey
#check AspisX1.solana_pubkey.Pubkey.new_from_array
#check AspisX2.solana_pubkey.Pubkey.new_from_array
run_cmd do
  let env ← getEnv
  for (pat, _, info) in Aeneas.Extract.rustTypes.ext.getState env do
    if pat == "solana_pubkey::Pubkey" then logInfo m!"TYPE-REG {pat} {info.extract}"
  for (pat, _, info) in Aeneas.Extract.rustFuns.ext.getState env do
    if pat == "solana_pubkey::{solana_pubkey::Pubkey}::new_from_array" then logInfo m!"FUN-REG {pat} {info.extract}"
''')
with (d/'inputs.sha256').open('w') as f:
    for p in sorted((d/'src').rglob('*.lean')):
        f.write(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p)+'\n')
