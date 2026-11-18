#!/usr/bin/env python3
"""One final focused dependency replay, each target in its own capped scope."""
import hashlib, pathlib, subprocess, tempfile
ROOT = pathlib.Path(__file__).resolve().parents[4]
W = '/home/dombarker/project-offloads/future-version-20261111'
HOST = 'dombarker@100.108.41.90'
modules = ['RootParser','ChainDecoder','PrefixChain','AcceptedFrames','AcceptedDecoder',
           'UnmatchedQuery','ReplayCuts','SimulatorReads','CutOrigins','CandidateDecoder',
           'SelectedOwner','SimulatorExclusion','Obligation8']
revision = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
for suffix in modules:
    module = 'AspisRR98'+suffix
    rel = 'docs/research/future-version/lean/refine/'+module+'.lean'
    committed = subprocess.check_output(['git','show',revision+':'+rel])
    assert (ROOT/rel).read_bytes() == committed, rel
    with tempfile.NamedTemporaryFile() as source:
        source.write(committed); source.flush()
        subprocess.run(['scp',source.name,HOST+':'+W+'/p0/rr/src/'+module+'.lean.new'],check=True)
    command = ('W='+W+'; mv "$W/p0/rr/src/'+module+'.lean.new" "$W/p0/rr/src/'+module+'.lean"; '
      'if test -e "$W/p0/HOLD"; then echo HOLD; exit 75; fi; '
      'FV_CAP_G=8 bash "$W/fv_slot.sh" rr-r98-final-'+suffix.lower()+'-1 180 '
      'bash "$W/p0/rr/rr50-compile.sh" '+module+' '+revision)
    subprocess.run(['ssh','-o','BatchMode=yes',HOST,command],check=True)
    print(module,hashlib.sha256(committed).hexdigest(),flush=True)
