#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
import runpy,sys
from pathlib import Path
sys.argv=['run.py','helpers-only']
g=runpy.run_path(str(Path(__file__).with_name('run.py')))
D=g['D'];P=D/'plants';P.mkdir(exist_ok=True)
src=P/'InvalidElab.lean';src.write_text('module\ndef x20_invalid : Nat := x20_deliberately_missing\n')
g['lean']('elab-plant-native',src,P,str(D/'aeneas-objs')+':'+g['PK'],expect=1)
