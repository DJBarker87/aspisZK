#!/usr/bin/env python3
import os, sys
from emission_core import W, check, matching
m=sys.argv[1];same=matching(m,check(m))
if os.environ.get('ROOTSWITCH_EMISSION_ONEOFF')=='approved':
    assert m=='ProverAspis.Funs' and len(same)==1 and same[0]['exit']!=0
    log=(W/'receipts'/same[0]['run']/'output').read_text(errors='replace').lower()
    assert any(s in log for s in ['memory','killed','oom'])
else:assert not same,('unchanged emission-context retry forbidden',m)
