#!/usr/bin/env python3
"""Status: target not yet established. Ensure the real account-sensitive run
actually tracked the new call kind; missing its coverage cannot silently pass.
"""
import re,sys
from pathlib import Path
text=Path(sys.argv[1]).read_text();pattern=r'(?m)^  [^\n]*\tinvoke_for_return_data_v1\t[^\n]*$'
def seen(t):return re.findall(pattern,t)
plant=re.sub(pattern,'',text);assert not seen(plant)
real=seen(text);assert real,'combined CPI absent from actual account-sensitive call-site inventory'
print('Status: target not yet established');print('removed-call-inventory plant rejected; actual new-CPI inventory rows',len(real));print('gate (R2I-RAC coverage): pass')
