"""Use the PIN-5 grammar (ASPIS5F5, ...-fg5) and charge the fourth extra byte to row zero."""
import re
from model4 import profile4

def specialise(m, s):
    s = profile4.specialise(m, s)
    if m == 'Cost3.ByteReplay':
        s = s.replace('0x35, 0x46, 0x47','0x35, 0x46, 0x35')
        s = s.replace('2595','2594').replace('2563','2562').replace('three fewer','four fewer').replace('three additional','four additional')
    return re.sub(r'\b2142\b','2143',s.replace('header.length = 73','header.length = 74')
                  .replace('ASPIS5FG','ASPIS5F5').replace('ASPIS5F4','ASPIS5F5')
                  .replace('v2-f5h-a2t-gaff-b21-q21-fg"', 'v2-f5h-a2t-gaff-b21-q21-fg5"')
                  .replace('v2-f5h-a2t-gaff-b21-q21-fg4"', 'v2-f5h-a2t-gaff-b21-q21-fg5"'))

WIRE = set('P5.Grammar P9.Wire Cost2.Decode Cost3.ByteReplay Cost3.ByteExtractor Priv.P12.Wire Priv.P12.Layout Priv.P16.Binding Priv.P16.SimCore Priv.P16.SimSound fwd8.TraceFromClean Transfer Transfer3'.split())
