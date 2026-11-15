# Status: target not yet established. Source-derived allocation schedules, not proofs.
# Constants/type sizes target SBPF, checked against allocation-layout telemetry.
from pathlib import Path
import csv,copy,sys
D=Path(sys.argv[1])
def L(n,a=1):return [(n,a)]
def entry(n):return L(48*n,8)+(L(32,8)+L(40,8))*n
# Both the initial SDK instruction and invoke's clone allocate metas/data.
def ix(n,b):return L(34*n)+L(b)+L(34*n)+L(b)
def pda():return ix(2,12)+ix(1,12)+ix(1,36) # topup, allocate, assign
# WithSeed constructors also copy the seed into a String, before bincode serialization.
def seeded_ix(n,b,s=32):return L(34*n)+L(s)+L(b)+L(34*n)+L(b)
def marker():return ix(2,12)+seeded_ix(2,116)+seeded_ix(2,108)+L(208)
def used(ls):
 u=0
 for n,a in ls:u=(u+n+a-1)//a*a
 return u
v=entry(7)+sum((L(n) for n in [55815+688,384,192,768,256,320,1768]),[])
v+=sum((L(n,8) for n in [304,176,720,752,680,1576,1792]),[])
v+=L(7015+16*426+29*32)+sum((L(8*2**i) for i in range(9)),[])
v+=L(3*29*16,4)+L(80*16,4)+L(103*16,4)+L(256)+L(588,4)
v+=L(22*4,4)+L(22*5*4,4)*4
v+=L(22*6*16,4)+L(22*4*16,4)+L(22*16,4)+L(26*16*8,8)+L(26*4*16,4)+L(2116,4)
init=entry(14)+L(200,4)+L(304,8)+L(384)+L(8*8,8)+(L(720,8)+L(768))*8
for n in [384]+[768]*8:init+=pda()+L(n)
init+=pda()+L(33)+L(68)+L(68)+L(33)+L(165)
check=entry(12)+L(304,8)+L(8*720,8)+pda()+L(192)
deposit=entry(11)+L(304,8)+L(18*4,4)+L(720,8)*2+L(768)+L(10)+L(136)+pda()+L(8256)+L(136)+L(10)+L(165)*2
terminal=entry(18)+L(312,8)+L(304,8)+L(176,8)+L(720,8)+L(10)+L(136)+marker()+L(320)+L(7*34)+L(7*34)+L(320)+L(792)+L(784,8)+L(1576,8)+L(1792,8)+L(720,8)+L(768)+L(792)+L(136)+L(10)+L(165)*2
bounds={'verifier-settlement':(v,262144),'verifier-close':(entry(2),262144),'pool-initialize':(init,32768),'pool-checkpoint':(check,32768),'pool-deposit':(deposit,32768),'pool-settlement':(terminal,32768)}
rows=list(csv.DictReader((D/'trace-layouts.tsv').open(),delimiter='\t'))
def actual(case,program):return [(int(r['size']),int(r['alignment'])) for r in rows if r['case']==case and r['program']==program]
# First fire on a planted extra byte in one expected layout, then compare the real schedule.
real=actual('native-transfer-000','8EEVxFAXz9BSg5LKaBxRfTbSK5xZyFrshLfKQRASvvNC')
planted=copy.deepcopy(v);planted[-1]=(planted[-1][0]+1,planted[-1][1]);assert planted!=real
assert v==real,(v,real)
assert init==actual('hb-initialize-all10-partial','4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1')
assert deposit==actual('hb-deposit-rollover-prefunded1','4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1')
assert terminal==actual('withdrawal-N255-seed60-full-marker-one-lamport','37hdATMkskKX1hiCWhz4nnzkD7GauYwX8EQwcpUDb3Zt')
assert check==actual('r2f-checkpoint-prefunded-1','4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1')
print('Status: target not yet established. Planted +1-byte layout mismatch detected before real comparisons. Verifier and all four Pool handler schedules exactly match trace layouts.')
with (D/'bounds.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','handler','allocations','sum_layout_bytes','alignment_loss','bound','limit','nominal_headroom','usable_headroom_excluding_cursor_word'])
 for name,(ls,limit) in bounds.items():
  n=used(ls);w.writerow(['Status: target not yet established',name,len(ls),sum(n for n,a in ls),n-sum(n for n,a in ls),n,limit,limit-n,limit-n-8]);print(name,n,'headroom',limit-n)
with (D/'bound-layouts.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','handler','ordinal','size','alignment','cumulative'])
 for name,(ls,limit) in bounds.items():
  for i,(n,a) in enumerate(ls,1):w.writerow(['Status: target not yet established',name,i,n,a,used(ls[:i])])
