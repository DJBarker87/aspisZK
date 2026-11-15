"""Status: target not yet established. Exact line alignment against pinned base."""
import csv,difflib,hashlib,subprocess
from pathlib import Path
code=Path('/Users/dominic/ZK/.worktrees/r2i-returndata')
out=Path(__file__).resolve().parent.parent
base='f75314f33946a170d44430cc4575102a6a034b53'
status='Status: target not yet established'
def git(*args):return subprocess.check_output(['git','-C',str(code),*args])
paths=git('diff','--name-only',base,'HEAD').decode().splitlines()
changes=[];mapping=[];inputs=[]
for path in paths:
 raw=(code/path).read_bytes();new=raw.decode().splitlines()
 oldraw=subprocess.run(['git','-C',str(code),'show',base+':'+path],capture_output=True)
 old=oldraw.stdout.decode().splitlines() if oldraw.returncode==0 else []
 inputs.append([status,path,hashlib.sha256(raw).hexdigest()])
 for op,a,b,c,d in difflib.SequenceMatcher(None,old,new,autojunk=False).get_opcodes():
  if op=='equal':
   for i,j in zip(range(a,b),range(c,d)):mapping.append([status,path,i+1,j+1,'same line' if i==j else 'shifted identical line',old[i]])
  else:
   for i in range(a,b):
    changes.append([status,path,'removed/replacement',i+1,'',old[i]])
    mapping.append([status,path,i+1,'','removed/replacement',old[i]])
   for j in range(c,d):changes.append([status,path,'added/replacement','',j+1,new[j]])
for name,header,rows in [('source-inputs.tsv',['status','path','sha256'],inputs),('source-line-changes.tsv',['status','path','operation','base_line','round_line','text'],changes),('source-line-map.tsv',['status','path','base_line','round_line','classification','text'],mapping)]:
 with (out/name).open('w') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(header);w.writerows(rows)
print(status,len(paths),'paths',len(changes),'changed lines',len(mapping),'base lines')
