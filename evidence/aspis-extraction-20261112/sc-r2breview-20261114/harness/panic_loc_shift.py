# For every hunk of 2c4e41d232e..8ba85f1946b in non-appended code, list index/unwrap/expect token positions (line,col)
# present in the old text but not at the same position in the new text, and vice versa. A panic site's file:line:col is in the ELF.
import subprocess,re,sys
R='/Users/dominic/ZK'
files=subprocess.check_output(['git','-C',R,'diff','--name-only','2c4e41d232e','8ba85f1946b']).decode().split()
def sites(text,lo,hi):
    out=[]
    for ln,line in enumerate(text.splitlines(),1):
        if not(lo<=ln<=hi): continue
        c=re.sub(r'//.*','',line)
        for m in re.finditer(r'\.unwrap\(|\.expect\(|\w\[|\]\[|\)\[',c):
            out.append((ln,m.start()+1,m.group(0).strip()))
    return out
for f in files:
    old=subprocess.check_output(['git','-C',R,'show','2c4e41d232e:'+f]).decode()
    new=subprocess.check_output(['git','-C',R,'show','8ba85f1946b:'+f]).decode()
    d=subprocess.check_output(['git','-C',R,'diff','-U0','2c4e41d232e','8ba85f1946b','--',f]).decode()
    for h in re.finditer(r'^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@',d,re.M):
        os_,oc,ns,nc=int(h[1]),int(h[2] or 1),int(h[3]),int(h[4] or 1)
        if oc==0 and nc>20: continue  # appended test/helper block
        so=sites(old,os_,os_+oc-1); sn=sites(new,ns,ns+nc-1)
        gone=[s for s in so if s not in sn]; came=[s for s in sn if s not in so]
        if gone or came: print(f"{f} old@{os_}+{oc} new@{ns}+{nc}\n   moved/removed (old): {gone}\n   moved/added (new): {came}")
