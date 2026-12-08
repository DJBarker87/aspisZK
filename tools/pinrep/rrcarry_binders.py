import re,sys
f,thm=sys.argv[1],sys.argv[2]
t=open(f).read()
i=t.index('theorem '+thm+' ')
j=t.index(':=',i)
hdr=t[i:j]
# strip comments
hdr=re.sub(r'--[^\n]*','',hdr)
# top-level binder groups: scan until depth-0 ':' after binders
k=hdr.index(thm)+len(thm)
depth=0;groups=[];cur='';n=len(hdr);p=k
out=[]
while p<n:
    c=hdr[p]
    if c in '({[':
        if depth==0: start=p
        depth+=1
    elif c in ')}]':
        depth-=1
        if depth==0: out.append(hdr[start+1:p])
    elif c==':' and depth==0 and hdr[p+1]!='=':
        break
    p+=1
res=[]
for g in out:
    m=re.match(r'\s*([^:]+?)\s*:\s*(.*)',g,re.S)
    names=m.group(1).split(); ty=' '.join(m.group(2).split())
    for nm in names: res.append((nm,ty))
for nm,ty in res: print(nm,'\t',ty[:110])
print(len(res),file=sys.stderr)
