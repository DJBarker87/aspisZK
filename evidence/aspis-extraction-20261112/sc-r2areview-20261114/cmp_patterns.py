import re,sys
d=sys.argv[1]
def block(t,name):
    i=t.index(name); j=t.index('\n];',i); return t[i:j]
def pats(t,consts={}):
    out=[]
    for m in re.finditer(r'kinds: (.*?), columns: (.*?), offsets: (.*?) \}',t):
        row=[]
        for g in m.groups():
            g=g.strip()
            if g in consts: row.append(consts[g])
            else:
                row.append(eval(g))
        out.append(row)
    return out
old=open(d+'/old_consts.rs').read(); new=open(d+'/new_consts.rs').read(); lit=open(d+'/lit_test.rs').read()
consts={}
for m in re.finditer(r'const (PATTERN_\w+): \[(u8|u32); 16\] = \[(\d+); 16\];',new):
    consts[m.group(1)]=[int(m.group(3))]*16
print(consts)
o=pats(block(old,'COPY_PATTERNS'));n=pats(block(new,'COPY_PATTERNS'),consts);l=pats(lit)
print(len(o),len(n),len(l),o==n,o==l)
print(all(len(x)==16 for r in n for x in r))
# rest of file identical?
strip=lambda t:t.replace(block(t,'COPY_PATTERNS'),'')
a=strip(old);b=strip(new)
print(b.startswith(a.rstrip()) or None, len(a),len(b))
import difflib
for x in difflib.unified_diff(a.splitlines(),b.splitlines(),lineterm='',n=0): print(x[:150])
