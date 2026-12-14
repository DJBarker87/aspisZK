from pathlib import Path
p=Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
s=p.read_text()
B=2**31
# z <= 4B-6. Maximum fold is at 3B-1.
assert max((z%B)+(z//B) for z in (B-1,2*B-1,3*B-1,4*B-6)) == B+1
m=(B-2)*(B+1)
assert 4*B+4*m < 2**64
assert 5*B+3*m < 2**64
assert (5*B+3*m)//B+B-1<=4*B
assert s.count('if i % 3 == 2 {')==1
s=s.replace('if i % 3 == 2 {','if i+1 < QUERIES && (i % 7 == 3 || i % 7 == 6) {')
i=s.index('    let mut t = 0;',s.index('fn base_fold('))
j=s.index('\n}',i)
s=s[:i]+'    for b in (0..416).step_by(32) {\n'+''.join(f'        acc[b+{k}] = (acc[b+{k}] & P64) + (acc[b+{k}] >> 31u32);\n' for k in range(32))+'    }'+s[j:]
p.write_text(s)
