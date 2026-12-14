"""Equivalent decoding and sampling on the split-mask verifier."""
from pathlib import Path
p=Path("crates/aspis-r1-cost-probe/src/r1_wire.rs")
s=p.read_text()
i=s.index("    for (value,",s.index("fn validate_record_fields("))
j=s.index("    Ok(())",i)
s=s[:i]+"""    // For 0 <= x < 2^31, x+1 sets bit 31 exactly at p. A carry
    // between packed limbs already implies a set sign bit in the input.
    for (value,b) in payload.chunks_exact(32).enumerate() {
        let read=|j:usize| u64::from_le_bytes(b[j..j+8].try_into().unwrap());
        let bad=|x:u64| (x | x.wrapping_add(0x100000001)) & 0x8000000080000000;
        let a=read(0);
        let b=read(8);
        let c=read(16);
        let d=read(24);
        let high=if row>=25 {c|d} else {bad(c)|bad(d)};
        if (bad(a)|bad(b)|high)!=0 {return Err(Error::NonCanonical{row,value});}
    }
"""+s[j:]
old="""        Ok(qm31_sample(
            &self.sample_block_validated(row, record.framed())?,
        ))"""
assert old in s
s=s.replace(old,"""        let block=self.sample_block_validated(row, record.framed())?;
        if (3..=14).contains(&row) {
            Ok(self.wide[(row-3) as usize].c0())
        } else {
            Ok(qm31_sample(&block))
        }""",1)
p.write_text(s)
