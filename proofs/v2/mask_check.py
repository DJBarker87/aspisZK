"""Extend the existing host review with an observation rank check."""
from pathlib import Path
s=Path("semantic_wide.rs").read_text()
i=s.index("    let mask =")
j=s.index("    let mut changed",i)
s=s[:i]+"""
    assert_eq!(result.mul(wide[11]).add(E::new(sem.extra[28],sem.extra[27])),sem.masked_terminal);
    let mut y1 = vec![0;c::LOGICAL_Y1];
    c::expand_values(&proof[c::OFF_Y1..c::OFF_INACTIVE],&mut y1).unwrap();
    let v=View { variant:Variant::S2, semantic:&logical, y1:&y1,
        inactive:E::from_le_bytes(&proof[c::OFF_INACTIVE..c::OFF_ROUND0]).unwrap(),
        round0:&proof[c::OFF_ROUND0..c::OFF_FOLDED_ROOT],
        folded_root:Some(proof[c::OFF_FOLDED_ROOT..c::OFF_ROUND1].try_into().unwrap()),
        round1:&proof[c::OFF_ROUND1..c::OFF_FINAL],
        final_message:&proof[c::OFF_FINAL..c::OFF_OPENINGS],query_bytes:&[]};
    let p=Prepared::new(&sem,&v,hash,&mut [E::ZERO;29]).unwrap();
    check_rank(&p,true);
    // Exercise both halves of each packed pair, including a carry over bit 31.
    for row in [14,15,24,25,26] {
        let mut frame=prefix.record(row).unwrap().to_vec();
        for limb in 0..8 {
            let start=5+4*limb;
            for x in [0u32,1,0x7fff_fffe,0x7fff_ffff,0x8000_0000,0xffff_ffff] {
                frame[start..start+4].copy_from_slice(&x.to_le_bytes());
                assert_eq!(r1_wire::parse_record(row,&frame).is_ok(),
                    x<0x7fff_ffff && (row<25 || limb<4 || x==0));
            }
            frame[start..start+4].fill(0);
        }
    }
    let mut at = 16+32+15*5+32+32;
"""+s[j:]
s=s.replace("v2-sem12","v2-shift2").replace("100_891","100_907")
Path("mask_check.rs").write_text(s+Path("mask_rank.rs").read_text())
# The prover uses four channels with a shared high-degree basis. In the
# reviewer recompute the actual four folded evaluation rows individually.
p=Path("mask_check.rs")
s=p.read_text()
i=s.index("            // The next four line values")
j=s.index("            add_pair(&mut m, row);",i)
p.write_text(s[:i]+"""            let index = FibreIndex::new(4*(u as usize/4)+s).unwrap();
            let actual = basis(line_node(index));
            let mut row=vec![E::ZERO;1024];
            for j in 0..256 {
                for t in 0..4 { row[4*j+t]=a[t].mul_m31(actual[j]); }
            }
"""+s[j:])
