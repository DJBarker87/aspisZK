"""Pack common-selector constraints before multiplication; contract copy dots."""
from pathlib import Path
import sys
p=Path('crates/aspis-statement/src/pool_v1/point_terminal.rs');s=p.read_text()
i=s.index('    #[cfg(not(feature = "pool-v1-pair-forest-semantic-factor-audit"))]\n    let path =')
j=s.index('\n}',i)
s=s[:i]+'''    path_packed(packed,path_selector,openings);
'''+s[j:]
i=s.index('    #[cfg(not(feature = "pool-v1-pair-forest-semantic-factor-audit"))]\n    let occupancy =')
j=s.index('\n}',i)
s=s[:i]+'''    occupancy_packed(packed,input_occupancy,output_occupancy,expected_output,&openings.z);
'''+s[j:]
s+='''
#[inline(never)]
fn path_packed(packed:&mut [QM31;24],selector:QM31,openings:&StateOnlyPoseidonOpenings) {
    let bit= openings.z[0];
    let right=selector.mul(bit);
    let left=selector.sub(right);
    add_preweighted(packed,32,&[right.mul(bit.sub(QM31::ONE))]);
    let l:[QM31;8]=core::array::from_fn(|i|openings.succ_z[i].sub(openings.z[1+i]));
    let r:[QM31;8]=core::array::from_fn(|i|openings.succ_z[RATE+i].sub(openings.z[1+i]));
    add_preweighted_shared_selector(packed,33,&l,left);
    add_preweighted_shared_selector(packed,41,&r,right);
}
#[inline(never)]
fn occupancy_packed(packed:&mut [QM31;24],input:QM31,output:QM31,expected:M31,z:&[QM31;16]) {
    let occupied=z[0];let inverse=z[1];let both=input.add(output);
    let selected=both.mul(occupied);let empty=both.sub(selected);
    add_preweighted(packed,0,&[
        selected.mul(occupied.sub(QM31::ONE)),
        both.mul(z[9].mul(inverse).sub(occupied)),
    ]);
    let values:[QM31;9]=core::array::from_fn(|i|if i==0 {inverse}else{z[1+i]});
    add_preweighted_shared_selector(packed,2,&values,empty);
    add_preweighted(packed,11,&[input.mul(z[10].mul(QM31::ONE.sub(occupied))).add(output.mul(occupied.sub(lift_m31(expected))))]);
}
#[cfg(not(target_os="solana"))]
pub fn opening2_algebra_check() {
    let mut state=1u64;
    for case in 0..2048 {
        let mut next=||{state^=state<<13;state^=state>>7;state^=state<<17;M31((state%2147483647) as u32)};
        let mut e=||QM31::from_limbs(core::array::from_fn(|_|next().0)).unwrap();
        let openings=StateOnlyPoseidonOpenings{z:core::array::from_fn(|_|e()),succ_z:core::array::from_fn(|_|e()),xor12_z:core::array::from_fn(|_|e())};
        let selector=e();let input=e();let output=e();let expected=M31((case%2) as u32);
        let mut old=[QM31::ZERO;24];let mut new=old;
        add_preweighted(&mut old,32,&path_lanes_factored(selector,&openings));
        path_packed(&mut new,selector,&openings);
        assert_eq!(new,old,"path {case}");
        add_preweighted(&mut old,0,&occupancy_lanes_factored(input,output,expected,&openings.z));
        occupancy_packed(&mut new,input,output,expected,&openings.z);
        assert_eq!(new,old,"occupancy {case}");
    }
}
'''
p.write_text(s)

p=Path('crates/aspis-statement/src/pool_v1/point_copy.rs');s=p.read_text()
old='''        let mut coordinate = COPY_PATTERN_GROUP_OFFSETS[group];
        while coordinate < COPY_PATTERN_GROUP_OFFSETS[group + 1] {
            let pattern = usize::from(COPY_PATTERN_COORDINATE_PATTERNS[coordinate]);
            values[group] = values[group].add(patterns[pattern].mul(pattern_selectors[coordinate]));
            coordinate += 1;
        }'''
new='''        let mut coordinate = COPY_PATTERN_GROUP_OFFSETS[group];
        let mut dot=DenseDot::new();
        while coordinate < COPY_PATTERN_GROUP_OFFSETS[group + 1] {
            let pattern = usize::from(COPY_PATTERN_COORDINATE_PATTERNS[coordinate]);
            dot.push(patterns[pattern],pattern_selectors[coordinate]);
            coordinate += 1;
        }
        values[group]=values[group].add(dot.finish());'''
assert old in s;s=s.replace(old,new)
if '--no-copy' not in sys.argv:p.write_text(s)

p=Path('crates/aspis-r1-cost-probe/src/weights.rs');s=p.read_text()
i=s.index('fn point_mask_weight(');j=s.index('\nimpl PointWeights',i)
part=s[i:j]
part=part.replace('let x2=x.square();','let px=aspis_statement::pool_v1::point_field::Prepared::new(x);\n        let x2=px.mul(x);')
part=part.replace('a[PERM[1]].mul(x)','px.mul(a[PERM[1]])').replace('a[PERM[3]].mul(x)','px.mul(a[PERM[3]])')
s=s[:i]+part+s[j:]
if '--no-weights' not in sys.argv:p.write_text(s)
