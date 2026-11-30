"""Install the permanent bounded read certificate emitter in the Rust generator."""
from pathlib import Path
p=Path(__file__).resolve().parents[1]/'gen/src/main.rs'
s=p.read_text()
assert 'fn emit_read_certificates' not in s
s=s.replace('fn main(){',r'''
// Pure structural read certificates: no arithmetic on the stored cell values.
fn emit_read_certificates(out:&Path, cols:&[Vec<M31>], links:&[serde_json::Value], files:&mut Vec<serde_json::Value>){
    use std::collections::BTreeSet;
    let mut reads=BTreeSet::new();let mut additions=BTreeSet::new();
    for l in links {for side in ["producer_reads","consumer_reads"]{for r in l[side].as_array().unwrap(){
        if r["kind"]==1 {
            reads.insert((r["column"].as_u64().unwrap() as usize,r["row"].as_u64().unwrap() as usize));
            if r["offset"].as_u64().unwrap()!=0 {
                additions.insert((r["cell"].as_u64().unwrap(),r["offset"].as_u64().unwrap(),r["value"].as_u64().unwrap(),r["quotient"].as_u64().unwrap()));
            }
        }
    }}}
    for group in 0..4 {
        let mut s=String::from("import SatReadbackCore\nimport SatPaymentData\n\nnamespace PTOP.Satisfier.ReadCells\nopen PTOP.Satisfier.Readback PTOP.Satisfier.Payment\nset_option maxRecDepth 4096\nset_option maxHeartbeats 800000\n\n");
        for c in group*4..group*4+4 {
            for b in 0..32 {
                if b>0 {writeln!(s,"def tail{c}_{b} : List Nat := {}",natlist(&cols[c][b*32..].iter().map(|x|x.0).collect::<Vec<_>>())).unwrap();}
                writeln!(s,"def block{c}_{b} : List Nat := {}",natlist(&cols[c][b*32..b*32+32].iter().map(|x|x.0).collect::<Vec<_>>())).unwrap();
                writeln!(s,"theorem block{c}_{b}_length : block{c}_{b}.length = 32 := by decide").unwrap();
            }
            writeln!(s,"def tail{c}_32 : List Nat := []").unwrap();
            for b in 0..32 {
                let lhs=if b==0{format!("column{c}")}else{format!("tail{c}_{b}")};
                writeln!(s,"-- Only 32 list constructors reduce; stored numerals are atoms.\ntheorem split{c}_{b} : {lhs} = block{c}_{b} ++ tail{c}_{} := rfl",b+1).unwrap();
                writeln!(s,"theorem skip{c}_{b} (n : Nat) : {lhs}.getD (32+n) 0 = tail{c}_{}.getD n 0 :=\n  skip_block _ _ _ split{c}_{b} block{c}_{b}_length n 0",b+1).unwrap();
            }
            for &(_,r) in reads.iter().filter(|&&(cc,_)|cc==c){
                let b=r/32;let k=r%32;let val=cols[c][r].0;
                writeln!(s,"theorem cell{c}_{r} : column{c}.getD {r} 0 = {val} := by").unwrap();
                if b>0 {
                    s.push_str("  calc\n");
                    for j in 0..b {
                        let lhs=if j==0{format!("column{c}.getD {r} 0")}else{"_".to_owned()};
                        writeln!(s,"    {lhs} = tail{c}_{}.getD {} 0 := skip{c}_{j} {}",j+1,r-(j+1)*32,r-(j+1)*32).unwrap();
                    }
                    write!(s,"    _ = {val} := ").unwrap();
                }else{s.push_str("  exact ");}
                for _ in 0..k{s.push_str("read_succ _ _ _ _ _ (");}
                s.push_str("read_zero _ _ _");for _ in 0..k{s.push(')');}s.push('\n');
            }
        }
        s.push_str("\nend PTOP.Satisfier.ReadCells\n");
        put(out,&format!("SatReadCells{group}.lean"),s.as_bytes(),files);
    }
    let mut s=String::from("import SatReadbackCore\n\nnamespace PTOP.Satisfier.OffsetCertificate\nopen PTOP.Satisfier.Readback\nset_option maxHeartbeats 800000\n\n");
    for (i,&(a,b,c,q)) in additions.iter().enumerate(){
        let d=q*u64::from(aspis_core::field::P);
        writeln!(s,"theorem offset{i} : {a}+{b} = {c}+{d} := by\n  apply balance_correct\n  have h0 := balance_zero").unwrap();
        let mut vals=[0u64;4];let mut carry=0i64;
        for bit in (0..32).rev(){
            let bits=[(a>>bit)&1,(b>>bit)&1,(c>>bit)&1,(d>>bit)&1];
            let next=2*carry+bits[0] as i64+bits[1] as i64-bits[2] as i64-bits[3] as i64;
            let step=32-bit;
            writeln!(s,"  have h{step} : Balance {} {} {} {} ({next}) :=\n    balance_step {} {} {} {} {} {} {} {} ({carry}) ({next}) h{} (by decide)",
                2*vals[0]+bits[0],2*vals[1]+bits[1],2*vals[2]+bits[2],2*vals[3]+bits[3],
                vals[0],vals[1],vals[2],vals[3],bits[0],bits[1],bits[2],bits[3],step-1).unwrap();
            for j in 0..4{vals[j]=2*vals[j]+bits[j];}carry=next;
        }
        assert_eq!(carry,0);s.push_str("  exact h32\n");
    }
    s.push_str("\nend PTOP.Satisfier.OffsetCertificate\n");
    put(out,"SatOffsetData.lean",s.as_bytes(),files);
}
fn main(){''')
s=s.replace('put(out,"copy-tuples.json",','emit_read_certificates(out,&f.compiled.semantic_c1.c1,&links,&mut files);\n    put(out,"copy-tuples.json",')
p.write_text(s)
