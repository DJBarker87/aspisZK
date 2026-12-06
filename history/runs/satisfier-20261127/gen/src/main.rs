//! Export the actual deterministic transfer compilation. No crate is patched.
//! The output is a candidate certificate; Rust execution is not a Lean proof.
use std::{fs, path::Path, fmt::Write};
use aspis_core::field::{M31, QM31};
use aspis_prover::r0_fixture;
use aspis_r1_cost_probe::{self as probe, transport::Variant};
use aspis_statement::pool_v1::{pair_forest_trace, pair_trace::{PoolV1PairTupleLimbV1,PoolV1PairTraceBankV1,PoolV1PairCopyWeightV1}};
use sha2::{Digest,Sha256};
use serde_json::json;

fn sha(bytes:&[u8])->String {format!("{:x}",Sha256::digest(bytes))}
fn put(dir:&Path,name:&str,bytes:&[u8],manifest:&mut Vec<serde_json::Value>) {
    fs::write(dir.join(name),bytes).unwrap();
    manifest.push(json!({"file":name,"bytes":bytes.len(),"sha256":sha(bytes)}));
}
fn natlist(v:&[u32])->String {
    let mut s=String::from("[");
    for (i,x) in v.iter().enumerate(){if i>0{s.push(',');}write!(s,"{x}").unwrap();}
    s.push(']');s
}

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
                s.push_str("  calc\n");
                for j in 0..b {
                    let lhs=if j==0{format!("column{c}.getD {r} 0")}else{"_".to_owned()};
                    writeln!(s,"    {lhs} = tail{c}_{}.getD {} 0 := skip{c}_{j} {}",j+1,r-(j+1)*32,r-(j+1)*32).unwrap();
                }
                let lhs=if b==0{format!("column{c}.getD {r} 0")}else{"_".to_owned()};
                writeln!(s,"    {lhs} = block{c}_{b}.getD {k} 0 := read_block _ _ _ split{c}_{b} block{c}_{b}_length {k} (by decide) 0").unwrap();
                write!(s,"    _ = {val} := ").unwrap();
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
fn main(){
    let args:Vec<_>=std::env::args().collect();
    if args.len()==3 && args[1]=="--check" {
        let root=Path::new(&args[2]);
        let m:serde_json::Value=serde_json::from_slice(&fs::read(root.join("EXPORT.json")).unwrap()).unwrap();
        for v in m["files"].as_array().unwrap(){
            let b=fs::read(root.join(v["file"].as_str().unwrap())).unwrap();
            assert_eq!(b.len() as u64,v["bytes"].as_u64().unwrap());
            assert_eq!(sha(&b),v["sha256"].as_str().unwrap());
        }
        println!("export manifest check passed");return;
    }
    assert!(args.len()==3 || args.len()==4,"usage: exporter OUT SOURCE_REV [--proof]");
    let out=Path::new(&args[1]);fs::create_dir_all(out).unwrap();
    let f=r0_fixture::prepare(false);
    let public=f.public().public_bytes().unwrap();
    assert_eq!(public.len()%4,0);assert_eq!(public[0],0);
    let mut files=Vec::new();
    put(out,"public.bin",&public,&mut files);
    let mut lean=String::from("import Mathlib.Data.List.Basic\n\nnamespace PTOP.Satisfier.Payment\n\n");
    // Short named chunks permit symbolic length composition in Lean.
    for (i,chunk) in public.chunks(32).enumerate(){
        writeln!(lean,"def publicChunk{i} : List Nat := {}",natlist(&chunk.iter().map(|&x|x as u32).collect::<Vec<_>>())).unwrap();
    }
    write!(lean,"\ndef publicNats : List Nat := ").unwrap();
    for i in 0..public.chunks(32).len(){if i>0{lean.push_str(" ++ ");}write!(lean,"publicChunk{i}").unwrap();}
    lean.push_str("\n\n");
    let mut cells=Vec::new();
    assert_eq!(f.compiled.semantic_c1.c1.len(),16);
    for (i,col) in f.compiled.semantic_c1.c1.iter().enumerate(){
        assert_eq!(col.len(),1024);
        for x in col{assert!(x.0<aspis_core::field::P);cells.extend(x.0.to_le_bytes());}
        writeln!(lean,"def column{i} : List Nat := {}",natlist(&col.iter().map(|x|x.0).collect::<Vec<_>>())).unwrap();
    }
    lean.push_str("\ndef columns : List (List Nat) := [");
    for i in 0..16{if i>0{lean.push(',');}write!(lean,"column{i}").unwrap();}lean.push_str("]\n");
    writeln!(lean,"def nextPairIndex : Nat := {}",f.compiled.public_statement.live_snapshot.next_pair_index).unwrap();
    lean.push_str("\nend PTOP.Satisfier.Payment\n");
    put(out,"compiled-c1.bin",&cells,&mut files);
    // Balanced row data is another representation of the same compiled cells.
    // Every future lookup is logarithmic; no 1024-entry list scan is needed.
    let mut tree=String::from("import SatRowTreeCore\n\nnamespace PTOP.Satisfier.TreePayment\nopen PTOP.Satisfier\n\n");
    writeln!(tree,"-- compiled-c1.bin SHA-256: {}",sha(&cells)).unwrap();
    for r in 0..1024{
        let row=(0..16).map(|l|f.compiled.semantic_c1.c1[l][r].0).collect::<Vec<_>>();
        writeln!(tree,"def row{r} : RowTree (List Nat) 0 := .leaf {}",natlist(&row)).unwrap();
    }
    for depth in 1..=10{
        for i in 0..(1024>>depth){
            if depth==1{
                writeln!(tree,"def node{depth}_{i} : RowTree (List Nat) {depth} := .node row{} row{}",2*i,2*i+1).unwrap();
            }else{
                writeln!(tree,"def node{depth}_{i} : RowTree (List Nat) {depth} := .node node{}_{} node{}_{}",depth-1,2*i,depth-1,2*i+1).unwrap();
            }
        }
    }
    tree.push_str("\ndef rows : RowTree (List Nat) 10 := node10_0\n\nend PTOP.Satisfier.TreePayment\n");
    put(out,"SatTreeData.lean",tree.as_bytes(),&mut files);

    put(out,"SatPaymentData.lean",lean.as_bytes(),&mut files);
    // Retain the semantic terminal's full public record, including the source
    // snapshot fields omitted by the byte serializer. No proof is regenerated.
    let sp=match f.public(){
        aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public::Transfer(p,t)=>{
            let src=t.live_snapshot;let dst=t.candidate_afterstate;
            json!({"variant":"PrivateTransfer","pool":p.pool,"deployment_domain":p.deployment_domain,
                "anchor":p.anchor_root.map(|x|x.0),"anchor_sequence":p.anchor_sequence,
                "nullifier":p.nullifier.map(|x|x.0),"asset_id":p.asset_id.0,
                "recipient":p.recipient_commitment.map(|x|x.0),"change":p.change_commitment.map(|x|x.0),
                "withdrawal_amount":null,"destination":null,
                "live_snapshot":{"pool":src.pool,"deployment_domain":src.deployment_domain,
                    "sequence":src.sequence,"next_pair_index":src.next_pair_index,
                    "current_root":src.current_root.map(|x|x.0),"frontier":src.frontier.map(|d|d.map(|x|x.0))},
                "candidate_afterstate":{"next_pair_index":dst.next_pair_index,
                    "next_root":dst.next_root.map(|x|x.0),"next_frontier":dst.next_frontier.map(|d|d.map(|x|x.0))}})
        },
        _=>panic!("the satisfier is the transfer fixture"),
    };
    put(out,"semantic-public.json",&serde_json::to_vec_pretty(&sp).unwrap(),&mut files);
    let registry=pair_forest_trace::build_pool_v1_pair_forest_copy_registry_v1().unwrap();
    let tuple=|t:aspis_statement::pool_v1::pair_trace::PoolV1PairCopyTupleV1| -> [u32;16] {
        t.limbs.map(|limb|match limb{
            PoolV1PairTupleLimbV1::Zero=>0,
            PoolV1PairTupleLimbV1::Cell{source,offset}=>{
                let v=match source.bank{
                    PoolV1PairTraceBankV1::Stable=>f.compiled.trace.stable.c1[source.cell.column as usize][source.cell.row as usize],
                    PoolV1PairTraceBankV1::Late=>f.compiled.trace.late[source.cell.column as usize][source.cell.row as usize],
                };v.add(offset).0
            }
        })
    };
    // Row-local merged-column reads, plus quotient witnesses for the one
    // modular addition in each nonzero tuple limb. These are inputs to the
    // forthcoming Lean readback checker, not trusted arithmetic premises.
    let tuple_reads=|t:aspis_statement::pool_v1::pair_trace::PoolV1PairCopyTupleV1| {
        t.limbs.map(|limb|match limb{
            PoolV1PairTupleLimbV1::Zero=>json!({"kind":0,"value":0}),
            PoolV1PairTupleLimbV1::Cell{source,offset}=>{
                assert_eq!(source.cell.row,t.row);
                let cell=f.compiled.semantic_c1.c1[source.cell.column as usize][t.row as usize].0;
                let sum=u64::from(cell)+u64::from(offset.0);
                json!({"kind":1,"column":source.cell.column,"row":t.row,
                    "source_bank":format!("{:?}",source.bank),"cell":cell,"offset":offset.0,
                    "value":sum%u64::from(aspis_core::field::P),
                    "quotient":sum/u64::from(aspis_core::field::P)})
            }
        })
    };
    let mut links=Vec::new();
    let mut tuple_lean=String::from("import SatTupleChecker\n\nnamespace PTOP.Satisfier.CopyCertificate.Payment\nopen PTOP.Satisfier.CopyCertificate\n\n");
    let mut cert_count=0usize;
    for l in registry{
        let p=tuple(l.producer);let c=tuple(l.consumer);
        let pr=tuple_reads(l.producer);let cr=tuple_reads(l.consumer);
        for i in 0..16 {
            assert_eq!(pr[i]["value"].as_u64().unwrap(),u64::from(p[i]));
            assert_eq!(cr[i]["value"].as_u64().unwrap(),u64::from(c[i]));
        }
        // This is exactly the selected source weight at transfer/index zero.
        let active=match l.weight {
            PoolV1PairCopyWeightV1::One|PoolV1PairCopyWeightV1::PrivateTransferOnly=>true,
            PoolV1PairCopyWeightV1::WithdrawalOnly=>false,
            PoolV1PairCopyWeightV1::AppendCurrentLeft{level}=>((f.compiled.public_statement.live_snapshot.next_pair_index>>level)&1)==0,
            PoolV1PairCopyWeightV1::AppendCurrentRight{level}=>((f.compiled.public_statement.live_snapshot.next_pair_index>>level)&1)!=0,
        };
        assert!(!active || p==c,"active tuple certificate failure at {}",l.id);
        writeln!(tuple_lean,"def entry{cert_count} : Entry := ⟨{active},{},{}⟩",natlist(&p),natlist(&c)).unwrap();
        writeln!(tuple_lean,"theorem entry{cert_count}_ok : entryCheck entry{cert_count} = true := {}",if active{"entry_equal _"}else{"entry_inactive _ _"}).unwrap();
        cert_count+=1;
        links.push(json!({"id":l.id,"active":active,"tag":l.tag.0,"weight":format!("{:?}",l.weight),
            "producer_row":l.producer.row,"consumer_row":l.consumer.row,
            "producer":p,"consumer":c,"producer_reads":pr,"consumer_reads":cr,"equal":p==c}));
    }
    emit_read_certificates(out,&f.compiled.semantic_c1.c1,&links,&mut files);
    put(out,"copy-tuples.json",&serde_json::to_vec_pretty(&links).unwrap(),&mut files);
    // Eight links per named block: the Lean checker never reduces a 136-link fold.
    for (block,chunk) in (0..cert_count).collect::<Vec<_>>().chunks(8).enumerate(){
        write!(tuple_lean,"\ndef block{block} : List Entry := [").unwrap();
        for (i,n) in chunk.iter().enumerate(){if i>0{tuple_lean.push(',');}write!(tuple_lean,"entry{n}").unwrap();}
        tuple_lean.push_str("]\n");
        writeln!(tuple_lean,"theorem block{block}_ok : check block{block} = true :=").unwrap();
        for n in chunk{write!(tuple_lean,"  check_cons _ _ entry{n}_ok (\n").unwrap();}
        tuple_lean.push_str("  check_nil");for _ in chunk{tuple_lean.push(')');}tuple_lean.push('\n');
    }
    let blocks=(cert_count+7)/8;
    tuple_lean.push_str("\ndef certificate : List Entry := ");
    for b in 0..blocks{if b>0{tuple_lean.push_str(" ++ ");}write!(tuple_lean,"block{b}").unwrap();}tuple_lean.push('\n');
    tuple_lean.push_str("theorem certificate_ok : check certificate = true := by\n  unfold certificate\n");
    // ++ is right-associative in Lean.
    for b in 0..blocks-1{writeln!(tuple_lean,"  apply check_append _ _ block{b}_ok").unwrap();}
    writeln!(tuple_lean,"  exact block{}_ok",blocks-1).unwrap();
    tuple_lean.push_str("\ntheorem certificate_correct : ∀ e ∈ certificate, e.active = false ∨ e.producer = e.consumer :=\n  check_correct certificate certificate_ok\n\n#print axioms certificate_correct\nend PTOP.Satisfier.CopyCertificate.Payment\n");
    put(out,"SatTupleData.lean",tuple_lean.as_bytes(),&mut files);
    let active=aspis_statement::pool_v1::pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
    let inactive:Vec<_>=(0..1024).filter(|&r|active[r/16]&(1<<(r%16))==0).collect();
    assert_eq!(inactive.len(),810);
    let order:Vec<_>=(0..1024).map(|i|Variant::S2.row(i)).collect();
    let nodes:Vec<_>=(0..28).collect();
    put(out,"public-static.json",&serde_json::to_vec_pretty(&json!({"variant":2,"active_masks":active.to_vec(),"inactive":inactive,"coefficient_to_row":order,"first":(0..56).collect::<Vec<_>>(),"nodes":nodes})).unwrap(),&mut files);
    // The optional full native attempt uses the public API and its actual core
    // checker. It never substitutes a synthetic challenge or disables a guard.
    if args.len()==4{
        assert_eq!(args[3],"--proof");
        let (proof,audit)=probe::prover::prove_masked_fixture(f.public(),&f.compiled,Variant::S2,aspis_prover::HOST_HASH,&[1;32]).expect("native fixture attempt");
        put(out,"proof.bin",&proof,&mut files);
        let mut sem=vec![0;probe::compact::LOGICAL_SEMANTIC];
        probe::compact::expand_semantic(&proof[probe::compact::OFF_SEMANTIC..probe::compact::OFF_Y1],&mut sem).unwrap();
        let v=probe::r1_semantic::verify(f.public(),&sem,aspis_core::digest::LegacyHashFn(aspis_prover::HOST_HASH)).unwrap();
        let qm=|x:QM31|{let mut b=[0;16];x.write_le_bytes(&mut b);b.to_vec()};
        let mut ch=Vec::new();
        for x in [v.challenges.lambda,v.challenges.chi,v.challenges.theta].into_iter().chain(v.challenges.zc).chain([v.challenges.mu,v.challenges.eta]).chain(v.alpha){ch.extend(qm(x));}
        for p in v.z{ch.extend(qm(p.x));ch.extend(qm(p.y));}
        let mut t=probe::transcript::Transcript::new(aspis_core::digest::LegacyHashFn(aspis_prover::HOST_HASH),v.transcript.state(),Variant::S2);
        let mut y1=vec![0;probe::compact::LOGICAL_Y1];probe::compact::expand_values(&proof[probe::compact::OFF_Y1..probe::compact::OFF_INACTIVE],&mut y1).unwrap();
        for (row,payload) in [(27,&y1[..]),(28,&proof[probe::compact::OFF_INACTIVE..probe::compact::OFF_ROUND0]),(29,&proof[probe::compact::OFF_ROUND0..probe::compact::OFF_FOLDED_ROOT]),(30,&proof[probe::compact::OFF_FOLDED_ROOT..probe::compact::OFF_FINAL])]{ch.extend(t.scalar(row,payload,row==27).to_le_bytes());}
        for q in t.queries(31,&proof[probe::compact::OFF_FINAL..probe::compact::OFF_OPENINGS]).unwrap(){ch.extend(q.to_le_bytes());}
        put(out,"issued-challenges.bin",&ch,&mut files);
        put(out,"native-audit.txt",format!("{audit:?}\n").as_bytes(),&mut files);
    }
    let manifest=json!({"format":"current S2 compact binary","fixture":"r0_fixture::prepare(false)","source_revision":args[2],"implementation_references":["3f7ef8d44b9","c88da9f6fbd"],"compiled_cells":16384,"public_bytes":public.len(),"copy_links":links.len(),"equal_copy_tuples":links.iter().filter(|v|v["equal"]==true).count(),"files":files});
    fs::write(out.join("EXPORT.json"),serde_json::to_vec_pretty(&manifest).unwrap()).unwrap();
    println!("exported transfer: {} public bytes, 16384 compiled cells, {} copy links",public.len(),links.len());
    let _=M31::ZERO;
}
