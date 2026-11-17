// Held function body from93b6b28dcfd2, test-only differential reference.
fn prove_from_semantics_guard4_pin<H:Digest32,C:AttemptCheck>(public:Public<'_>,variant:Variant,hash:H,backend:Backend<H>,sem:BuiltSemantics<H>,salts:(&ReservedStateOnlyAttemptSecrets,StateOnlyHidingContext),check:&mut C)->Result<Vec<u8>,Error> {
    use crate::{compact,multiproof};
    // pv-aspis-rw: at `C = CheckTimesLog`, `check` receives the duration record of the P_R1 check below.
    // pv-r4c: `check` is the caller's way of running that check (`AttemptCheck`).
    #[cfg(not(feature="r1p-check"))]
    let _=check;
    // pv-rw-e: same statements in the same order; every iterator chain, closure,
    // fold and range loop moved into a counted-loop helper below. The locals that
    // own secrets (`folded_salts`, and the parameters `backend`/`salts`) stay in
    // this frame, so drop (zeroise) order is unchanged on every path.
    let _=public;
    if variant!=Variant::S2 { return Err(Error::Semantic); }
    let coefficients:Vec<Message<E>>=opening_coefficients(variant,&backend.messages);
    let z1=Point{x:E::from_qm31(sem.z[1].x),y:E::from_qm31(sem.z[1].y)};
    let y1=opening_claim_bytes(&coefficients,z1);
    let mut t=Transcript::new(hash,sem.transcript.state(),variant);
    let gamma=t.scalar(27,&y1,true);let gp=crate::weights::powers::<29>(gamma);
    let q:Vec<E>=opening_batch(&coefficients,&gp);
    let w=Weights::new(variant,&sem.alpha,&sem.z)?;
    let inactive=opening_inactive(&q,&w);
    let kappa=t.scalar(28,&inactive.to_le_bytes(),false);
    let weights=w.materialize(kappa)?;
    let c0=round(&q,&weights);let c0bytes=encoded_slice(&c0);
    let alpha0=t.scalar(29,&c0bytes,false);let q1=fold(&q,alpha0,false);let w1=fold(&weights,alpha0,true);
    let folded_word=backend.domain.evaluate(&q1,0).map_err(|_|Error::Allocation)?;
    let (reserved,context)=salts;
    let folded_salts=derive_private_salts(reserved,context,hash,0x72)?;
    let leaves=folded_leaves(hash,&folded_word,&folded_salts);
    let tree=some_or(multiproof::BinaryTree::new(hash,leaves),Error::Allocation)?;
    let root=tree.root();
    let c1=round(&q1,&w1);let c1bytes=encoded_slice(&c1);
    let mut payload=root.to_vec();payload.extend_from_slice(&c1bytes);
    let alpha1=t.scalar(30,&payload,false);
    let final_message=fold(&q1,alpha1,false);
    let fbytes=encoded_slice(&final_message);
    let queries=t.queries(31,&fbytes)?;let _rho=t.scalar_k(32,&[]); trace_guard(&w,&sem.alpha,&queries)?;
    #[cfg(feature="r1p-check")]
    public_check(variant,&R1PublicChallenges{
        alpha:sem.alpha,z:[[sem.z[0].x,sem.z[0].y],[sem.z[1].x,sem.z[1].y]],
        gamma,kappa,alpha0,alpha1,queries:queries.to_vec(),
    },sem.roots[0],check)?;
    publish_compact(&LogicalProof{
        variant,semantic:&sem.bytes,y1:&y1,inactive,c0bytes:&c0bytes,root,c1bytes:&c1bytes,fbytes:&fbytes,
        queries:&queries,c1:&backend.c1,c2:&backend.c2,folded_word:&folded_word,folded_salts:&folded_salts,tree:&tree,
    })
}
