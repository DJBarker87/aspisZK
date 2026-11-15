
// ---- F1 stage S3 (TEST ONLY). Appended by bin/f1_trace_build.sh to this lane's COPY of
// crates/aspis-r1-cost-probe/src/one_tx.rs (W/f1/tree-4dce); not in the repository's source tree; no production
// line changed. It calls the private functions of the one-transaction verifier in the order of `verify_hooked`
// and `final_sumcheck_checks` and prints the same `<step>\t<value>` lines as pkg/F1/Trace.lean.
// Run: F1_TRACE_LIST=<list of .f1vx> F1_TRACE_OUT=<dir> cargo test --release -p aspis-r1-cost-probe
//      --features aspis --lib f1_trace -- --nocapture
#[cfg(test)]
mod f1_trace {
    // the verifier crate is no_std; the test module brings std in itself
    extern crate std;
    use std::prelude::v1::*;
    use std::{format, vec};
    use super::*;
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
    use aspis_statement::pool_v1::pair_terminal::PoolV1PairVerifiedAfterstateV1;
    use aspis_statement::pool_v1::pair_tree_profile::{PoolV1PairLatePublicStatementV1, PoolV1PairLiveSnapshotV1};
    use aspis_statement::pool_v1::payment_relation::{PoolV1PrivateTransferPublicV1, PoolV1WithdrawalPublicV1};
    use sha2::{Digest as _, Sha256};

    #[derive(Clone, Copy)]
    struct Sha;
    impl aspis_core::Digest32 for Sha {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
            let mut d = Sha256::new();
            for p in parts {
                d.update(p);
            }
            d.finalize().into()
        }
    }
    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }
    fn eh(x: E) -> String {
        hex(&x.to_le_bytes())
    }
    fn ks(x: K) -> String {
        format!("{},{},{},{}", x.c0.a.0, x.c0.b.0, x.c1.a.0, x.c1.b.0)
    }
    fn kl(xs: &[K]) -> String {
        xs.iter().map(|x| ks(*x)).collect::<Vec<_>>().join(" ")
    }
    fn el(xs: &[E]) -> String {
        xs.iter().map(|x| eh(*x)).collect::<Vec<_>>().join(" ")
    }
    fn res<T>(r: &Result<T, Error>) -> String {
        match r {
            Ok(_) => "Ok".into(),
            Err(e) => format!("Err({e:?})"),
        }
    }
    fn unit(r: &Result<(), Error>) -> String {
        format!("{r:?}")
    }

    struct Rd<'a> {
        b: &'a [u8],
        p: usize,
    }
    impl<'a> Rd<'a> {
        fn bytes(&mut self, n: usize) -> &'a [u8] {
            let s = &self.b[self.p..self.p + n];
            self.p += n;
            s
        }
        fn le(&mut self, n: usize) -> u64 {
            self.bytes(n).iter().enumerate().fold(0u64, |a, (i, &x)| a | (x as u64) << (8 * i))
        }
        fn k32(&mut self) -> [u8; 32] {
            self.bytes(32).try_into().unwrap()
        }
        fn m31(&mut self) -> M31 {
            M31(self.le(4) as u32)
        }
        fn digest(&mut self) -> [M31; 8] {
            core::array::from_fn(|_| self.m31())
        }
        fn frontier(&mut self) -> [[M31; 8]; 20] {
            core::array::from_fn(|_| self.digest())
        }
        fn late(&mut self) -> PoolV1PairLatePublicStatementV1 {
            let (pool, deployment_domain, sequence, next_pair_index) = (self.k32(), self.k32(), self.le(8), self.le(8));
            let (current_root, frontier) = (self.digest(), self.frontier());
            let live_snapshot = PoolV1PairLiveSnapshotV1 { pool, deployment_domain, sequence, next_pair_index, current_root, frontier };
            let (next_pair_index, next_root, next_frontier) = (self.le(8), self.digest(), self.frontier());
            PoolV1PairLatePublicStatementV1 { live_snapshot, candidate_afterstate: PoolV1PairVerifiedAfterstateV1 { next_pair_index, next_root, next_frontier } }
        }
    }

    fn lines(public: Public<'_>, proof: &[u8]) -> Vec<String> {
        let mut out = vec![];
        let hook = Hook::NONE;
        let r0 = parse_packed_shape(proof);
        out.push(format!("parse\t{}", unit(&r0)));
        if r0.is_err() { return out; }
        let r1 = canonical_scan(proof);
        out.push(format!("canonical\t{}", unit(&r1)));
        if r1.is_err() { return out; }
        let mut g = [E::ZERO; 29];
        let r2 = prepare_packed(public, proof, Sha, hook, &mut g);
        let p = match r2 { Ok(p) => p, Err(_) => { out.push(format!("prepare\t{}", res(&r2))); return out; } };
        out.push(format!("prepared.variant\t{:?}", p.variant));
        out.push(format!("prepared.roots\t{}", p.roots.iter().map(|r| hex(r)).collect::<Vec<_>>().join(" ")));
        out.push(format!("prepared.gamma\t{}", eh(p.gamma)));
        out.push(format!("prepared.kappa\t{}", eh(p.kappa)));
        out.push(format!("prepared.alpha\t{}", el(&p.alpha)));
        out.push(format!("prepared.rho\t{}", ks(p.rho)));
        out.push(format!("prepared.queries\t{}", p.queries.iter().map(|q| q.to_string()).collect::<Vec<_>>().join(",")));
        out.push(format!("prepared.semantic_alpha\t{}", kl(&p.semantic_alpha)));
        out.push(format!("prepared.z\t{}", p.z.iter().map(|pt| format!("{};{}", ks(pt.x), ks(pt.y))).collect::<Vec<_>>().join(" ")));
        out.push(format!("prepared.claim\t{}", eh(p.claim)));
        out.push(format!("prepared.state\t{}", hex(&p.state)));
        out.push(format!("g\t{}", el(&g)));
        let r3 = QueryGeometry::for_range(&p.queries, 0, QUERIES);
        let geo = match r3 { Ok(g) => g, Err(_) => { out.push(format!("geometry\t{}", res(&r3))); return out; } };
        out.push(format!("geometry.start\t{}", geo.start));
        out.push(format!("geometry.inverses\t{}", geo.inverses.iter().map(|a| a.iter().map(|m| m.0.to_string()).collect::<Vec<_>>().join(",")).collect::<Vec<_>>().join(" ")));
        out.push(format!("geometry.line_z\t{}", geo.line_z.iter().map(|m| m.0.to_string()).collect::<Vec<_>>().join(",")));
        let openings = &proof[compact::OFF_OPENINGS..compact::OFF_NODES];
        let r4 = fold_sums(openings, &p.queries, p.rho, &p.alpha, &g, &geo, hook);
        let sums = match r4 { Ok(s) => s, Err(_) => { out.push(format!("fold_sums\t{}", res(&r4))); return out; } };
        out.push(format!("fold_sums.lhs1\t{}", eh(sums.lhs1)));
        out.push(format!("fold_sums.rhs1\t{}", eh(sums.rhs1)));
        out.push(format!("fold_sums.rhs2\t{}", eh(sums.rhs2)));
        let r5 = relation_view(proof);
        let v = match r5 { Ok(v) => v, Err(_) => { out.push(format!("relation_view\t{}", res(&r5))); return out; } };
        out.push(format!("view.round0\t{}", hex(v.round0)));
        out.push(format!("view.round1\t{}", hex(v.round1)));
        out.push(format!("view.final_message\t{}", hex(v.final_message)));
        let r6 = finish_relation_round(v.round0, p.alpha[0], p.claim, 0);
        let c1 = match r6 { Ok(c) => c, Err(_) => { out.push(format!("relation.round0\t{}", res(&r6))); return out; } };
        out.push(format!("relation.round0\t{}", eh(c1)));
        let r7 = finish_relation_round(v.round1, p.alpha[1], c1, 1);
        let claim = match r7 { Ok(c) => c, Err(_) => { out.push(format!("relation.round1\t{}", res(&r7))); return out; } };
        out.push(format!("relation.round1\t{}", eh(claim)));
        let cert = &proof[format::OFF_CERTIFICATE..];
        let mut t = Transcript::resume(Sha, p.state);
        let cb = claims_bytes(claim, sums.rhs2);
        let lambda = t.scalar_k(ROW_CLAIMS, &cb);
        out.push(format!("final.claims_bytes\t{}", hex(&cb)));
        out.push(format!("final.lambda\t{}", ks(lambda)));
        let start = claim.add(sums.rhs2.mul_qm31(lambda));
        out.push(format!("final.start\t{}", eh(start)));
        let rr = final_rounds(&mut t, cert, start);
        let (current, r) = match rr { Ok(x) => x, Err(_) => { out.push(format!("final.rounds\t{}", res(&rr))); return out; } };
        out.push(format!("final.current\t{}", eh(current)));
        out.push(format!("final.r\t{}", kl(&r)));
        let (eq, digits) = equality_tables(&r);
        out.push(format!("final.eq\t{}", kl(&eq)));
        out.push(format!("final.digits\t{}", digits.iter().map(|a| kl(a)).collect::<Vec<_>>().join(" | ")));
        let r8 = final_message_at(v.final_message, &eq);
        let f_at = match r8 { Ok(x) => x, Err(_) => { out.push(format!("final.f_at\t{}", res(&r8))); return out; } };
        out.push(format!("final.f_at\t{}", eh(f_at)));
        let r9 = Weights::new(p.variant, &p.semantic_alpha, &p.z);
        let weights = match r9 { Ok(w) => w, Err(_) => { out.push(format!("final.weights\t{}", res(&r9))); return out; } };
        let r10 = weights.mle_at(&p.alpha[..2], p.kappa, &eq, &digits);
        let w_at = match r10 { Ok(x) => x, Err(_) => { out.push(format!("final.w_at\t{}", res(&r10))); return out; } };
        out.push(format!("final.w_at\t{}", eh(w_at)));
        #[cfg(feature = "final-pair-expansion")]
        let r11 = query_weight_mle_pairs(&p, &geo, &r);
        #[cfg(not(feature = "final-pair-expansion"))]
        let r11 = query_weight_mle(&p, &geo, &r);
        let q_at = match r11 { Ok(x) => x, Err(_) => { out.push(format!("final.q_at\t{}", res(&r11))); return out; } };
        let combined = w_at.add(E::from_qm31(q_at.mul(lambda)));
        let lhs = f_at.mul(combined);
        out.push(format!("final.q_at\t{}", ks(q_at)));
        out.push(format!("final.combined\t{}", eh(combined)));
        out.push(format!("final.f_at_combined\t{}", eh(lhs)));
        out.push(format!("final.check\t{}", if lhs != current { "Err(Relation)" } else { "Ok(())" }));
        if lhs != current { return out; }
        let rf = final_sumcheck_checks(&p, v.final_message, claim, sums.rhs2, &geo, cert, Sha, hook);
        out.push(format!("final_sumcheck_checks\t{}", unit(&rf)));
        let k0 = merged_keys(&p.queries, false);
        let k1 = merged_keys(&p.queries, true);
        out.push(format!("merkle.keys\t{}", k0.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(",")));
        out.push(format!("merkle.keys_folded\t{}", k1.iter().map(|k| k.to_string()).collect::<Vec<_>>().join(",")));
        let folded: [u8; 32] = proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap();
        let m0 = merged_tree(proof, &k0, &p.roots[0], 0, Sha);
        let m1 = merged_tree(proof, &k0, &p.roots[1], 1, Sha);
        let m2 = merged_tree(proof, &k1, &folded, 2, Sha);
        out.push(format!("merkle.folded_root\t{}", hex(&folded)));
        out.push(format!("merkle.tree0\t{}", unit(&m0)));
        out.push(format!("merkle.tree1\t{}", unit(&m1)));
        out.push(format!("merkle.tree2\t{}", unit(&m2)));
        let rv = verify_unobserved(public, proof, Sha);
        out.push(format!("verify_unobserved\t{}", unit(&rv)));
        out
    }

    #[test]
    fn f1_trace() {
        let (Ok(list), Ok(dir)) = (std::env::var("F1_TRACE_LIST"), std::env::var("F1_TRACE_OUT")) else { return };
        for path in std::fs::read_to_string(list).unwrap().lines().filter(|l| !l.is_empty()) {
            let blob = std::fs::read(path).unwrap();
            let mut rd = Rd { b: &blob, p: 0 };
            assert_eq!(rd.bytes(4), b"F1VX");
            assert_eq!(rd.le(4), 1);
            let tag = rd.le(1);
            let (pool, deployment_domain, anchor_sequence) = (rd.k32(), rd.k32(), rd.le(8));
            let (anchor_root, nullifier, asset_id) = (rd.digest(), rd.digest(), rd.m31());
            let (transfer, withdrawal, late);
            let public = if tag == 0 {
                let (recipient_commitment, change_commitment) = (rd.digest(), rd.digest());
                transfer = PoolV1PrivateTransferPublicV1 { pool, deployment_domain, anchor_sequence, anchor_root, nullifier, asset_id, recipient_commitment, change_commitment };
                late = rd.late();
                Public::Transfer(&transfer, &late)
            } else {
                let amount = rd.le(4) as u32;
                let destination_token_account = rd.k32();
                let change_commitment = rd.digest();
                withdrawal = PoolV1WithdrawalPublicV1 { pool, deployment_domain, anchor_sequence, anchor_root, nullifier, asset_id, amount, destination_token_account, change_commitment };
                late = rd.late();
                Public::Withdrawal(&withdrawal, &late)
            };
            let n = rd.le(4) as usize;
            let proof = rd.bytes(n).to_vec();
            assert_eq!(rd.p, blob.len());
            let name = path.rsplit('/').next().unwrap();
            let text: String = lines(public, &proof).iter().map(|l| format!("{l}\n")).collect();
            std::fs::write(format!("{dir}/{name}.trace"), text).unwrap();
        }
    }
}
