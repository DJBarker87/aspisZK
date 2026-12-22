"""Generate a host-only builder check from the R3 synthetic transfer."""
from pathlib import Path
from hashlib import sha256
import sys

base = Path(__file__).resolve().parents[1]
root = Path(sys.argv[1]).resolve()
for listing in ['pin5/pin5-prover-sources.sha256', 'pin8/client.sha256']:
    for line in (base / listing).read_text().splitlines():
        digest, name = line.split()
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError(name)
fixture = (base / 'pin8/fixture.rs').read_text()
body = fixture[fixture.index('    use aspis_core'):fixture.index('    let (trace,stmt)')]
body = body.replace('let nk = [M31(17);10];', 'let mut nk = [M31(17);10]; nk[0] = M31(word);')
out = root / 'crates/aspis-statement/examples/builder13.rs'
with out.open('x') as f:
    f.write("""use aspis_core::field::P;
fn main() {
    for word in [0, P] {
""" + body + """
    let wd = WithdrawalPublic24 {
        pool:public.pool, deployment_domain:public.deployment_domain,
        anchor_sequence:1, anchor_root:public.anchor_root, nullifier:public.nullifier,
        asset_id, amount:600, destination_token_account:[136;32],
        change_commitment:public.change_commitment, fee_amount:37,
        fee_payout_token_account:[153;32], delivery_digest:[170;32],
    };
    for l in [lane, (lane+1)%8] {
        let transfer = build_transfer_trace_24(&public,&input,&rec,&chg,snapshot,l,1).unwrap();
        let withdrawal = aspis_statement::pool_v1::f5w24_trace::build_withdrawal_trace_24(
            &wd,&input,&chg,snapshot,l,1).unwrap();
        for (name,(trace,stmt)) in [("transfer",transfer), ("withdrawal",withdrawal)] {
            assert_eq!(stmt.validate().is_ok(), l==lane);
            assert_eq!(trace.state[0][12].0, word);
            let columns = trace.state.iter().chain(trace.aux.iter());
            assert!(columns.clone().all(|c| c.len()==1024));
            let bad = columns.flatten().filter(|x| x.0>=P).count();
            assert_eq!(bad, if word==P {2} else {0});
            assert_eq!(trace.state[0][25*16+12].0, word);
            println!("{name}\\t{word}\\t{lane}\\t{l}\\t{}\\t{bad}",stmt.validate().is_ok());
        }
    }
    }
}
""")
