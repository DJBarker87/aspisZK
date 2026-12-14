"""Evaluate the seven opening claims with Horner's rule."""
from pathlib import Path
p=Path("crates/aspis-r1-cost-probe/src/verifier.rs")
s=p.read_text()
i=s.index("fn prepared_claim_sum(")
j=s.index("fn prepared_claim_dot",i)
s=s[:i]+"""fn horner_claim(kappa:E,parts:[E;7])->E {
    for i in 0..7 {crate::trace::value(14,i,parts[i]);}
    let mut claim=parts[6];
    for i in (0..6).rev() {claim=claim.mul(kappa).add(parts[i]);}
    crate::trace::value(14,7,claim);
    claim
}
"""+s[j:]
assert "Ok(prepared_claim_sum(k,parts))" in s
s=s.replace("        let k=powers::<7>(kappa);","",1).replace("Ok(prepared_claim_sum(k,parts))","Ok(horner_claim(kappa,parts))")
p.write_text(s)
