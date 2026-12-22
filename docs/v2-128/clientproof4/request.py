"""Retain the public result of the last append in both CLIENTPROOF3 derivations."""
from pathlib import Path
p = Path(__file__).resolve().parents[1] / "clientproof3/ClientBuild.lean"
s = p.read_text().split("def witnessInput")[0]
s = s.replace('import ClientOutputs','import ClientAfter').replace(
    'namespace V2.ClientProof.Construction', 'namespace V2.ClientProof.Construction.Request')
s = s.replace('finishPayment','computed').replace('⟨_,_,_,_,_,out,pair','⟨_,_,_,_,a,out,pair')
for variant, fields in [
    ("PrivateTransfer", "p.recipient_commitment p.change_commitment true"),
    ("Withdrawal", "p.change_commitment (Array.repeat 10#usize aspis_core.field.M31.ZERO) false")]:
    s = s.replace("∃ t st,", "∃ t after,",1)
    s = s.replace("= .ok (.Ok (t,st)) ∧ Good t ∧ Occupancy t x",
        f"= .ok (.Ok (t,⟨.{variant} p,⟨s,after,l,n⟩⟩)) ∧\n      calculated s {fields} after",1)
print(s+"""
#print axioms transferSuccess
#print axioms withdrawalSuccess
end V2.ClientProof.Construction.Request""")
