"""Propagate the two conservation rows through the translated builders."""
from pathlib import Path
prior = Path(__file__).resolve().parents[1]/'clientproof3'
source = (prior/'ClientBuild.lean').read_text().split('def witnessInput')[0]
head, body = source.split('open f5w24_prover.client_wallet')
print(head.replace('import ClientOutputs','import ClientBalance').replace(
    'namespace V2.ClientProof.Construction','namespace V2.ClientProof.Construction.Value'))
finish = (prior/'ClientOutputs.lean').read_text().split('theorem finishPayment')[1].split(
    '  obtain ⟨w,hw,gw⟩')[0]
print('theorem finish'+finish.replace('Good out ∧ Occupancy out x','layout x.value y z 30 out.state'))
print('''  obtain ⟨w,hw,gw,r⟩ := writeHeader v _ _ _ _ gv amt
  obtain ⟨u,hu,gu,q⟩ := stamp w x gw bit y z r
  obtain ⟨after,out,ho,⟨_,frame⟩,_⟩ := Framed.late (before := u) s hs u pair
    ⟨⟨gu.1,fun _ _ _ => rfl⟩,gu.2⟩ c
  exact ⟨pair,v,w,u,after,out,hv,hw,hu,ho,transport (fun i j h _ => frame i j (by omega)) q⟩

open f5w24_prover.client_wallet''')
print(body.replace('finishPayment','finish').replace('Good t ∧ Occupancy t x',
    'layout x.value r.value c.value 30 t.state',1).replace('Good t ∧ Occupancy t x',
    'layout x.value p.amount c.value 30 t.state'))
print('''#print axioms transferSuccess
#print axioms withdrawalSuccess
end V2.ClientProof.Construction.Value''')
