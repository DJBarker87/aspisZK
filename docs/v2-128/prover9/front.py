"""Use the verifier terminal calculation for the prover continuation."""
from recording import emit
from lanes import part, module


def source():
    rev = "rev/RevSemantic"
    start = """open V2.Prover7 V2.Prover7.Withdrawal V2.Prover9

theorem withdrawal_front : Front stmt statement := by
  intro claims alpha wide data x w hc halpha hw
  have hStmt := matched
  obtain ⟨hv_pay,eap,ead,hv_tr⟩ := validation
  let a := extend data
  let z := copyCoins w
  have hclaims (i : Fin 3) (j : Fin 30) :
      ∃ row q, claims.val[i.val]? = some row ∧ row.val[j.val]? = some q ∧
        CanonF q ∧ absF q = a ⟨i.val,by omega⟩ j := by
    obtain ⟨q,eq,cq,vq⟩ := hc i j
    refine ⟨_,q,List.getElem?_eq_getElem (by rw [claims.property]; exact i.isLt),eq,cq,?_⟩
    simpa only [a,V2.Prover7.extend,i.isLt,dite_eq_left] using vq
"""
    part1 = part(rev, "  have htfu : ∀ {N : Usize}", "  have hvar_ex : ∃ variant")
    part1 = part1.replace("cpblk, _⟩", "cpblk, vpblk⟩")
    part2 = """  have hDrop : DropScratchRawOk := fun _ => rfl
  have hvar : VariantMatches Variant24.Withdrawal statement := rfl
  obtain ⟨q13,hq13,cq13,vq13⟩ := hw 13
  obtain ⟨q14,hq14,cq14,vq14⟩ := hw 14
  obtain ⟨q15,hq15,cq15,vq15⟩ := hw 15
  obtain ⟨q16,hq16,cq16,vq16⟩ := hw 16
"""
    part3 = part(rev, "  have hopen_a3 : ∀ (k : ℕ)", "  rcases htheta with")
    part3 = part3.replace("cact, _, cres1, _, cres2, _", "cact, vact, cres1, vr1, cres2, vr2")
    part3 = part3.replace(" variant pay.toStatement", " Variant24.Withdrawal pay.toStatement")
    lanes = """  refine ⟨poseidon, semantic, h1_z, h2_z, copy, ?_, ?_⟩
  · refine ⟨?_, ?_, ⟨cres1,?_⟩, ⟨cres2,?_⟩, ⟨cact,vact⟩, ⟨ch1,vh1⟩, ⟨ch2,vh2⟩⟩
    · intro j
      obtain ⟨q,eq,cq,vq⟩ := hpos j
      refine ⟨q,eq,cq,?_⟩
      rw [vq,vpblk]
      simp only [coefficients,Payment.Pin3.atPoint,j.isLt,↓reduceIte]
      rfl
    · intro j
      obtain ⟨q,eq,cq,vq⟩ := hsem j
      refine ⟨q,eq,cq,?_⟩
      rw [vq]
      simp only [coefficients, Payment.Pin3.atPoint, show ¬ (7 + j.val < 7) by omega,
        show 7 + j.val < 31 by omega, Nat.add_sub_cancel_left, ↓reduceIte]
      rfl
    · rw [vr1]; simp [coefficients,Payment.Pin3.atPoint,a,z]
    · rw [vr2]; simp [coefficients,Payment.Pin3.atPoint,a,z]
  · intro k
    unfold front
"""
    run = part(rev,"    simp only [hv_pay, core.result.Result.Insts.CoreOpsTry.branch, eap, ead, hv_tr",
               "    cases hp : pub.payment")
    end = """    simp only [show stmt.payment = .Withdrawal payment from rfl,bind_ok,ecopy]

theorem withdrawal_terminal : TerminalF5W24Spec stmt (terminal statement) :=
  terminal_of_front withdrawal_front

#print axioms withdrawal_front
#print axioms withdrawal_terminal
"""
    body = start+part1+part2+part3+lanes+run+end
    return module("Match9 Quad9 Semantic9 Total9 Terminal8",
                  body.replace("pay.toStatement","statement").replace("pub.","stmt.").replace(" pub "," stmt "))


if __name__ == "__main__":
    emit([("Front9",source())])
