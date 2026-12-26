"""Use the concrete masked input of Prefix11 in the translated sumcheck theorem."""
import argparse
from pathlib import Path


def generate(src):
    prefix = (src / "Prefix11.lean").read_text()
    start = prefix.index("open V2.Prover9")
    head = prefix[start:prefix.index("\n\n", prefix.index("private theorem canonF_fin5"))]
    proof = prefix[prefix.index("  let lib := old libs"):prefix.index("  have pads :=")]
    params = prefix[prefix.index("      stmt statement"):prefix.index(" padOK\n  have success")]
    params = params.replace("variant.1 variant.2", "variant.1 variant.2\n      (terminal statement) V2.Prover8.Term.withdrawal_terminal")
    return """import Outcomes12
namespace V2.Prover12
open V2.Prover11
""" + head + """

variable [t : Tape]

def openingCall (lib : PinnedAt Tape.O) :=
  continueAt (helperCall lib) (first alg () (lo lib) (hi lib))

theorem sumcheck (libs : PinnedAt11 Tape.O) :
    ∃ out : CommitHelpersOut,
      out.sem_bytes9.val.length = 5619 ∧ out.r27_rec.val.length = 2405 ∧
      ((f5w24_verify.sample_ood_f_simul alg out.state8 (alloc.vec.Vec.deref out.r27_rec) () =
        Result.ok none ∧ trial (old libs) = .ok (.Err .Rejected)) ∨
      ∃ v : OpeningIn,
        f5w24_verify.sample_ood_f_simul alg out.state8 (alloc.vec.Vec.deref out.r27_rec) () =
          Result.ok (some (Array.make 3#usize [v.z0,v.z1,v.z2],v.state)) ∧
        openingCall (old libs) = .ok (.Ok v) ∧ v.sem.val.length = 8024 ∧
        bytes v.sem.val = bytes out.sem_bytes9.val ++ bytes out.r27_rec.val ∧
        (∀ i : Fin 10, CanonF (v.alpha.val[i.val]'(by rw [v.alpha.property]; exact i.isLt))) ∧
        (∃ a b c : F, OnCircleF a v.z0 ∧ OnCircleF b v.z1 ∧ OnCircleF c v.z2)) := by
""" + proof + """
  obtain ⟨a,_,call,_,h⟩ := @through_helpers t libs
  have sc : SumAt (terminal statement) (Prover9.sumCall lib) :=
    ⟨a,call,conditions statement a h.2.2.2.1 ((rows_iff h).mpr all_lanes) (helper_sums h)⟩
  rw [Prover9.sumCall,helperCall,reached,continueAt_ok] at sc
  dsimp only [sumInput] at sc
  obtain ⟨u,_,same,_,_,_,_,attempt⟩ := @first_tree t lib (counts libs)
  rw [helperCall,reached,Result.ok.injEq] at same
  cases same
  obtain ⟨out,_,_,_,_,_,_,_,_,ca,len,plen,ans⟩ :=
    Checked.commit_helpers_refines_to_prove_opening alg () Tape.O (joint lib)
      optionTry_ok lib.reserve_eq lib.truncate_eq lib.clear_eq lib.rev32_eq lib.rev8_eq drop_ok
""" + params + """ sc
  refine ⟨out,len,plen,?_⟩
  rcases ans with ⟨none,err⟩|⟨ood,draw,_,_,_,_,_,_,circle,go,sz,b,_,_⟩
  · exact .inl ⟨none,attempt.trans err⟩
  · refine .inr ⟨⟨out.c2_tree,out.a1,out.a2,ood.sem_bytes10,ood.state31,out.alpha,
        ood.z0,ood.z1,ood.z2⟩,draw,?_,sz,b,ca,circle⟩
    rw [openingCall,helperCall,reached,continueAt_ok]
    exact go

#print axioms sumcheck
end
end V2.Prover12
"""


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("src", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    file = args.src / "Opening12.lean"
    data = generate(args.src)
    if args.check:
        if file.read_text() != data:
            raise ValueError(file.name)
    else:
        file.write_text(data)
