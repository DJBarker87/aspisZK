"""Specialise the PIN-5 attempt to the withdrawal and one consistent oracle."""
from recording import emit, prior


def source():
    end = (prior.parent/"prover7/End7.lean").read_text()
    body = end[end.index("def sumCall"):end.index("/-- Specialisation")]
    body += """theorem alternative (lib : PinnedAt Tape.O) (counts : Fill.Counts)
"""
    body += end[end.index("    (a : SumIn)"):end.index("    (permD")]
    body += end[end.index("    (rows :"):end.index("  have tr :=")]
    body += """  obtain ⟨mat,run⟩ := Fill.material (Fill.geometry_of_counts counts)
  let pr := Fill.reserve true
  obtain ⟨ms,seq⟩ := noise_draws
  obtain ⟨d,h1,h2⟩ := column_draws
  have tr := at_helpers lib nonce_ne leaf_ne mat pr run ms 8246 seq d h1 h2 (lo lib) (hi lib)
  have permD : permuted a.dc a.cols.d := by
    obtain ⟨u,_,eq,_,_,hp,_,_⟩ := first_tree lib counts
    rw [sumCall,eq,continueAt_ok] at reached
    obtain ⟨ed,ec,_⟩ := preserved _ _ u a _ _ reached
    rw [ed,ec]; exact hp
"""
    body += end[end.index("  have sc :"):end.index("#print axioms")]
    body = (body.replace("Contracts pinned","PinnedAt Tape.O").replace("sha256Real","Tape.O")
            .replace("prove_f5w24_attempt_refines_wire_of_valid","Checked.prove_f5w24_attempt_refines_wire_of_valid")
            .replace("⟨pureDigest32_spec _,lib.sha_eq,rfl⟩","(joint lib)")
            .replace(" hterm ", " V2.Prover8.Term.withdrawal_terminal ")
            .replace("hn hl mat pr run ms cnt", "nonce_ne leaf_ne mat pr run ms 8246"))
    driver = (prior/"Plugin8.lean").read_text()
    driver = driver[driver.index("theorem first_attempt"):driver.index("#print axioms")]
    driver = driver.replace("lib.toContracts","lib").replace("lib : Pinned","lib : PinnedAt Tape.O")
    driver = driver.replace(",step,bind_ok,bind_ok]","]\n  unfold V2.Prover7.step\n  rw [bind_ok,bind_ok]")
    return """import Bridge9
import Front9
import compose.Prover

namespace V2.Prover9
open V2.Prover7 V2.Prover7.Withdrawal
""" + end[end.index("open Aeneas"):end.index("def lo")] + "variable [t : Tape]\n\n" + body + driver + """
#print axioms alternative
#print axioms driver_success
end
end V2.Prover9
"""


if __name__ == "__main__":
    emit([("Withdrawal9",source())])
