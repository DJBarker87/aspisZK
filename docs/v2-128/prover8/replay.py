"""Specialise the replay conditions to one padded buffer and one vector of hints."""
import argparse
from pathlib import Path
import re

def source():
    src = (Path(__file__).resolve().parents[1]/"prover-refine5/WireAssemblyPart1.lean").read_text()
    src = src.split("  from_proof_ok : ∀ (buf2",1)[1]
    prep = src[src.index("    ∃ (val : f5w24_verify.PreparedF5W24)"):src.index("      ∀ (hints :")]
    rest = src[src.index("        ∃ (geo :"):src.index("\n\nend")]
    rest = "\n".join(line[2:] for line in rest.splitlines())
    body = prep+rest
    for name,to in [("buf2","paddedVec"),("hints","hintVec"),("inst","alg"),("pub","stmt"),("hash","()"),
                    ("queries","r.queries"),("rho","r.rho"),("alpha_g","r.pair"),("alpha_pt","r.alpha"),
                    ("z_pts","r.z"),("kappa","r.kappa"),("state_after35","r.state")]:
        body = re.sub(r"(?<!\.)\b"+name+r"\b",to,body)
    return """import Replay8
namespace V2.Prover8.Witness
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover7.Withdrawal
open aspis_core.field.quintic aspis_core.field.decic
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] log recordedProof body padded inverse atLine paddedVec hintVec

def Remaining (r : ReplayIn) (rel_claim query_claim : Decic) : Prop :=
"""+body+"""

theorem replay_of_remaining (lib : Pinned) {r : ReplayIn} (pre : bytes r.buf.val = body)
    (ord : Ordered r.queries) {rel query} (check : Remaining r rel query) :
    VerifierReplaySpec alg stmt () (alloc.vec.Vec.deref r.buf) r.alpha r.z r.kappa r.rho
      r.pair r.queries r.state rel query := by
  obtain ⟨v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,more⟩ := check
  constructor
  intro buf eq
  rw [buffer pre buf eq]
  refine ⟨v,g,hp,hq,hr,ha,ht,hz,hk,hs,hc,?_⟩
  intro hints run
  rw [generated_hints lib.isErr_eq ord] at run
  have e := core.result.Result.Ok.inj (Result.ok_injective run)
  subst hints
  exact more

theorem replay_at (lib : Pinned) {r : ReplayIn} (pre : bytes r.buf.val = body)
    (ord : Ordered r.queries) {rel query} (check : Remaining r rel query)
    (reached : replayCall lib.toContracts = Result.ok (.Ok r)) :
    ReplayAt alg stmt () (replayCall lib.toContracts) := by
  rw [reached]
  exact ⟨rel,query,replay_of_remaining lib pre ord check⟩

#print axioms replay_of_remaining
#print axioms replay_at
end
end V2.Prover8.Witness
"""

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        if args.output.read_text() != source():
            raise SystemExit("replay source differs")
    else:
        args.output.write_text(source())
