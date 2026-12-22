"""Factor domain construction out of all three successful block specifications."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
previous = out.parent.parent / "proof4/src"
old = (previous / "ClientTasks.lean").read_text()
fold = (previous / "ClientFoldRange.lean").read_text()
spec = old[:old.index("def c1Only")].replace("import ClientSubmission","import BlockOffset")
for p in (1,2):
    name = f"c{p}Only"
    term = old[old.index("def " + name):].split("\ndef ",1)[0]
    spec += term.replace(name,f"c{p}After").replace(
        "∃ d1 d2 bytes ch scratch,","∀ d1,").replace("= .ok d1 ∧", "= .ok d1 → ∃ d2 bytes ch scratch,")
    spec += f"""

theorem c{p}Filled (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (data : Slice U8) (seed : Seed) (calls : reversals)
    (after : c{p}After w data seed) : c{p}Only w data seed := by
  intro job dec i hi d u c s l t o run
  have good := Domain.constructed w hw
  have size := (Workspace.workerTable w hw).2.2
  obtain ⟨_,_,shape,_,_⟩ := c{p}Pair 256#usize 1024#usize w.shared1024.lo_pts seed job
    1024#usize 4#usize 0#usize i (Nat.zero_le _) size (c{p}Start w) (c{p}Start w)
    ⟨good,good,rfl⟩ (d,u,c,s,l,t,o) run
  obtain ⟨v,hv,_⟩ := (Domain.success d ⟨1024#usize,w.shared1024.lo_pts⟩
    (Usize.wrapping_mul i 1024#usize) shape size).mpr (calls.1 i hi)
  obtain ⟨x,y,z,r,ok,len⟩ := after job dec i hi d u c s l t o run v hv
  exact ⟨v,x,y,z,r,hv,ok,len⟩

#print axioms c{p}Filled

"""

spec += fold[fold.index("def evaluate "):fold.index("def baseIndex")].replace(
    "evaluate", "afterFill").replace("  ok (bdf1","  Result.ok (bdf1").replace("(leaf_base : Usize)", "(bdf1 : BlockDomainF5)").replace(
    fold[fold.index("  let start"):fold.index("  let a1")], "")
spec += old[old.index("def foldedOnly"):old.index("    ∃ d bytes ch scratch, evaluate")].replace(
    "foldedOnly","foldedAfter")
spec += """    ∀ v, ws.dom.fill_block ws.shared1024 (Usize.wrapping_mul (baseIndex i) 4#usize) = .ok v →
    ∃ d bytes ch scratch, afterFill ws job v = .ok (d,bytes,ch,scratch) ∧
      256*160 ≤ bytes.deref.val.length

theorem foldedFilled (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (data : Slice U8) (seed : Seed) (calls : reversals)
    (after : foldedAfter w data seed) : foldedOnly w data seed := by
  intro job dec i hi ws o run
  have good := Domain.constructed w hw
  have size := (Workspace.workerTable w hw).2.2
  obtain ⟨_,_,shape,_,len,_,_⟩ := simulation (foldedIter seed job (cutoff 2097152#usize)) foldPair
    (domainStep _ _ _) 0#usize i (Nat.zero_le _) (w,alloc.vec.Vec.new U8) (w,alloc.vec.Vec.new U8)
    ⟨good,good,size,rfl,rfl⟩ (ws,o) run
  have rev := calls.1 i hi
  rw [← Domain.offset i] at rev
  obtain ⟨v,hv,_⟩ := (Domain.success ws.dom ws.shared1024 _ shape len).mpr rev
  obtain ⟨x,y,z,r,ok,width⟩ := after job dec i hi ws o run v hv
  refine ⟨x,y,z,r,?_,width⟩
  simp only [evaluate,lift,bind_ok,hv]
  simp only [afterFill,lift,bind_ok] at ok
  exact ok

#print axioms foldedFilled
end V2.ClientProof.Interval
"""
(out / "Filled.lean").write_text(spec)

result = spec[:spec.index("def c1After")].replace("import BlockOffset","import Filled")
for p in ("c1","c2","folded"):
    result += f"""
theorem {p}Extract (w : WorkerScratch24) (data : Slice U8) (seed : Seed)
    (ev : {p}Only w data seed) : {p}After w data seed := by
"""
    if p == "folded":
        result += """  intro job dec i hi ws o run v hv
  obtain ⟨x,y,z,r,ok,width⟩ := ev job dec i hi ws o run
  refine ⟨x,y,z,r,?_,width⟩
  simp only [evaluate,lift,bind_ok,hv] at ok
  simp only [afterFill,lift,bind_ok]
  exact ok
"""
    else:
        result += """  intro job dec i hi d u c s l t o run v hv
  obtain ⟨v',x,y,z,r,hv',ok,width⟩ := ev job dec i hi d u c s l t o run
  cases Result.ok_injective (hv.symm.trans hv')
  exact ⟨x,y,z,r,ok,width⟩
"""

result += """end V2.ClientProof.Interval
namespace V2.ClientProof.Shared
open Lean
set_option maxHeartbeats 4000000 in
run_cmd do
  Lean.Elab.Command.liftCoreM do
    for n in [``V2.ClientProof.Interval.c1Filled,``V2.ClientProof.Interval.c2Filled,
              ``V2.ClientProof.Interval.foldedFilled,``V2.ClientProof.Interval.c1Extract,
              ``V2.ClientProof.Interval.c2Extract,``V2.ClientProof.Interval.foldedExtract] do
      let _ ← (abstractHash n (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.ClientProof.Shared

namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed reversals)
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
variable (H : MultiRho3.Hash) (w : WorkerScratch24)

"""
result += old[old.index("def compute"):old.index("def task")].replace("compute","encode").replace("Only","After")
tasks = (out / "DomainJobs.lean").read_text()
result += tasks[tasks.index("def job "):tasks.index("theorem restore")].replace(
    "job ", "encoded ").replace("bufferJobs","encodedJobs").replace("compute H","encode H")
result += """def readyJobs (s : CPublic) (t : CTrace) (seed : Seed) :=
  encodedJobs H w s t seed ∧
    ∀ state bytes salt, ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
      (host H) (fast H) s t seed = .ok (.Ok (state,bytes,salt)) → reversals

theorem enough (hw : WorkerScratch24.new = .ok (.Ok w))
    (s : CPublic) (t : CTrace) (seed : Seed) :
    readyJobs H w s t seed ↔ bufferJobs H w s t seed := by
  constructor
  · rintro ⟨h,calls⟩ x a f first
    have rev := calls x a f first
    obtain ⟨ev,ind,next⟩ := h x a f first
    refine ⟨ClientHash.V2.ClientProof.Interval.c1Filled (host H) (fast H) w hw _ _ rev ev, ind, ?_⟩
    intro o ok y b g second
    obtain ⟨ev,ind,next⟩ := next o ok y b g second
    refine ⟨ClientHash.V2.ClientProof.Interval.c2Filled (host H) (fast H) w hw _ _ rev ev, ind, ?_⟩
    intro p good z c k third
    obtain ⟨ev,ind,next⟩ := next p good z c k third
    exact ⟨ClientHash.V2.ClientProof.Interval.foldedFilled (host H) (fast H) w hw _ _ rev ev,ind,next⟩
  intro h
  refine ⟨?_,submittedCalls H w hw s t seed (scheduled H w hw s t seed h)⟩
  intro x a f first
  obtain ⟨ev,ind,next⟩ := h x a f first
  refine ⟨ClientHash.V2.ClientProof.Interval.c1Extract (host H) (fast H) w _ _ ev, ind, ?_⟩
  intro o ok y b g second
  obtain ⟨ev,ind,next⟩ := next o ok y b g second
  refine ⟨ClientHash.V2.ClientProof.Interval.c2Extract (host H) (fast H) w _ _ ev, ind, ?_⟩
  intro p good z c k third
  obtain ⟨ev,ind,next⟩ := next p good z c k third
  exact ⟨ClientHash.V2.ClientProof.Interval.foldedExtract (host H) (fast H) w _ _ ev,ind,next⟩

#print axioms enough
end V2.ClientProof.Workspace
"""
(out / "EncodedJobs.lean").write_text(result)
bound = (out / "DomainBound15.lean").read_text()
bound = "import EncodedJobs\nimport DomainBound15\n" + bound[bound.index("noncomputable section"):]
bound = bound.replace("domainComparison","encodedComparison").replace("Workspace.bufferJobs","Workspace.readyJobs")
bound = bound.replace("exact writerComparison","exact domainComparison").replace(
    "Workspace.scheduled _ _ new _ _ _", "(Workspace.enough _ _ new _ _ _).mp")
(out / "EncodedBound15.lean").write_text(bound)

final = "import EncodedBound15\nimport SecretExit\n" + bound[bound.index("noncomputable section"):]
final = final[:final.index("  exact domainComparison")].replace(
    "encodedComparison","clientFive").replace("Seeded.checkedSuffix","Seeded.continuing")
final += """  exact encodedComparison e keys D pay args ok fields families links client extra lo hi other io mode w
    plans cb new published after jobs
    (fun x z j s i => ClientProof.Seeded.checked _ _ _ _ _ _ _ (suffix x z j s i))
    large small budget

#print axioms clientFive
end V2.Coupling.Fifteen
"""
(out / "ClientFiveBound15.lean").write_text(final)
