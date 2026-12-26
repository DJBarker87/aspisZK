import WorkRanges
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.sha256_fast
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
set_option pp.maxSteps 140

def foldGood (a b : WorkerScratch24 × Output) :=
  Domain.Shape a.1.dom ∧ Buffer.FoldFits a.1 ∧ Buffer.FoldFits b.1 ∧
  a.1.shared1024.lo_pts.val.length = 1024 ∧ a.1.shared1024 = b.1.shared1024 ∧
  a.1.dom = b.1.dom ∧ a.1.sub_buf = b.1.sub_buf ∧ a.2 = b.2

theorem regroup (a : WorkerScratch24) (job : Packed) (i : Usize) :
    evaluate a job i = Std.bind (a.dom.fill_block a.shared1024 (Usize.wrapping_mul i 4#usize))
      (afterFill a job) := by
  simp only [evaluate,lift,bind_ok]
  congr 1
  funext d
  simp only [afterFill,lift,bind_ok]

theorem foldStep (calls : reversals) (seed : Seed) (job : Packed) (active i : Usize)
    (x y : WorkerScratch24 × Output) (rel : foldGood x y) :
    Sim foldGood (foldedStep seed job active i x) (foldedStep seed job active i y) := by
  obtain ⟨a,out⟩ := x
  obtain ⟨b,out'⟩ := y
  obtain ⟨hd,h,k,size,shared,dom,sub,r⟩ := rel
  dsimp only at hd h k size shared dom sub r
  subst out'
  by_cases yes : i < active
  · rw [activeEq _ _ _ _ yes,activeEq _ _ _ _ yes,regroup,regroup,← shared,← dom]
    rw [Std.bind_assoc,Std.bind_assoc]
    apply remember
    intro d fill
    have good := Domain.stable _ _ _ _ hd size fill
    obtain ⟨z,c,e,s,left,right,hz,kz⟩ := Buffer.encodeFold calls d good job a b h k
    simp only [left,right,bind_ok,uncurry,← sub,finish]
    apply same
    intro hashes
    apply same
    rintro ⟨root,u⟩
    apply same
    intro bytes
    exact pureSim ⟨good,hz,kz,size,shared,rfl,rfl,rfl⟩
  simp only [foldedStep,yes,ite_false,lift,uncurry,bind_ok,alloc.vec.Vec.deref_mut,Std.bind_assoc,← sub]
  apply same
  intro hashes
  apply same
  rintro ⟨root,u⟩
  apply same
  intro bytes
  exact pureSim ⟨hd,h,k,size,shared,dom,rfl,rfl⟩

theorem foldedAlways (calls : reversals) (w : WorkerScratch24) (hw : WorkerScratch24.new = .ok (.Ok w))
    (data : Slice U8) (seed : Seed) : foldedAfter w data seed := by
  intro job _ i _ ws o run d fill
  have shape := Domain.constructed w hw
  have size := (Workspace.workerTable w hw).2.2
  have fit := (Buffer.sizes w hw).2.2
  obtain ⟨_,_,hd,h,_,len,_⟩ := simulation (foldedIter seed job (cutoff 2097152#usize)) foldGood
    (foldStep calls _ _ _) 0#usize i (Nat.zero_le _) (w,alloc.vec.Vec.new U8) (w,alloc.vec.Vec.new U8)
    ⟨shape,fit,fit,size,rfl,rfl,rfl,rfl⟩ (ws,o) run
  have good := Domain.stable _ _ _ _ hd len fill
  obtain ⟨z,c,_,s,left,_,hz,_⟩ := Buffer.encodeFold calls d good job ws ws h h
  refine ⟨d,z,c,s,left,?_⟩
  rw [alloc.vec.Vec.deref,Slice.from_val]
  exact hz.1.ge

theorem foldedReplace (calls : reversals) (ws ws' : WorkerScratch24) (bytes : Slice U8) (seed : Seed)
    (a b : Usize) (out : Output) (last : WorkerScratch24)
    (hd : Domain.Shape ws.dom) (h : Buffer.FoldFits ws) (h' : Buffer.FoldFits ws')
    (size : ws.shared1024.lo_pts.val.length = 1024)
    (shared : ws.shared1024 = ws'.shared1024) (dom : ws.dom = ws'.dom) (sub : ws.sub_buf = ws'.sub_buf)
    (run : folded_subtrees_range_24 ws bytes seed a b = .ok (.Ok out,last)) :
    Buffer.FoldFits last ∧ ∃ last', folded_subtrees_range_24 ws' bytes seed a b = .ok (.Ok out,last') := by
  unfold folded_subtrees_range_24 at run
  split at run
  · simp at run
  rename_i le
  obtain ⟨lim,hlim,run⟩ := returned run
  split at run
  · simp at run
  rename_i okB
  obtain ⟨job,decode,run⟩ := returned run
  cases job with
  | Err => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at run
  | Ok job =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,
      alloc.vec.Vec.with_capacity] at run
    obtain ⟨fib,hf,run⟩ := returned run
    obtain ⟨⟨final,o⟩,hz,hend⟩ := returned run
    simp only [uncurry,Result.ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq] at hend
    obtain ⟨rfl,rfl⟩ := hend
    change foldedRun seed job (cutoff fib) a b (ws,alloc.vec.Vec.new U8) = .ok (final,o) at hz
    obtain ⟨⟨last',o'⟩,hz',_,good,_,_,_,_,_,eq⟩ := simulation (foldedIter seed job (cutoff fib)) foldGood
      (foldStep calls _ _ _) a b (Nat.le_of_not_lt le) (ws,alloc.vec.Vec.new U8)
      (ws',alloc.vec.Vec.new U8) ⟨hd,h,h',size,shared,dom,sub,rfl⟩ _ hz
    change o = o' at eq
    subst o'
    simp only [foldedRun,cutoff] at hz'
    refine ⟨good,last',?_⟩
    simp only [folded_subtrees_range_24,le,okB,ite_false,hlim,bind_ok,decode,
      core.result.Result.Insts.CoreOpsTry.branch,hf,lift,alloc.vec.Vec.with_capacity,hz',uncurry]

#print axioms foldedReplace
end V2.ClientProof.Interval
