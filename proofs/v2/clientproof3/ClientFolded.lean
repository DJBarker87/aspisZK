import ClientActive
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels.sha256_fast
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

-- The evaluator reads the common domain, channels and byte buffers.
-- The two other leaf buffers and the block leaves are unrestricted.
structure SameInputs (a b : WorkerScratch24) : Prop where
  shared : a.shared1024 = b.shared1024
  domain : a.dom = b.dom
  channels : a.ch = b.ch
  workspace : a.scratch = b.scratch
  leaves : a.folded_leaf_bufs = b.folded_leaf_bufs
  size : a.sub_buf.slice.val.length = b.sub_buf.slice.val.length

def aligned (x y : WorkerScratch24 × Output) := SameInputs x.1 y.1 ∧ x.2 = y.2

theorem stepAligned (seed : Seed) (job : Packed) (active i : Usize)
    (x y : WorkerScratch24 × Output) (rel : aligned x y) :
    Sim aligned (foldedStep seed job active i x) (foldedStep seed job active i y) := by
  obtain ⟨a,out⟩ := x
  obtain ⟨b,out'⟩ := y
  obtain ⟨h,e⟩ := rel
  change out = out' at e
  subst out'
  change SameInputs a b at h
  by_cases yes : i < active
  · simp only [foldedStep,yes,ite_true,lift,uncurry,bind_ok,alloc.vec.Vec.deref_mut,
      Std.bind_assoc,h.domain,h.shared,h.channels,h.workspace,h.leaves,hash_folded_active_g_batch]
    iterate 11
      apply same
      intro
    apply thenSim (activeHash _ seed _ _ _ _ h.size)
    rintro hashes _ rfl
    apply same
    rintro ⟨root,sub⟩
    apply same
    intro bytes
    exact pureSim ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  simp only [foldedStep,yes,ite_false,lift,uncurry,bind_ok,alloc.vec.Vec.deref_mut,Std.bind_assoc]
  apply thenSim (inactiveHash seed _ _ _ h.size)
  rintro hashes _ rfl
  apply same
  rintro ⟨root,sub⟩
  apply same
  intro bytes
  exact pureSim ⟨⟨h.shared,h.domain,h.channels,h.workspace,h.leaves,rfl⟩,rfl⟩

theorem foldedBuffers (ws ws' : WorkerScratch24) (bytes : Slice U8) (seed : Seed)
    (a b : Usize) (out : Output) (last : WorkerScratch24)
    (input : SameInputs ws ws')
    (run : folded_subtrees_range_24 ws bytes seed a b = .ok (.Ok out,last)) :
    ∃ last', folded_subtrees_range_24 ws' bytes seed a b = .ok (.Ok out,last') := by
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
    obtain ⟨⟨last',o'⟩,hz',_,eq⟩ := simulation (foldedIter seed job (cutoff fib)) aligned
      (stepAligned _ _ _) a b (Nat.le_of_not_lt le) (ws,alloc.vec.Vec.new U8)
      (ws',alloc.vec.Vec.new U8) ⟨input,rfl⟩ _ hz
    change o = o' at eq
    subst o'
    simp only [foldedRun,cutoff] at hz'
    refine ⟨last',?_⟩
    simp only [folded_subtrees_range_24,le,okB,ite_false,hlim,bind_ok,decode,
      core.result.Result.Insts.CoreOpsTry.branch,hf,lift,alloc.vec.Vec.with_capacity,hz',uncurry]

#print axioms foldedBuffers
end V2.ClientProof.Interval
