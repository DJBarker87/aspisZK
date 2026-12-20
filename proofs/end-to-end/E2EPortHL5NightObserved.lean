import E2EPortHL5NightThread
import E2EPortHL5SatPinRoot
import contracts.RuntimeCpi_children30

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

namespace Fixture

/-- Balance across precisely the accounts addressed by the instruction. -/
def instructionBalance (f : Fixture) (s : PhysicalAccountState) : Nat :=
  (f.ix.accounts.val.map (fun m => (s m.pubkey).copied_lamports.val)).sum

theorem instructionBalance_eq (f : Fixture) (s : PhysicalAccountState) :
    f.instructionBalance s = (s f.payer).copied_lamports.val + (s f.key).copied_lamports.val := by
  simp [instructionBalance, ix, alloc.vec.Vec.from_val]

end Fixture

namespace Batch

variable (b : Batch)

/-- The matching child of one source record, using supplied occurrence
frames. Its instruction, info list and success come from the record. -/
def framedCreate (frames : InvokeRecord RS → FrameData) (f : Fixture) : Execution21 :=
  frameInvoke frames (.inl (f.recOA (b.infos f) (b.seeds f)))

theorem reached_of_match {fs : List Fixture} {children : List Execution21}
    {frames : InvokeRecord RS → FrameData} {i : Nat} {f : Fixture}
    (hm : children = fs.map (b.framedCreate frames))
    (hi : fs[i]? = some f) :
    ReachedCall children i f.ix (b.infos f) (b.framedCreate frames f) := by
  refine ⟨?_, ⟨_, _, _, _, rfl⟩⟩
  rw [hm, List.getElem?_map, hi]
  rfl

/-- Transfer observations made at the indexed reached child states to the
ordered signed fold. The root entry and all intermediate state equalities
come from the actual execution's thread. -/
theorem observed_of_thread {sg : SignedInvocationPostState}
    {start finish : PhysicalAccountState} {fs : List Fixture} {child : Fixture → Execution21}
    (ht : Thread21 (fs.map child) start finish)
    (hlocal : ∀ (i : Nat) f, fs[i]? = some f →
      solana_program.program.invoke_signed f.ix (b.infos f) (b.seeds f) = .ok (.Ok ()) ∧
      (child f).post = sg f.ix (b.infos f) (b.seeds f) (child f).pre ∧
      (child f).post f.key = f.fresh ∧
      f.instructionBalance (child f).post = f.instructionBalance (child f).pre) :
    b.ObservedCreates sg start fs := by
  induction fs generalizing start with
  | nil => trivial
  | cons f fs ih =>
    cases ht with
    | cons _ _ _ _ hpre htail =>
      obtain ⟨hinvoke, hpost, hcopy, hbalance⟩ := hlocal 0 f rfl
      rw [f.instructionBalance_eq, f.instructionBalance_eq] at hbalance
      have hnext := ih htail (fun i g hi => hlocal (i + 1) g hi)
      rw [hpre] at hpost hbalance
      rw [hpost] at hcopy hbalance hnext
      exact ⟨hinvoke, hcopy, hbalance, hnext⟩

end Batch

#print axioms Fixture.instructionBalance_eq
#print axioms Batch.reached_of_match
#print axioms Batch.observed_of_thread
end AspisE2E.PortH.L5.Sat
