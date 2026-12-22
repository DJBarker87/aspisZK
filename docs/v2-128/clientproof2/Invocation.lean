import Callbacks
noncomputable section
namespace V2.ClientProof.Driver
open Aeneas Aeneas.Std AspisV2Client f5w24_prover wallet_driver
open Coupling Coupling.Fourteen.Worker Coupling.Fifteen.Client Sound.RO Sound.RO.Exchange
open Coupling.R3 Coupling.Fourteen
open Dispatch (Allocation Ready whole prepared sweepJob deliver)
open Store (DurableStorage Backend)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable (H : MultiRho3.Hash) (alloc : Allocation) (commit : Selected) (submit : Submit)

-- The successful callback exposes exactly the bytes of the completed buffer.
def Published (plan : Plan) := ∀ p bytes salt (h : Ready H (alloc p bytes salt) bytes salt),
  ∃ out, submit commit (Coordinator.tag p) bytes salt.to_slice = .ok (.Ok out) ∧
    out.deref = Coordinator.slice ((plan p (sweepJob H _ _ _ h)).done.foldl
      (write (sweepJob H _ _ _ h)) (plan p (sweepJob H _ _ _ h)).previous)

theorem delivered (plan : Plan) (h : Published H alloc commit submit plan) :
    Delivers H alloc commit submit := by
  intro p bytes salt good
  obtain ⟨out,returned,buf⟩ := h p bytes salt good
  rw [deliver] at buf
  have same : out = whole H _ _ _ good := by
    apply (Aeneas.Std.alloc.vec.Vec.eq_iff _ _).mpr
    simpa [Aeneas.Std.alloc.vec.Vec.deref] using congrArg (fun v : Slice U8 => v.val) buf
  rwa [← same]

variable (io : DurableStorage) (backend : Backend)
def reservationAt (installed : Digest) (file : Disk) (seed : Store.Seed) : Result Store.Reply := do
  let (reply,_,_) ← Store.handle H io backend (some commit) installed file seed
  .ok reply

theorem invoked (st : CPublic) (t : CTrace) (lo hi : SharedLoPoints) (hash : Host)
    (d : Disk) (hd : Store.Valid H d) (k : Key) (plan : Plan)
    (published : Published H alloc commit submit plan)
    (ready : prepared H alloc st t (block k.2)) :
    serial (Coordinator.finish (attempt H submit st t (block k.2) lo hi hash
      (reservationAt H commit io backend k.1 (Store.physical backend d)))) =
      if has d k then Coordinator.convert (.Err .Entropy)
      else run plan (Dispatch.stages H alloc st t (block k.2) true) := by
  have eq := Store.callback H io backend (some commit) d hd k
  split
  · next member =>
      rw [ite_eq_left member] at eq
      simp only [attempt,interpret,reservationAt,eq,uncurry,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      rfl
  next fresh =>
    rw [ite_eq_right fresh] at eq
    rw [accepted H alloc commit submit _ _ _ _ _ _ (delivered H alloc commit submit plan published)
      ready,Dispatch.sequential _ _ _ _ _ _ ready]
    simp only [reservationAt,eq,bind_ok,uncurry]

#print axioms delivered
#print axioms invoked
end V2.ClientProof.Driver
