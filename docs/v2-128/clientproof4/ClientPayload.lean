import ClientJobs
import ClientReady
noncomputable section
namespace V2.ClientProof.Workspace
open Aeneas Aeneas.Std AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output returned)
open V2.ClientProof.Decoding
open Coupling Coupling.Fourteen.Worker Sound.RO Sound.RO.Exchange
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

theorem qLength (q : D) (b : Output) (h : serialize_q1_packed q = .ok b) :
    b.val.length = 12288 := by
  unfold serialize_q1_packed at h
  obtain ⟨a,_,h⟩ := returned h
  obtain ⟨n,_,h⟩ := returned h
  obtain ⟨v,hv,len⟩ := q1Encode1 (alloc.vec.Vec.with_capacity U8 n)
    a (by change 0 + 12288 ≤ 131072; decide)
  cases Result.ok_injective (h.symm.trans hv)
  exact len

def Produced {S : Type} (n : Nat) (op : Coordinator.Next S) :=
  ∀ x b salt, op = .ok (.Ok (x,b,salt)) → b.deref.val.length = n

theorem ignoreStep {S T : Type} (n : Nat) (op : Result T) (k : T → Coordinator.Next S)
    (h : ∀ t, Produced n (k t)) : Produced n (Std.bind op k) := by
  intro x b s run
  obtain ⟨t,_,last⟩ := returned run
  exact h t x b s last

theorem packStep {S : Type} (n : Nat) (op : Result Output) (x : S) (salt : Seed)
    (len : ∀ b, op = .ok b → b.val.length = n) :
    Produced n (Std.bind op fun b => .ok (.Ok (x,b,salt))) := by
  intro y b s run
  obtain ⟨t,h,last⟩ := returned run
  cases core.result.Result.Ok.inj (Result.ok_injective last)
  simp only [alloc.vec.Vec.deref,Slice.from_val,len b h]

theorem c1Length (x : Base) (y : Q) (b : Output) (h : serialize_c1_packed x y = .ok b) :
    b.val.length = 131072 := by
  obtain ⟨v,_,hv,len,_⟩ := c1Job x y
  exact Result.ok_injective (hv.symm.trans h) ▸ len

theorem c2Length (x y : Q) (b : Output) (h : serialize_c2_packed x y = .ok b) :
    b.val.length = 49152 := by
  obtain ⟨v,_,hv,len,_⟩ := c2Job x y
  exact Result.ok_injective (hv.symm.trans h) ▸ len

theorem rejected {S : Type} (n : Nat) (e : verifier.Error) :
    Produced (S := S) n (.ok (.Err e)) := by
  intro x b s h
  cases Result.ok_injective h

#print axioms packStep
end V2.ClientProof.Workspace
