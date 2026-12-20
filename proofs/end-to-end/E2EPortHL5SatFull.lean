import E2EPortHL5SatHandler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable
open AspisRefine.State.Log5 AspisRefine.State.Fold8 AspisRefine.State.Runtime6
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


structure FullImage where
  acc : AI
  dim : Usize
  bytes : Array U8 dim
  success : account_write.write_account_data_v1 acc 0#usize dim bytes.to_slice = .ok (.Ok ())

namespace FullImage

def record (j : FullImage) : Entry RS := .WRITE j.acc 0#usize j.dim j.bytes.to_slice (.Ok ())
def key (j : FullImage) := j.acc.key
def Fits (j : FullImage) (s : PhysicalAccountState) : Prop :=
  (s j.key).copied_data.deref.val.length = j.dim.val

def Complete (j : FullImage) (s t : PhysicalAccountState) : Prop :=
  (t j.key).copied_owner = (s j.key).copied_owner ∧
  (t j.key).copied_lamports = (s j.key).copied_lamports ∧
  (t j.key).copied_data.deref.val = j.bytes.to_slice.val

def put (j : FullImage) := concreteWritePost j.acc 0#usize j.dim j.bytes.to_slice

theorem replace (j : FullImage) (s : PhysicalAccountState) (h : j.Fits s) :
    j.Complete s (j.put s) ∧ ∀ k, k ≠ j.key → j.put s k = s k := by
  have len : j.dim.val - (0#usize).val = j.bytes.to_slice.val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  obtain ⟨ha,hb,hc,hd⟩ := concreteWritePost_poolWriteData j.acc 0#usize j.dim j.bytes.to_slice
    s (Nat.zero_le _) len (le_of_eq h.symm) j.success
  refine ⟨⟨ha,hb,?_⟩,hd⟩
  unfold Fits key at h
  rw [key, put, hc, List.drop_eq_nil_of_le (le_of_eq h)]
  simp

def run (sg : SignedInvocationPostState) (s : PhysicalAccountState) (js : List FullImage) :=
  fold idInvokePost sg idInvokePost concreteWritePost s (js.map record)

theorem applied (sg : SignedInvocationPostState) (js : List FullImage) (s : PhysicalAccountState)
    (hd : (js.map key).Nodup) (hf : ∀ j ∈ js, j.Fits s) :
    (∀ j ∈ js, j.Complete s (run sg s js)) ∧
    (∀ k, k ∉ js.map key → run sg s js k = s k) := by
  induction js generalizing s with
  | nil => exact ⟨by simp, fun _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    obtain ⟨done,fr⟩ := j.replace s (hf j (List.mem_cons_self ..))
    have hn' : ∀ i ∈ js, j.put s i.key = s i.key :=
      fun i hi => fr _ (fun e => hn (List.mem_map.mpr ⟨i, hi, e⟩))
    obtain ⟨all,rest⟩ := ih (j.put s) ht (by
      intro i hi
      unfold Fits
      rw [hn' i hi]
      exact hf i (List.mem_cons_of_mem _ hi))
    have hs : run sg s (j :: js) = run sg (j.put s) js := rfl
    rw [hs]
    constructor
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · unfold Complete
        rw [rest _ hn]
        exact done
      · have hi' := all i hi
        unfold Complete at hi'
        rw [hn' i hi] at hi'
        exact hi'
    · intro k hk
      exact (rest k (fun h => hk (List.mem_cons_of_mem _ h))).trans
        (fr _ (fun e => hk (List.mem_cons.mpr (.inl e))))

#print axioms applied
end FullImage
end AspisE2E.PortH.L5.Sat
