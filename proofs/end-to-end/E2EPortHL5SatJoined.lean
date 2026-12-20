import E2EPortHL5SatFit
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

open AspisRefine.State.MarkerFold33
open AspisE2E.PortH AspisE2E.OracleRow AspisRefine.Pool.InvocationEnv7.PortS AspisX2.PortS
variable {w : WriteDataPostState} (hw : AspisContracts.AccountWriteBoundary.poolWriteData w)
  (u v : InvocationPostState) (sg : SignedInvocationPostState)

namespace FullImage
include hw

theorem faithful (j : FullImage) (s : PhysicalAccountState) (h : j.Fits s) :
    w j.acc 0#usize j.dim j.bytes.to_slice s = j.put s := by
  have len : j.dim.val - (0#usize).val = j.bytes.to_slice.val.length := by
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]
  have h1 := hw _ _ _ _ s (Nat.zero_le _) len (le_of_eq h.symm) j.success
  have h2 := concreteWritePost_poolWriteData _ _ _ _ s (Nat.zero_le _) len (le_of_eq h.symm) j.success
  have ext : ∀ a b : account_write.AccountCopyV1, a.copied_owner = b.copied_owner →
      a.copied_lamports = b.copied_lamports → a.copied_data.deref.val = b.copied_data.deref.val →
      a = b := by
    intro a b ho hl hd
    rw [vec_deref_val, vec_deref_val] at hd
    have he := alloc.vec.Vec.ext _ _ hd
    cases a; cases b
    simp only at ho hl he
    congr
  funext k
  by_cases hk : k = j.acc.key
  · subst k
    exact ext _ _ (h1.1.trans h2.1.symm) (h1.2.1.trans h2.2.1.symm) (h1.2.2.1.trans h2.2.2.1.symm)
  · exact (h1.2.2.2 _ hk).trans (h2.2.2.2 _ hk).symm

theorem faithful_run (s : PhysicalAccountState) (js : List FullImage)
    (hd : (js.map key).Nodup) (hf : ∀ j ∈ js, j.Fits s) (other : SignedInvocationPostState) :
    fold u sg v w s (js.map record) = run other s js := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have hj := hf j (List.mem_cons_self ..)
    have fr := (j.replace s hj).2
    change fold u sg v w (w j.acc 0#usize j.dim j.bytes.to_slice s) (js.map record) =
      run other (j.put s) js
    rw [j.faithful hw s hj]
    apply ih _ ht
    intro i hi
    unfold Fits
    rw [fr _ (fun e => hn (List.mem_map.mpr ⟨i, hi, e⟩))]
    exact hf i (List.mem_cons_of_mem _ hi)

end FullImage

namespace Batch
variable (b : Batch)

/-- Agreement only on the signed SDK calls at the paid prefixes of this batch. -/
def Agrees (s : PhysicalAccountState) (fs : List Fixture) : Prop :=
  ∀ pre f rest, fs = pre ++ f :: rest →
    sg f.ix (b.infos f) (b.seeds f) (b.run s pre) =
      b.signed f.ix (b.infos f) (b.seeds f) (b.run s pre)

theorem agree_run (s : PhysicalAccountState) (fs : List Fixture)
    (ha : b.Agrees sg s fs) :
    fold u sg v w s (b.entries fs) = b.run s fs := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    have he : sg f.ix (b.infos f) (b.seeds f) s = b.signed f.ix (b.infos f) (b.seeds f) s :=
      ha [] f rest rfl
    change fold u sg v w (sg f.ix (b.infos f) (b.seeds f) s) (b.entries rest) =
      b.run (b.signed f.ix (b.infos f) (b.seeds f) s) rest
    rw [he]
    apply ih
    intro pre g tail h
    exact ha (f :: pre) g tail (by rw [h]; rfl)

end Batch
namespace Nine.Input.Outputs
variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data} (z : Outputs y)
    (p : x.Addresses) (sp : TerminalSpec) (env : InvocationSyscalls7)

include hw p in
theorem joined (ho : Outer (x := x) (data := data) env) (lp : TransferLamportsPostState)
    (hs : x.root.RootSuccess)
    (hf : RuntimeFaithfulPool33S sp env n.pool x.accounts data u sg v w lp x.root)
    (ha : n.batch.Agrees sg x.root.pre n.jobs) :
    x.root.post = z.post := by
  have h := hf hs _ (z.process p sp env ho)
  unfold Endpoint32 at h
  rw [fold32_map_liftEntry30] at h
  have hd : (z.images.map FullImage.key).Nodup := by rw [z.targets]; exact x.ready.distinct
  unfold log at h
  rw [fold_append, n.batch.agree_run u v sg _ _ ha] at h
  unfold post log
  rw [fold_append, h]
  exact FullImage.faithful_run hw u v sg _ _ hd z.fitAll _

#print axioms joined
end Nine.Input.Outputs
end AspisE2E.PortH.L5.Sat
