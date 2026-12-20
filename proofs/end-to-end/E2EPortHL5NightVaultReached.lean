import E2EPortHL5NightVaultTrace
import E2EPortHL5NightRoot

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisE2E.F16Audit
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

/-- Recover the full physical entry record from the three vault entry views.
The empty-data part is the entry cell's bytes. -/
theorem fresh_vault_entry (owner : x.va.owner = n.sys)
    (zero : solana_account_info.AccountInfo.impl.lamports x.va = .ok 0#u64)
    (noBytes : (x.cells x.va.data).val = []) : x.root.pre x.va.key = empty n.sys := by
  have ho := (x.owners _ _ x.vaAt).symm.trans owner
  have hl := (x.carried x.va _ zero).trans (x.entryLam _ _ x.vaAt)
  have hd := (congrArg (fun s : Slice U8 => s.val) (x.entryData _ _ x.vaAt)).symm.trans noBytes
  have hvec : (x.root.pre x.va.key).copied_data = emptyVecU8 := by
    apply alloc.vec.Vec.ext
    rw [← vec_deref_val, hd]
    rfl
  generalize x.root.pre x.va.key = record at ho hl hvec ⊢
  cases record
  simp_all [empty]

def freshVaultChild (frames : InvokeRecord RS → FrameData) (bump : U8)
    (bytes : alloc.vec.Vec U8) (minimum : U64) : Execution21 :=
  frameInvoke frames (.inl (x.freshVaultRecord bump bytes minimum))

private theorem noImageInvocations (images : List FullImage) :
    invokes (images.map FullImage.record : List (Entry RS)) = [] := by
  induction images with
  | nil => rfl
  | cons im rest ih =>
    change invokes (rest.map FullImage.record : List (Entry RS)) = []
    exact ih

theorem Outputs.freshVaultInvokes (z : Outputs y) (frames : InvokeRecord RS → FrameData)
    (bump : U8) (bytes : alloc.vec.Vec U8) (minimum : U64) :
    (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames) =
      n.jobs.map (n.batch.framedCreate frames) ++
        [freshVaultChild (x := x) frames bump bytes minimum] := by
  have h := z.framed_invokes frames
  unfold Outputs.log invokes at h
  rw [List.filterMap_append] at h
  change (invokes (n.batch.entries n.jobs) ++
    invokes (z.images.map FullImage.record)).map (frameInvoke frames) = _ at h
  rw [noImageInvocations, List.append_nil] at h
  simp only [Outputs.freshVaultLog, freshVaultEntries, invokes, List.filterMap_append,
    List.map_append]
  change (invokes (n.batch.entries n.jobs)).map (frameInvoke frames) ++
    [freshVaultChild (x := x) frames bump bytes minimum] ++
    (invokes (z.images.map FullImage.record)).map (frameInvoke frames) = _
  rw [noImageInvocations, List.map_nil, List.append_nil, h]

private theorem thread_last (front : List Execution21) (last : Execution21)
    {start finish : PhysicalAccountState}
    (ht : Thread21 (front ++ [last]) start finish) : Thread21 front start last.pre := by
  induction front generalizing start with
  | nil =>
    cases ht with
    | cons _ _ _ _ hpre _ => exact hpre ▸ Thread21.nil last.pre
  | cons a rest ih =>
    cases ht with
    | cons _ _ _ _ hpre hs => exact Thread21.cons a rest start last.pre hpre (ih hs)

/-- Align the signed vault record with the reached tenth child. A single
valid root supplies the nine predecessors and the vault's pre-state link. -/
theorem Outputs.freshVaultReached (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke)
    (frames : InvokeRecord RS → FrameData) {bump : U8} {bytes : alloc.vec.Vec U8} {minimum : U64}
    (hmatch : rootChildren x.root =
      (invokes (z.freshVaultLog bump bytes minimum)).map (frameInvoke frames))
    (horder : ∃ suffix, directSteps body = directCalls22 body ++ suffix) :
    let child := freshVaultChild (x := x) frames bump bytes minimum
    ReachedCall (rootChildren x.root) n.jobs.length (n.batch.vaultIx x.va.key bytes)
      (accountArgs x.pa x.va x.sy) child ∧
    Thread21 (n.jobs.map (n.batch.framedCreate frames)) x.root.pre child.pre := by
  dsimp only
  let child := freshVaultChild (x := x) frames bump bytes minimum
  have hchildren := hmatch.trans (z.freshVaultInvokes frames bump bytes minimum)
  refine ⟨⟨?_, ⟨_, _, _, _, rfl⟩⟩, ?_⟩
  · rw [hchildren, List.getElem?_append_right (by simp)]
    simp only [List.length_map, Nat.sub_self]
    rfl
  · obtain ⟨suffix, hsuffix⟩ := horder
    obtain ⟨finish, ht⟩ := rootChildren_thread (hr ▸ hv) hsuffix
    have ht' : Thread21 (rootChildren x.root) x.root.pre finish := by
      rw [hr]
      exact ht
    rw [hchildren] at ht'
    exact thread_last _ child ht'

#print axioms fresh_vault_entry
#print axioms Outputs.freshVaultInvokes
#print axioms Outputs.freshVaultReached

end AspisE2E.PortH.L5.Sat.Nine.Input
