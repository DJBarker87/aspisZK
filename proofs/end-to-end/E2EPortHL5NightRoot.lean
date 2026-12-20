import E2EPortHL5NightObserved

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.L5.Sat.Nine.Input
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Payment AspisRefine.BorrowFix1
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisE2E.PortH.G3 AspisE2E.PortH.M1

variable {n : Nine} {x : Input n} {data : Slice U8} {y : x.Images data}

private theorem invokes_writes (images : List FullImage) :
    invokes (images.map FullImage.record) = [] := by
  induction images with
  | nil => rfl
  | cons j js ih =>
    change invokes (js.map FullImage.record) = []
    exact ih

private theorem invokes_entries (b : Batch) (fs : List Fixture) :
    invokes (b.entries fs) = fs.map (fun f => Sum.inl (f.recOA (b.infos f) (b.seeds f))) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change Sum.inl (f.recOA (b.infos f) (b.seeds f)) :: invokes (b.entries fs) =
      Sum.inl (f.recOA (b.infos f) (b.seeds f)) ::
        fs.map (fun g => Sum.inl (g.recOA (b.infos g) (b.seeds g)))
    rw [ih]

/-- Project the translated initializer log to the nine immediate CPI
records. The nine direct writes consume no child index. -/
theorem Outputs.framed_invokes (z : Outputs y) (frames : InvokeRecord RS → FrameData) :
    (invokes z.log).map (frameInvoke frames) = n.jobs.map (n.batch.framedCreate frames) := by
  unfold log invokes
  rw [List.filterMap_append]
  change (invokes (n.batch.entries n.jobs) ++ invokes (z.images.map FullImage.record)).map
    (frameInvoke frames) = _
  rw [invokes_writes, List.append_nil, invokes_entries, List.map_map]
  rfl

private theorem slot_for_job {f : Fixture} (hf : f ∈ n.jobs) :
    ∃ idx seed a, n.Selected x.accounts x.pa x.sy x.cells idx seed f a := by
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨_, _, _, x.masterInput⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    obtain ⟨i, hi, hik⟩ := List.mem_iff_getElem.mp hk
    have h8 : i < 8 := n.eight ▸ hi
    have he : n.atLane ⟨i, h8⟩ = n.lane k := by
      unfold atLane
      rw [hik]
    exact ⟨_, _, _, he ▸ x.laneInput ⟨i, h8⟩⟩

/-- For one valid root with aligned source calls and direct writes after
its CPIs, derive the signed-fold observations used by the initializer.
The caller supplies the reached raw invocation, signed effect, readback
contract and balance check for each matched occurrence. -/
theorem Outputs.observed_of_root (z : Outputs y)
    {atom invoke} {ix accounts signers before after success body}
    (hr : x.root = .call ix accounts signers before after success body)
    (hv : x.root.Valid atom invoke)
    (frames : InvokeRecord RS → FrameData)
    (hmatch : rootChildren x.root = (invokes z.log).map (frameInvoke frames))
    (horder : ∃ suffix, directSteps body = directCalls22 body ++ suffix)
    (sg : SignedInvocationPostState)
    (hlocal : ∀ (i : Nat) f, n.jobs[i]? = some f →
      let child := n.batch.framedCreate frames f
      ReachedCall (rootChildren x.root) i f.ix (n.infos f) child →
      solana_program.program.invoke_signed f.ix (n.infos f) (n.seeds f) = .ok (.Ok ()) ∧
      child.post = sg f.ix (n.infos f) (n.seeds f) child.pre ∧
      AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyStateAt
        (fun _ => account_write.invoke_signed_copy_owner_and_account_v1)
        (rootChildren x.root) i f.ix (n.infos f) (n.seeds f) 0#usize 1#usize child ∧
      f.instructionBalance child.post = f.instructionBalance child.pre) :
    n.batch.ObservedCreates sg x.root.pre n.jobs := by
  have hchildren := hmatch.trans (z.framed_invokes frames)
  obtain ⟨suffix, hsuffix⟩ := horder
  have hv' := hr ▸ hv
  obtain ⟨middle, ht⟩ := rootChildren_thread hv' hsuffix
  have ht' : Thread21 (n.jobs.map (n.batch.framedCreate frames)) x.root.pre middle := by
    rw [← hchildren, hr]
    exact ht
  apply n.batch.observed_of_thread ht'
  intro i f hi
  have hreach := n.batch.reached_of_match hchildren hi
  obtain ⟨hinvoke, hpost, hread, hbalance⟩ := hlocal i f hi hreach
  have hmem := List.mem_of_getElem? hi
  obtain ⟨idx, seed, a, hs⟩ := slot_for_job (x := x) hmem
  have hcopy := slot_copy_of_reached hmem hs hreach hread hpost
  rw [← hpost] at hcopy
  exact ⟨hinvoke, hpost, hcopy, hbalance⟩

#print axioms Outputs.framed_invokes
#print axioms Outputs.observed_of_root
end AspisE2E.PortH.L5.Sat.Nine.Input
