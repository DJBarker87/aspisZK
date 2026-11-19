import AspisRR163Projection

set_option autoImplicit false
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance

theorem prefix_owner_bound (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (fresh : Round95.InstancePerCall calls)
    (structured : ∀ v ∈ calls, Round68.RunSavesStructured v.call.privateRun)
    (tail : List (Invocation SRun)) (split : calls = f.beforeCalls ++ tail)
    (id : CommitmentId) : Round71.k f.beforeCalls f.beforeCalls.length id ≤ 1 := by
  apply Round156.k_le_one _ (Round156.instance_prefix _ tail (by rw [← split]; exact fresh))
  intro v mem
  apply structured v
  rw [split]
  exact List.mem_append_left _ mem

theorem trace_owner_bound {O : Type} (H : Bytes → State) (P : Trace SRun O)
    (fresh : Round95.InstancePerCall (run H P).2.2.2)
    (structured : ∀ v ∈ (run H P).2.2.2, Round68.RunSavesStructured v.call.privateRun)
    (f : Round72.QueryCut) (mem : f ∈ Round72.cuts H P [] []) (id : CommitmentId) :
    Round71.k f.beforeCalls f.beforeCalls.length id ≤ 1 := by
  obtain ⟨tail,split⟩ := (Round72.cut_prefix H P [] [] f mem).2
  have whole : (run H P).2.2.2 = f.beforeCalls ++ tail := by simpa only [List.nil_append] using split
  exact prefix_owner_bound (run H P).2.2.2 f fresh structured tail whole id

#print axioms trace_owner_bound
#print axioms prefix_owner_bound
end AspisRR.Round163
