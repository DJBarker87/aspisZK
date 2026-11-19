import AspisRR163Projection

set_option autoImplicit false
namespace AspisRR.Round163
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance

theorem prefix_owner_bound (calls : List (Invocation SRun)) (f : Round72.QueryCut)
    (instance : Round95.InstancePerCall calls)
    (structured : ∀ v ∈ calls, Round68.RunSavesStructured v.call.privateRun)
    (tail : List (Invocation SRun)) (split : calls = f.beforeCalls ++ tail)
    (id : CommitmentId) : Round71.k f.beforeCalls f.beforeCalls.length id ≤ 1 := by
  apply Round156.k_le_one _ (Round156.instance_prefix _ tail (by rw [← split]; exact instance))
  intro v mem
  apply structured v
  rw [split]
  exact List.mem_append_left _ mem

#print axioms prefix_owner_bound
end AspisRR.Round163
