import R2LAttemptCGuardRawRanks
import GuardModelDefs

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Exact list membership, retaining the private pivot exclusion. -/
theorem guard_model_private_member (r : Fin 1024) :
    r ∈ PTOP.GuardModel.privateRows ↔ r.val<1023 := by
  simp only [PTOP.GuardModel.privateRows,List.mem_filter,List.mem_finRange,
    decide_eq_true_eq,true_and]

theorem guard_model_eligible_member (lane : Fin 16) (r : Fin 1024) :
    r ∈ PTOP.GuardModel.eligibleRows lane ↔
      r.val<1023 ∧ PTOP.TraceLinkP.eligible r.val lane.val := by
  simp only [PTOP.GuardModel.eligibleRows,List.mem_filter,guard_model_private_member,
    decide_eq_true_eq]

/-- Set transport needs the actual balanced-row equation, rather than assuming
a rank equality. This is a conditional data transport, not the issued binding. -/
theorem guard_private_set_transport (raw : GuardRaw) (n : Usize)
    (rows : Fin 1024 → Fin n.val → M31Exact)
    (readback : ∀ (r : Usize) (hr : r.val<1024),
      guardPrivateVector raw n r=rows ⟨r.val,hr⟩) :
    guardNativePrivateSet raw n={v | v ∈ PTOP.GuardModel.privateRows.map rows} := by
  ext v
  constructor
  · rintro ⟨r,hr,hv⟩
    let s : Fin 1024 := ⟨r.val,by omega⟩
    have he : rows s=v := (readback r (by omega)).symm.trans hv
    exact List.mem_map.mpr ⟨s,(guard_model_private_member s).mpr hr,he⟩
  · intro hv
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hv
    have bound := (guard_model_private_member s).mp hs
    let r : Usize := Usize.ofNatCore s.val (by scalar_tac)
    have rval : r.val=s.val := by simp only [r,Usize.ofNatCore_val_eq]
    refine ⟨r,by rw [rval];exact bound,?_⟩
    rw [readback r (by rw [rval];exact s.isLt)]
    have same : (⟨r.val,by rw [rval];exact s.isLt⟩ : Fin 1024)=s := Fin.ext rval
    simpa only [same] using he

/-- The eligible family has exactly the same range in native and model row
coordinates; no populated column or model row is omitted. -/
theorem guard_lane_set_transport (raw : GuardRaw) (n lane : Usize) (hl : lane.val<16)
    (rows : Fin 1024 → Fin n.val → M31Exact)
    (readback : ∀ (r : Usize) (hr : r.val<1024),
      guardPrivateVector raw n r=rows ⟨r.val,hr⟩) :
    guardNativeLaneSet raw lane n={v | v ∈ (PTOP.GuardModel.eligibleRows ⟨lane.val,hl⟩).map rows} := by
  ext v
  constructor
  · rintro ⟨r,hr,eligible,hv⟩
    let s : Fin 1024 := ⟨r.val,by omega⟩
    have he : rows s=v := (readback r (by omega)).symm.trans hv
    exact List.mem_map.mpr ⟨s,(guard_model_eligible_member ⟨lane.val,hl⟩ s).mpr ⟨hr,eligible⟩,he⟩
  · intro hv
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hv
    obtain ⟨bound,eligible⟩ := (guard_model_eligible_member ⟨lane.val,hl⟩ s).mp hs
    let r : Usize := Usize.ofNatCore s.val (by scalar_tac)
    have rval : r.val=s.val := by simp only [r,Usize.ofNatCore_val_eq]
    refine ⟨r,by rw [rval];exact bound,by rw [rval];exact eligible,?_⟩
    rw [readback r (by rw [rval];exact s.isLt)]
    have same : (⟨r.val,by rw [rval];exact s.isLt⟩ : Fin 1024)=s := Fin.ext rval
    simpa only [same] using he

#print axioms guard_model_private_member
#print axioms guard_model_eligible_member
#print axioms guard_private_set_transport
#print axioms guard_lane_set_transport
end PTOP.R2L.C
end
