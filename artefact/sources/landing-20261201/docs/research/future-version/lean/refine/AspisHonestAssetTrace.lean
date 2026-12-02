import AspisHonestTraceRegions
import AspisHonestSpend
import R0P.Asset

/-! Asset binding for the existing positive spend, composed with the four
constructed trace regions. This is still independent of digest/copy linkage. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestAssetTrace
open R0P
abbrev K := HonestSpend.M31

def seed (d : HonestSpend.Data) : Trace K := fun c b =>
  if c.val = 1 ∧ (b.val = 44 ∨ b.val = 508) then d.asset else 0

def trace (d : HonestSpend.Data) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) : Trace K :=
  HonestTraceRegions.trace (HonestSpend.statement d) (seed d) cur path

theorem asset_cells (d : HonestSpend.Data) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) :
    trace d cur path 1 44 = d.asset ∧ trace d cur path 1 508 = d.asset := by
  have hv : (HonestSpend.statement d).variant = .withdrawal := rfl
  simp [trace, HonestTraceRegions.trace, HonestScheduleTrace.trace,
    HonestPoseidonTrace.fill, HonestScheduleTrace.seed, HonestPathTrace.fill,
    HonestValueTrace.putValues, ScheduleAbsorbs, seed, hv]

theorem asset_holds (d : HonestSpend.Data) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) :
    Holds assetFamily (HonestSpend.statement d) (trace d cur path) := by
  rw [asset_holds_iff]
  refine ⟨(asset_cells d cur path).1, (asset_cells d cur path).2, ?_, ?_⟩
  · intro h
    change Variant.withdrawal = Variant.privateTransfer at h
    cases h
  · intro _ amount hr
    change some 1 = some amount at hr
    have he : amount = 1 := (Option.some.inj hr).symm
    subst amount
    change HonestTraceRegions.trace _ _ _ _ 10 1010 = 1
    rw [HonestTraceRegions.late_read _ _ _ _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]

theorem five_families (d : HonestSpend.Data) (cur : Fin 24 → Digest K)
    (path : Fin 24 → Bool × Digest K) :
    Holds valueFamily (HonestSpend.statement d) (trace d cur path) ∧
    Holds pathFamily (HonestSpend.statement d) (trace d cur path) ∧
    Holds scheduleFamily (HonestSpend.statement d) (trace d cur path) ∧
    Holds poseidonScalarFamily (HonestSpend.statement d) (trace d cur path) ∧
    Holds assetFamily (HonestSpend.statement d) (trace d cur path) :=
  ⟨HonestTraceRegions.value_holds _ _ _ _ rfl, HonestTraceRegions.path_holds _ _ _ _,
   HonestTraceRegions.schedule_holds _ _ _ _, HonestTraceRegions.poseidon_holds _ _ _ _,
   asset_holds d cur path⟩

#print axioms asset_cells
#print axioms asset_holds
#print axioms five_families
end AspisRefine.HonestAssetTrace
