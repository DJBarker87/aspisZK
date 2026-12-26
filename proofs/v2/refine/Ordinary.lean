import SampleRead
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

set_option maxRecDepth 4096 in
theorem sample_bytes (b : Block) :
    ordinary_sample_f b = Result.ok (sampleWords (rawWords b)) := by
  obtain ⟨s0,y0,e0,f0,v0⟩ := raw_read b 0#usize 4#usize (by decide) (by decide)
  obtain ⟨s1,y1,e1,f1,v1⟩ := raw_read b 4#usize 8#usize (by decide) (by decide)
  obtain ⟨s2,y2,e2,f2,v2⟩ := raw_read b 8#usize 12#usize (by decide) (by decide)
  obtain ⟨s3,y3,e3,f3,v3⟩ := raw_read b 12#usize 16#usize (by decide) (by decide)
  obtain ⟨s4,y4,e4,f4,v4⟩ := raw_read b 16#usize 20#usize (by decide) (by decide)
  obtain ⟨s5,y5,e5,f5,v5⟩ := raw_read b 20#usize 24#usize (by decide) (by decide)
  obtain ⟨s6,y6,e6,f6,v6⟩ := raw_read b 24#usize 28#usize (by decide) (by decide)
  obtain ⟨s7,y7,e7,f7,v7⟩ := raw_read b 28#usize 32#usize (by decide) (by decide)
  have mask : ordinary_sample_f.M = P_U64 := by rw [ordinary_sample_f.M,P_U64]
  rw [ordinary_sample_f]
  simp only [bind_lift,bind_ok,core.result.Result.unwrap,mask,
    e0,f0,v0,
    e1,f1,v1,
    e2,f2,v2,
    e3,f3,v3,
    e4,f4,v4,
    e5,f5,v5,
    e6,f6,v6,
    e7,f7,v7]
  rfl

theorem ordinary_mod (b : Block) :
    ∃ t, ordinary_sample_f b = Result.ok t ∧ CanonF t ∧ digits t = (value b).val % p^5 := by
  rw [← raw_number]
  exact ⟨_,sample_bytes b,sample_mod _ (raw_small b)⟩

#print axioms sample_bytes
#print axioms ordinary_mod
end
end V2.Refine
