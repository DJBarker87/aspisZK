import I3PreparedChannelReuse
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open I3SumProducts
set_option backward.isDefEq.respectTransparency false

theorem prepared_channels (p : aspis_core.field.PreparedQm31Multiplier) (v : QM31Exact) (hp : PreparedQ p v) :
    CanonicalChannelMatrix p.components ∧ ∀ r, r < 3 → ∀ c, c < 3 →
      ((channelM31 p.components r c).val : M31Exact)=exactCMChannel (exactQMComponent v r) c := by
  have hr : ∀ r, r < 3 → PreparedC p.components[r]! (exactQMComponent v r) := by
    intro r h
    interval_cases r
    · simpa only [exactQMComponent,ite_true] using hp.1
    · simpa only [exactQMComponent,show ¬(1=0) from by decide,ite_false,ite_true] using hp.2.1
    · simpa only [exactQMComponent,show ¬(2=0) from by decide,show ¬(2=1) from by decide,ite_false] using hp.2.2
  constructor
  · intro r h c hc
    have hpr := (hr r h).1
    have hcanon : CanonM31 (p.components[r]!)[c]! := by
      simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonM31 _ hpr c
        (by simp only [Array.property,show (3#usize).val=3 from rfl]; exact hc)
    simpa only [channelM31,Array.getElem!_Nat_eq,CanonM31,P,CanonicalRawM31] using hcanon
  · intro r h c hc
    obtain ⟨_,h0,h1,h2⟩ := hr r h
    interval_cases c
    · simpa only [channelM31,Array.getElem!_Nat_eq,exactCMChannel,ite_true,absM31] using h0
    · simpa only [channelM31,Array.getElem!_Nat_eq,exactCMChannel,show ¬(1=0) from by decide,ite_false,ite_true,absM31] using h1
    · simpa only [channelM31,Array.getElem!_Nat_eq,exactCMChannel,show ¬(2=0) from by decide,show ¬(2=1) from by decide,ite_false,absM31] using h2

theorem prepare_right_components (q : aspis_core.field.QM31) (sum : aspis_core.field.CM31) (m0 m1 m2 : U32)
    (hs : aspis_core.field.CM31.add q.c0 q.c1=ok sum)
    (h0 : aspis_core.field.M31.add q.c0.a q.c0.b=ok m0)
    (h1 : aspis_core.field.M31.add q.c1.a q.c1.b=ok m1)
    (h2 : aspis_core.field.M31.add sum.a sum.b=ok m2) :
    aspis_core.field.PreparedQm31Multiplier.new q=ok ⟨generatedComponentMatrix q sum m0 m1 m2⟩ := by
  simp only [aspis_core.field.PreparedQm31Multiplier.new,
    aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call,
    h0,h1,hs,h2,bind_ok,generatedComponentMatrix]

#print axioms prepared_channels
#print axioms prepare_right_components
end I3
