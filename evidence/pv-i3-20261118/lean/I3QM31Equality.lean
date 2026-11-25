import I3CanonicalInjectivity
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem qm31_ne_self (q : aspis_core.field.QM31) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q q=ok false := by
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31,
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,lift,bind_tc_eq,bind_ok]

theorem qm31_ne_decode_false (a b : aspis_core.field.QM31) (ca : CanonQM31 a) (cb : CanonQM31 b)
    (he : absQM31 a=absQM31 b) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b=ok false := by
  rw [qm31_decode_injective a b ca cb he]
  exact qm31_ne_self b

#print axioms qm31_ne_self
#print axioms qm31_ne_decode_false
end I3
