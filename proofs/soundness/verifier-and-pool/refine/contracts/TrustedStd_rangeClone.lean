import AspisDig

/-! TrustedStd / Range<usize>::clone (verifier trust map d634ff96a62).
Pinned rustc 1.100.0-nightly (923c95cdf 2026-09-16), library/core/src/ops/range.rs
lines 83–93 derives Clone for the two fields start/end. For usize, cloning
each field is identity. Contract hypothesis only; no new axiom.
Source SHA256: 5d791bd2ee8997e93ac72c35db831815d9acbb7aed05cd1539799b7677a13d20. -/
set_option autoImplicit false
namespace AspisX1
open Aeneas Aeneas.Std

def _root_.AspisContracts.TrustedStd.rangeClone : Prop :=
  ∀ r : core.ops.range.Range Usize,
    core.ops.range.Range.Insts.CoreCloneClone.clone core.clone.CloneUsize r = .ok r

#print axioms AspisContracts.TrustedStd.rangeClone
end AspisX1
