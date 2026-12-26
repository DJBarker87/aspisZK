import CommitC1C2Refine
import Adaptive

noncomputable section
namespace V2.Coupling
open Aeneas Aeneas.Std AspisV2Prover f5w24_prover
open ProverRefine4
set_option autoImplicit false

structure Tables where
  lo : SharedLoPoints
  hi : SharedLoPoints
  readyLo : SharedLoPoints.new 1024#usize = .ok (.Ok lo)
  readyHi : SharedLoPoints.new 256#usize = .ok (.Ok hi)
  invLo : SharedLoPointsInv 1024 lo
  invHi : SharedLoPointsInv 256 hi

def setup (rev : U32ReverseBitsExactSpec) : Tables := by
  let l := shared_lo_points_new_refines rev 1024#usize (.inr rfl)
  let h := shared_lo_points_new_refines rev 256#usize (.inl rfl)
  exact ⟨l.choose,h.choose,l.choose_spec.1,h.choose_spec.1,l.choose_spec.2,h.choose_spec.2⟩

#print axioms setup
end V2.Coupling
