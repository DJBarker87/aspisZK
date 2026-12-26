import Ordinary
import P4.Blocks

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

def sampleBasis : Fin (p^5) ≃ F :=
  (finFunctionFinEquiv (n := 5) (m := p)).symm.trans
    ((Equiv.piCongrRight (fun _ : Fin 5 => (ZMod.finEquiv p).toEquiv)).trans Payload.quinticBasis.symm)

theorem basis_digits (t : Quintic) (can : CanonF t) :
    (sampleBasis.symm (absF t)).val = digits t := by
  have e (x : U32) (h : CanonM31 x) : ((ZMod.finEquiv p).symm (absM31 x)).val = x.val := by
    change (absM31 x).val = x.val
    rw [absM31,ZMod.val_natCast,Nat.mod_eq_of_lt h]
  obtain ⟨h0,h1,h2,h3,h4⟩ := can
  change (finFunctionFinEquiv (n := 5) (m := p)
    (fun i => (ZMod.finEquiv p).symm (Payload.quinticBasis (absF t) i))).val = _
  rw [coordinates,finFunctionFinEquiv_apply]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.reduceAdd,Finset.univ_eq_empty,
    Finset.sum_empty,e _ h0,e _ h1,e _ h2,e _ h3,e _ h4,digits]
  ring

theorem ordinary_reduce (b : Block) :
    ∃ t, ordinary_sample_f b = Result.ok t ∧ CanonF t ∧ absF t = RO.reduce sampleBasis (value b) := by
  obtain ⟨t,r,c,e⟩ := ordinary_mod b
  refine ⟨t,r,c,sampleBasis.symm.injective ?_⟩
  rw [RO.reduce,Equiv.symm_apply_apply]
  exact Fin.ext ((basis_digits t c).trans e)

#print axioms basis_digits
#print axioms ordinary_reduce
end
end V2.Refine
