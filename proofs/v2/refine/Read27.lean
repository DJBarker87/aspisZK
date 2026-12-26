import Reseed
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

open V2.Sound.RO.Exchange.Strict

theorem read27 {N : ℕ} (t : Trace) (j : Script N) (x claims : Bytes) (stops : Stops)
    (state d next z : Digest) (f : Bytes)
    (fr : frameBytes x claims 27 = some f)
    (read : input t (j (stageOf 27).1 (stageOf 27).2).pos = octets state ++ f)
    (absorb : t.lookup (octets state ++ f) = some d)
    (seen : ∀ i : Fin 3, ∀ n ≤ (stops.outside i).val,
        presentHash t d [1,i.val.toUInt8,n.toUInt8] = true)
    (out : advance t d (2 :: List.ofFn (fun i => (stops.outside i).val.toUInt8)) = some next)
    (seed : t.lookup (reseed ++ octets next) = some z) :
    step t j x claims stops state 27 = some z := by
  simp only [Sequential.step,fr,Option.bind_eq_bind,Option.bind_some,read,guard,↓reduceIte,
    Option.pure_def,absorb,squeezeRow,show (27:ℕ) ≠ 34 by decide,ite_eq_left seen,out,seed]

#print axioms read27
end
end V2.Refine
