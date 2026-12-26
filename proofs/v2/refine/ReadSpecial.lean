import Affine
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic
open V2.Sound.RO.Exchange.Strict

theorem reader_step {N : ℕ} (t : Trace) (j : Script N) (x claims : Bytes) (stops : Stops)
    (row : ℕ) (state d next : Digest) (f : Bytes)
    (fr : frameBytes x claims row = some f)
    (read : input t (j (stageOf row).1 (stageOf row).2).pos = octets state ++ f)
    (absorb : t.lookup (octets state ++ f) = some d)
    (endRow : squeezeRow t stops row d = some next) :
    step t j x claims stops state row = some next := by
  simp only [Sequential.step,fr,Option.bind_eq_bind,Option.bind_some,read,guard,↓reduceIte,
    Option.pure_def,absorb,endRow]

theorem reader_affine (t : Trace) (stops : Stops) (d next : Digest)
    (seen : ∀ i : Fin 29, ∀ j : Fin 2, presentHash t d [1,(i.val+1).toUInt8,j.val.toUInt8] = true)
    (adv : advance t d [2] = some next) :
    squeezeRow t stops 30 d = some next := by
  simp only [squeezeRow,show (30:ℕ) ≠ 34 by decide,show (30:ℕ) ≠ 27 by decide,↓reduceIte,
    guard,ite_eq_left seen,Option.pure_def,Option.bind_eq_bind,Option.bind_some,adv]

#print axioms reader_step
#print axioms reader_affine
end
end V2.Refine
