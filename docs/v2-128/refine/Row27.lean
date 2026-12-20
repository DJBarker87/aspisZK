import Read27
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

open V2.Sound.RO.Exchange.Strict

theorem step27 (H : Bytes → Block) (state : Block) (data : Slice U8)
    (x claims : Bytes) (fr : frameBytes x claims 27 = some ([0,187] ++ bytes data.val))
    (stops : Stops) (a b c : U8) (last : LastDraw stops a b c)
    (keys pre post : List Bytes) :
    let d := H (row27 state data)
    let next := H (stateKey d a b c)
    keys = post ++ seedKey next :: stateKey d a b c :: ((retries d a b c).reverse ++ row27 state data :: pre) →
    ∀ j : Script keys.length, (j (stageOf 27).1 (stageOf 27).2).pos.val = pre.length →
      step (keys.map (event H)) j x claims stops (value state) 27 =
        some (value (H (seedKey next))) := by
  intro d next order j hj
  have i := slot_input H keys (row27 state data) pre
    (post ++ [seedKey next,stateKey d a b c] ++ (retries d a b c).reverse)
    (by simp [order]) _ hj
  have absorb := lookup_event H keys (row27 state data) (by rw [order]; simp)
  have test := retry_present H d a b c keys (by intro k hk; rw [order]; simp [hk]) stops last
  have out := lookup_event H keys (stateKey d a b c) (by rw [order]; simp)
  have seed := lookup_event H keys (seedKey next) (by rw [order]; simp)
  have counters : List.ofFn (fun i => (stops.outside i).val.toUInt8) = [byte a,byte b,byte c] := by
    simp [List.ofFn_succ,last.1,last.2.1,last.2.2,byte]
  have key : octets (value state) ++ ([0,187] ++ bytes data.val) = row27 state data :=
    (List.append_assoc ..).symm
  refine read27 _ _ _ _ _ _ (value d) (value next) _ _ fr (i.trans key.symm)
    (by rw [key]; exact absorb) test ?_ seed
  rw [counters]
  exact out

#print axioms step27
end
end V2.Refine
