import ParseShape
import P9.Wire

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open AspisV2.aspis_r1_cost_probe.f5w24_format

def wireChecks (x : Bytes) :=
  V2.Sound.RO.Exchange.Strict.Sequential.format x ∧ wordsOK (slice x 8040 2080) 2080 ∧ wordsOK (slice x 10152 2800) 2800

theorem wire_checks (x : Bytes) : wireChecks x ↔ wireHead x ∧ scanned x := by
  constructor
  · rintro ⟨⟨len,head,opens⟩,a,b⟩
    refine ⟨⟨len,head⟩,a,b,?_⟩
    intro j _ hj
    simpa only [openWords,slice,List.drop_take,List.drop_drop,List.take_take,
      min_eq_left (show 672 ≤ 19488-928*j by omega),
      min_eq_left (show 160 ≤ 19488-(928*j+736) by omega),Nat.add_assoc] using opens j hj
  · rintro ⟨⟨len,head⟩,ok⟩
    exact ⟨⟨len,head,opening_words x ok⟩,ok.1,ok.2.1⟩

theorem wire_pass (b : Slice U8) :
    (parse_shape_f5 b = Result.ok (.Ok ()) ∧ canonical_scan_f5 b = Result.ok (.Ok ())) ↔
      wireChecks (bytes b.val) := by
  rw [wire_checks,parse_shape]
  split
  · rename_i head
    have bound := head.1
    rw [bytes_length] at bound
    rw [canonical_scan b (by omega)]
    split <;> simp_all
  · simp_all

#print axioms wire_checks
#print axioms wire_pass
end
end V2.Refine
