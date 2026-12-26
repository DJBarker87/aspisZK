import RetryLoop
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

theorem outside_first {H : Bytes → Block} {d : Block} {k c : U8} {u : QuinticCirclePoint}
    (ok : First H d k 0 c u) (probe : Fin 16 → Option Digest)
    (seen : ∀ i : Fin 16, i.val ≤ c.val → probe i = some (value (H (attemptKey d k i.val)))) :
    Partial.outside Record.excluded (RO.reduce sampleBasis) 16 probe =
      some ⟨parameter H d k c.val,ok.2.2.2.1⟩ :=
  outside_prefix Record.excluded (RO.reduce sampleBasis) (fun n => value (H (attemptKey d k n)))
    c.val ok.2.2.2.1 0 16 ok.1 (by rw [Nat.zero_add]; exact ok.2.1) ok.2.2.1 probe
    (fun i => by rw [Nat.zero_add]; exact seen i)

def attempts (d : Block) (k : U8) (n : ℕ) :=
  (List.range n).map (attemptKey d k)

theorem outside_log (H : Bytes → Block) (d : Block) (k c : U8) (u : QuinticCirclePoint)
    (ok : First H d k 0 c u) (keys : List Bytes)
    (logged : ∀ a ∈ attempts d k (c.val+1), a ∈ keys) :
    Partial.outside Record.excluded (RO.reduce sampleBasis) 16
      (fun i => (keys.map (event H)).lookup (attemptKey d k i.val)) =
      some ⟨parameter H d k c.val,ok.2.2.2.1⟩ :=
  outside_first ok _ (fun i hi => lookup_event H keys _ (logged _
    (List.mem_map.mpr ⟨i.val,List.mem_range.mpr (by omega),rfl⟩)))

#print axioms outside_first
#print axioms outside_log
end
end V2.Refine
