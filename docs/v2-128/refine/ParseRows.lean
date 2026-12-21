import ScriptSlots
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

end
end V2.Refine

namespace V2.Sound.RO.Exchange
noncomputable section
-- P5/Grammar.lean and P9/Wire.lean, with the same definitions as the reader.
def header : Bytes :=
  "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21".toUTF8.data.toList ++
    [0,245,7,0,0]

namespace Strict.Sequential
open scoped Classical
variable {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes) (stops : Stops)

def rows := List.range 28 ++ List.range' 30 6 ++ List.range' 49 7

def parseProof (pubBytes : Bytes) : Option Digest := do
  guard (pubBytes.length = 2037 ∧ format x)
  let key := header ++ pubBytes ++ slice x 16 32
  guard (input t (b .copy 0).pos = key)
  let init ← t.lookup key
  rows.foldlM (step t b x claims stops) init
end Strict.Sequential
end
end V2.Sound.RO.Exchange
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem parse_rows (H : Bytes → Block) (x claims : Bytes) (keys : List Bytes)
    (s : Stops) (j : Script keys.reverse.length) (init : Bytes) (last next : Block) (z : Digest)
    (valid : wireChecks x) (first : keys.head? = some init)
    (start : (j .copy 0).pos.val = 0)
    (early : (List.range' 0 27).foldlM (step (history H keys) j x claims s)
        (value (H init)) = some (value last))
    (middle : ((windows s).map Prod.fst).foldlM (step (history H keys) j x claims s)
        (value last) = some (value next))
    (finish : (List.range' 49 7).foldlM (step (history H keys) j x claims s)
        (value next) = some z)
    (pubBytes : Bytes) (size : pubBytes.length = 2037)
    (eq : init = Pin3Wire.pin3Header ++ pubBytes ++ slice x 16 32) :
    Pin3Wire.pin3ParseProof (history H keys) j x claims s pubBytes = some z := by
  obtain ⟨rest,e⟩ : ∃ rest, keys = init :: rest := by
    cases keys with
    | nil => simp at first
    | cons k rest => exact ⟨rest,by simp at first; rw [first]⟩
  have inp := slot_input H keys.reverse init [] rest.reverse (by simp [e]) _ start
  have look := lookup_event H keys.reverse init (by simp [e])
  have split : rows = (List.range' 0 27 ++ (windows s).map Prod.fst) ++ List.range' 49 7 := by
    rw [rows,show List.range 28 = List.range' 0 27 ++ [27] by decide,List.append_assoc
      (List.range' 0 27) [27]]
    rfl
  unfold history at *
  simp only [Pin3Wire.pin3ParseProof,← eq,guard,size,valid.1,inp,look,and_self,↓reduceIte,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,split,List.foldlM_append,early,middle,finish]

#print axioms parse_rows
end
end V2.Refine
