import TaggedParse
import LibraryUse
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_format
noncomputable section
open scoped Classical

def rowRecord (x : Bytes) (r : U8) :=
  slice x (recordOffset r.val) (5 + (tagged r).2.val)

def rowFrame (r : U8) (b : Bytes) := [0,(160+r.val).toUInt8] ++ b

theorem record_parts (x claims : Bytes) (r : U8) (hr : r.val ≤ 27) :
    (rowRecord x r).take 5 = slice x (recordOffset r.val) 5 ∧
    (rowRecord x r).drop 5 = pieces x claims r.val (tagged r).2.val := by
  simp only [rowRecord,Strict.Sequential.pieces,hr,↓reduceIte,slice,List.take_take,min_eq_left (Nat.le_add_right _ _),
    List.drop_take,List.drop_drop,Nat.add_sub_cancel_left,true_and]

theorem tagged_frame (x claims : Bytes) (r : U8) (hr : r.val ≤ 27)
    (valid : validRecord r (rowRecord x r))
    (can : r.val ≠ 4 → wordsOK ((rowRecord x r).drop 5) (tagged r).2.val) :
    frameBytes x claims r.val = some (rowFrame r (rowRecord x r)) := by
  obtain ⟨e,f⟩ := record_parts x claims r hr
  have h : ((rowRecord x r).drop 5).length = (tagged r).2.val := by
    rw [List.length_drop,valid.1,Nat.add_sub_cancel_left]
  have ok := valid.2
  unfold tagHeader at ok
  have eq := List.take_append_drop 5 (rowRecord x r)
  rw [ok] at eq
  have ne : r.val ≠ 33 := by omega
  simp only [frameBytes,shape_tagged r hr,Option.bind_eq_bind,Option.bind_some,← f,← e,ok,
    ne,↓reduceIte,h,implies_true,true_and,rowFrame]
  rw [ite_eq_left can,List.append_assoc,eq]

theorem parsed_frame (x claims : Bytes) (r : U8) (hr : r.val ≤ 27)
    (s : Slice U8) (hs : bytes s.val = rowRecord x r)
    (can : r.val ≠ 4 → wordsOK ((bytes s.val).drop 5) (tagged r).2.val) :
    (parse_record_f5 r s = Result.ok (.Err .Semantic) ∧ ¬validRecord r (bytes s.val)) ∨
    ∃ d, parse_record_f5 r s = Result.ok (.Ok d) ∧
      bytes d.val = pieces x claims r.val (tagged r).2.val ∧
      frameBytes x claims r.val = some (rowFrame r (bytes s.val)) := by
  have parse := parse_tagged r hr s
  split at parse
  · rename_i valid
    obtain ⟨d,run,eq⟩ := parse
    refine Or.inr ⟨d,run,?_,?_⟩
    · rw [eq,bytes,List.map_drop,← bytes,hs,(record_parts x claims r hr).2]
    · rw [hs] at valid can ⊢
      exact tagged_frame x claims r hr valid can
  · exact Or.inl ⟨parse,by assumption⟩

theorem last_key (x claims : Bytes) (s : Slice U8) (state : Block)
    (hs : bytes s.val = rowRecord x 27#u8) (valid : validRecord 27#u8 (bytes s.val))
    (can : wordsOK ((bytes s.val).drop 5) 2400) :
    ∃ frame, frameBytes x claims 27 = some frame ∧
      row27 state s = octets (value state) ++ frame := by
  rw [hs] at valid can
  refine ⟨_,tagged_frame x claims 27#u8 (by decide) valid (fun _ => can),?_⟩
  rw [row27,hs,List.append_assoc]
  rfl

#print axioms record_parts
#print axioms tagged_frame
#print axioms parsed_frame
#print axioms last_key
end
end V2.Refine
