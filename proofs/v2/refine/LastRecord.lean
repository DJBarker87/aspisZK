import DecodeVerdict
import TaggedFrame
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open alloc.vec

theorem last_record (x claims : Bytes) (state : Block) (s data : Slice U8)
    (out : Vec Quintic) (hs : bytes s.val = rowRecord x 27#u8)
    (parsed : f5w24_format.parse_record_f5 27#u8 s = Result.ok (.Ok data))
    (read : decode_f_slice data (Usize.wrapping_mul 4#usize f5w24_format.COLS) =
      Result.ok (.Ok out)) :
    bytes data.val = pieces x claims 27 2400 ∧ Decoded data 120 out ∧
    ∃ frame, frameBytes x claims 27 = some frame ∧
      row27 state s = octets (value state) ++ frame := by
  rw [f5w24_format.COLS,wrapping_product 4#usize 30#usize 120#usize rfl] at read
  have fit : noWrapCount 120#usize := UScalar.hSize 2400#usize
  obtain ⟨ok,dec⟩ := decode_success _ _ fit _ read
  have p := parse_tagged 27#u8 (by decide) s
  split at p
  · rename_i valid
    obtain ⟨v,h,drop⟩ := p
    rw [parsed] at h
    simp at h
    subst v
    have eq : bytes data.val = (bytes s.val).drop 5 := by rw [drop,bytes,List.map_drop]; rfl
    rw [eq] at ok
    refine ⟨?_,dec,last_key x claims s state hs valid ok⟩
    rw [eq,hs]
    exact (record_parts x claims 27#u8 (by decide)).2
  · rw [parsed] at p; simp at p

#print axioms last_record
end
end V2.Refine
