import LastRecord
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run

open alloc.vec

/-- The empty vector retains its contents. Capacity is absent from the Aeneas vector. -/
def Reservation (n : Usize) := reserveF n = Result.ok (.Ok (),Vec.new Quintic)

structure VerifierReservations : Prop where
  semantic : Reservation 120#usize
  equality : Reservation 64#usize
  weights : Reservation 60#usize

theorem exact_reservations :
    VerifierReservations ↔ ∀ n : Usize, n.val ∈ [120,64,60] → Reservation n := by
  constructor
  · intro h n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with a | a | a
    · rw [UScalar.val_eq_imp n 120#usize a]; exact h.semantic
    · rw [UScalar.val_eq_imp n 64#usize a]; exact h.equality
    · rw [UScalar.val_eq_imp n 60#usize a]; exact h.weights
  · intro h
    exact ⟨h _ (by simp),h _ (by simp),h _ (by simp)⟩

theorem tables_reserved (h : VerifierReservations) :
    (∃ v, allocateF 64#usize = Result.ok (.Ok v) ∧ v.val.length = 64) ∧
    (∃ v, allocateF 60#usize = Result.ok (.Ok v) ∧ v.val.length = 60) :=
  ⟨reserved _ _ h.equality,reserved _ _ h.weights⟩

theorem decode_semantic (h : Reservation 120#usize) (s : Slice U8) :
    (∃ out, decode_f_slice s (Usize.wrapping_mul 4#usize COLS) = Result.ok (.Ok out) ∧
      Decoded s 120 out) ↔ wordsOK (bytes s.val) 2400 := by
  rw [COLS,wrapping_product 4#usize 30#usize 120#usize rfl]
  have fit : noWrapCount 120#usize := UScalar.hSize 2400#usize
  constructor
  · rintro ⟨out,ev,_⟩
    exact (decode_success s _ fit out ev).1
  · intro ok
    obtain ⟨out,ev⟩ := (decode_iff s _ fit).mpr ⟨ok,_,h⟩
    exact ⟨out,ev,(decode_success s _ fit out ev).2⟩

theorem record_decoder (h : Reservation 120#usize) (s : Slice U8) :
    (∃ data out, parse_record_f5 27#u8 s = Result.ok (.Ok data) ∧
      decode_f_slice data (Usize.wrapping_mul 4#usize COLS) = Result.ok (.Ok out) ∧
      Decoded data 120 out) ↔
    validRecord 27#u8 (bytes s.val) ∧ wordsOK ((bytes s.val).drop 5) 2400 := by
  have test := parse_tagged 27#u8 (by decide) s
  split at test
  · rename_i valid
    obtain ⟨data,parsed,drop⟩ := test
    have eq : bytes data.val = (bytes s.val).drop 5 := by rw [drop,bytes,List.map_drop]; rfl
    rw [← eq,← decode_semantic h data]
    simp only [parsed,Result.ok.injEq,core.result.Result.Ok.injEq,valid,true_and]
    constructor
    · rintro ⟨d,out,rfl,ev,ok⟩; exact ⟨out,ev,ok⟩
    · rintro ⟨out,ev,ok⟩; exact ⟨_,out,rfl,ev,ok⟩
  · rename_i bad
    simp [test,bad]

#print axioms exact_reservations
#print axioms tables_reserved
#print axioms decode_semantic
#print axioms record_decoder
end
end V2.Refine
