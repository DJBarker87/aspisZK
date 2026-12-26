import DecodeSlice
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_verify
open alloc.vec

theorem decode_length_error (b : Slice U8) (n : Usize) (fit : noWrapCount n)
    (len : b.val.length ≠ 20*n.val) :
    decode_f_slice b n = Result.ok (.Err .Semantic) := by
  simp only [decode_f_slice,bind_lift,decode_size b n fit,ite_eq_left len]

theorem reserve_returns (b : Slice U8) (n : Usize) (fit : noWrapCount n)
    (len : b.val.length = 20*n.val) (v : Vec Quintic)
    (ev : decode_f_slice b n = Result.ok (.Ok v)) :
    ∃ u, reserveF n = Result.ok (.Ok (),u) := by
  cases e : reserveF n with
  | ret x =>
    obtain ⟨r,u⟩ := x
    cases r with
    | Ok => exact ⟨u,rfl⟩
    | Err err =>
      rw [decode_alloc_error b n fit len u err e] at ev
      simp at ev
  | div =>
    unfold reserveF at e
    simp only [decode_f_slice,bind_lift,decode_size b n fit,len,ne_eq,not_true_eq_false,
      ↓reduceIte,aspis_core.r0.heap.filled,e,bind_div] at ev
    simp at ev
  | vis =>
    unfold reserveF at e
    simp only [decode_f_slice,bind_lift,decode_size b n fit,len,ne_eq,not_true_eq_false,
      ↓reduceIte,aspis_core.r0.heap.filled,e] at ev
    simp at ev

theorem decode_success (b : Slice U8) (n : Usize) (fit : noWrapCount n)
    (out : Vec Quintic) (ev : decode_f_slice b n = Result.ok (.Ok out)) :
    wordsOK (bytes b.val) (20*n.val) ∧ Decoded b n.val out := by
  by_cases len : b.val.length = 20*n.val
  · obtain ⟨u,h⟩ := reserve_returns b n fit len out ev
    obtain ⟨v,run,dec⟩ := decode_reserved b n fit len u h
    rw [run] at ev
    split at ev
    · rename_i good
      simp at ev
      exact ⟨good,ev ▸ dec good⟩
    · simp at ev
  · rw [decode_length_error b n fit len] at ev
    simp at ev

theorem decode_iff (b : Slice U8) (n : Usize) (fit : noWrapCount n) :
    (∃ out, decode_f_slice b n = Result.ok (.Ok out)) ↔
      wordsOK (bytes b.val) (20*n.val) ∧ ∃ u, reserveF n = Result.ok (.Ok (),u) := by
  constructor
  · rintro ⟨out,run⟩
    have valid := (decode_success b n fit out run).1
    exact ⟨valid,reserve_returns b n fit (by simpa [bytes] using valid.1) out run⟩
  · rintro ⟨valid,u,h⟩
    obtain ⟨v,run,_⟩ := decode_reserved b n fit (by simpa [bytes] using valid.1) u h
    exact ⟨v,by rw [run,ite_eq_left valid]⟩

#print axioms decode_length_error
#print axioms reserve_returns
#print axioms decode_success
#print axioms decode_iff
end
end V2.Refine
