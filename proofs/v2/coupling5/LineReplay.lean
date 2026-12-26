import ReplayWallet

noncomputable section
namespace V2.Coupling.R3
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine4 aspis_core.field.decic aspis_core.field.quintic f5w24_one_tx
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
local instance : NeZero (2#usize).val := ⟨by decide⟩
local instance : NeZero (5#usize).val := ⟨by decide⟩

abbrev Half := Array Quintic 5#usize
def join (lo hi : Half) (i : Fin (5#usize).val) : Decic := ⟨get lo i,get hi i⟩
def coeffs (lo hi : Half) : Array Decic 4#usize :=
  Array.make 4#usize [join lo hi 0,join lo hi 1,join lo hi 2,join lo hi 3]

theorem lines (b : Slice U8) (q : Array U32 21#usize) (geo : QueryGeometryF5)
    (w : Array Quintic 21#usize) (l : Slice (Array Quintic 2#usize))
    (a : Array Decic 2#usize) (m : Array Decic 4#usize) (lo hi : Half)
    (low : line_sums_half_g b q geo w l 0#usize = Result.ok lo)
    (high : line_sums_half_g b q geo w l 1#usize = Result.ok hi)
    (ca : ∀ i, CanonG (get a i)) (cm : ∀ i, CanonG (get m i))
    (cl : ∀ i, CanonF (get lo i)) (ch : ∀ i, CanonF (get hi i)) :
    ∃ lhs query, line_sums_and_cubic_g b q geo w l a m = Result.ok (lhs,join lo hi 4,query) ∧
      CanonG lhs ∧ CanonG query ∧ absG lhs = horner (absG (get a 0)) m ∧
      absG query = horner (absG (get a 1)) (coeffs lo hi) := by
  have c : ∀ i, CanonG (get (coeffs lo hi) i) := by
    change ∀ i : Fin 4, _
    intro i
    fin_cases i
    · exact ⟨cl 0,ch 0⟩
    · exact ⟨cl 1,ch 1⟩
    · exact ⟨cl 2,ch 2⟩
    · exact ⟨cl 3,ch 3⟩
  obtain ⟨lhs,e0,c0,v0⟩ := cubic _ m (ca 0) cm
  obtain ⟨query,e1,c1,v1⟩ := cubic _ _ (ca 1) c
  refine ⟨lhs,query,?_,c0,c1,v0,v1⟩
  unfold line_sums_and_cubic_g
  rw [arr_idx_w a 0#usize (by rw [a.property]; decide),bind_ok]
  erw [e0,bind_ok,low,bind_ok,high,bind_ok]
  have read (v : Half) (i : Usize) (h : i.val < 5) :
      Array.index_usize v i = Result.ok (get v ⟨i.val,h⟩) :=
    arr_idx_w v i (by rw [v.property]; exact h)
  simp only [read _ 0#usize (by decide),read _ 1#usize (by decide),
    read _ 2#usize (by decide),read _ 3#usize (by decide),read _ 4#usize (by decide),
    Decic.new,bind_ok,arr_idx_w a 1#usize (by rw [a.property]; decide)]
  erw [e1,bind_ok]
  rfl

#print axioms lines
end V2.Coupling.R3
