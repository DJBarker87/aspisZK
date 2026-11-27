import AspisSemanticValueBits0
import AspisPreparedInvariantRefine
import R0P.Copy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- Bounded machine addition, independent of the supported platform width. -/
theorem semB_add (a b : Usize) (h : a.val+b.val≤96) :
    (Usize.wrapping_add a b).val=a.val+b.val := by
  have hw : 96 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 96 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- Ordered suffix of the eight products, with explicit address bounds. -/
def semBWindowSum (x : Fin 8 → aspis_core.field.QM31)
    (o : Array aspis_core.field.QM31 16#usize) (start slot count : Nat) : QM31Exact :=
  (List.ofFn (fun j : Fin count =>
    if h : slot+j.val<8 ∧ start+slot+j.val<16 then
      absQM31 (x ⟨slot+j.val,h.1⟩)*
        absQM31 (arrayAt o ⟨start+slot+j.val,by scalar_tac⟩) else 0)).sum

theorem semB_window_loop (p : Array aspis_core.field.PreparedQm31Multiplier 8#usize)
    (x : Fin 8 → aspis_core.field.QM31) (o : Array aspis_core.field.QM31 16#usize)
    (start slot : Usize) (value : aspis_core.field.QM31)
    (hp : ∀ j, PreparedInv (arrayAt p j) (x ⟨j.val,by have := j.isLt; scalar_tac⟩))
    (ho : ∀ j, CanonQM31 (arrayAt o j)) (hv : CanonQM31 value)
    (hs : start.val≤8) :
    ∃ out, pattern_window_loop p o start value slot=.ok out ∧ CanonQM31 out ∧
      absQM31 out=absQM31 value+semBWindowSum x o start.val slot.val (8-slot.val) := by
  by_cases hi : slot.val<8
  · let k : Fin (8#usize).val := ⟨slot.val,by scalar_tac⟩
    let addr := Usize.wrapping_add start slot
    have ea : addr.val=start.val+slot.val := semB_add start slot (by omega)
    let j : Fin (16#usize).val := ⟨start.val+slot.val,by scalar_tac⟩
    obtain ⟨term,ht,ct,et⟩ := prepared_mul_invariant_refines (arrayAt p k)
      (x ⟨slot.val,hi⟩) (arrayAt o j) (hp k) (ho j)
    obtain ⟨v,hv',cv,ev⟩ := qm31_add_refines value term hv ct
    let next := Usize.wrapping_add slot 1#usize
    have en : next.val=slot.val+1 := semB_add slot 1#usize (by scalar_tac)
    have body : pattern_window_loop.body p o start value slot=.ok (.cont (v,next)) := by
      have ix := array_index_at o addr (by rw [ea]; scalar_tac)
      have ej : (⟨addr.val,by rw [ea]; scalar_tac⟩ : Fin (16#usize).val)=j := Fin.ext ea
      rw [ej] at ix
      dsimp only [k] at ht
      simp only [pattern_window_loop.body,show slot<8#usize from hi,ite_true,
        array_index_at p slot (by scalar_tac),bind_ok,lift,ix,ht,hv',addr,next]
    obtain ⟨out,hout,cout,eout⟩ := semB_window_loop p x o start next v hp ho cv hs
    refine ⟨out,?_,cout,?_⟩
    · unfold pattern_window_loop
      rw [loop.eq_1]
      simp only [uncurry,body,bind_ok]
      exact hout
    · rw [eout,ev,et,en]
      have hn : 8-slot.val=(8-(slot.val+1))+1 := by omega
      rw [hn]
      simp only [semBWindowSum,List.ofFn_succ,List.sum_cons,Fin.val_zero,Nat.add_zero,Fin.val_succ]
      rw [dif_pos (by omega)]
      simp only [Nat.add_assoc,Nat.add_comm 1]
      rw [add_assoc]
  · refine ⟨value,?_,hv,?_⟩
    · unfold pattern_window_loop
      rw [loop.eq_1]
      simp only [uncurry,pattern_window_loop.body,show ¬slot<8#usize from hi,ite_false,bind_ok]
    · rw [show 8-slot.val=0 from by omega]
      simp only [semBWindowSum,List.ofFn_zero,List.sum_nil,add_zero]
termination_by 8-slot.val
decreasing_by rw [en]; omega

/-- The complete bounded copy window, with all native calls proved successful. -/
theorem SemBFact_pattern_window (p : Array aspis_core.field.PreparedQm31Multiplier 8#usize)
    (x : Fin 8 → aspis_core.field.QM31) (o : Array aspis_core.field.QM31 16#usize)
    (start : Usize) (hs : start.val≤8)
    (hp : ∀ j, PreparedInv (arrayAt p j) (x ⟨j.val,by have := j.isLt; scalar_tac⟩))
    (ho : ∀ j, CanonQM31 (arrayAt o j)) :
    ∃ out, pattern_window p o start=.ok out ∧ CanonQM31 out ∧
      absQM31 out=semBWindowSum x o start.val 0 8 := by
  obtain ⟨out,h,c,e⟩ := semB_window_loop p x o start 0#usize
    aspis_core.field.QM31.ZERO hp ho qm31_zero_canon hs
  exact ⟨out,h,c,by simpa only [absQM31_zero,zero_add,show (0#usize).val=0 from by scalar_tac,Nat.sub_zero] using e⟩

#print axioms semB_add
#print axioms semB_window_loop
#print axioms SemBFact_pattern_window
end AspisRefine.Semantic
