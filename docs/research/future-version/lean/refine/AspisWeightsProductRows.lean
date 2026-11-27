import AspisWeightsRowProduct
import AspisWeightsScalarArray

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] AspisR1.RoundPairing.quarter
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
attribute [local irreducible] absE absQM31 weightsScalarValue
open scoped BigOperators
noncomputable section

def weightsKind (k : Fin 5) : Fin 7 := ![1,2,3,5,6] k

theorem weights_kind_source (k : Fin 5) :
    (arrayAt weights.Weights.product_rows.KINDS k).val = (weightsKind k).val := by
  fin_cases k <;> simp [arrayAt,weights.Weights.product_rows.KINDS,weightsKind]

def weightsRowValue (self : weights.Weights)
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize) (k : Fin 5) : WideExact :=
  weightsScalarValue (arrayAt (arrayAt self.factors k) (0 : Fin 5)) ap0 *
    weightsScalarValue (arrayAt (arrayAt self.factors k) (1 : Fin 5)) ap1 *
    algebraMap QM31Exact WideExact (∏ d : Fin 3, ∑ m : Fin 4,
      absQM31 (arrayAt (arrayAt digits d) m) *
        absQM31 (arrayAt (arrayAt (arrayAt self.factors k) ⟨d.val+2,by scalar_tac⟩) m))

def weightsRowsTail (f : Fin 5 → WideExact) : Nat → Nat → (Fin 7 → WideExact) → (Fin 7 → WideExact)
  | 0,_,v => v
  | n+1,i,v => if h : i < 5 then
      weightsRowsTail f n (i+1) (Function.update v (weightsKind ⟨i,h⟩) (f ⟨i,h⟩)) else v

theorem weights_array_update {α : Type} {N : Usize} (a : Array α N) (i : Usize)
    (hi : i.val < N.val) (v : α) :
    Array.update a i v = .ok (Aeneas.Std.Array.set a i v) := by
  simp [Array.update,Aeneas.Std.Array.set,hi]

/-- Five source rows, with every checked digit sum and every arithmetic precondition discharged. -/
theorem weights_product_loop_refines (self : weights.Weights)
    (hf : ∀ k d m, CanonQM31 (arrayAt (arrayAt (arrayAt self.factors k) d) m))
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (h0 : ∀ j, CanonE (arrayAt ap0 j)) (h1 : ∀ j, CanonE (arrayAt ap1 j))
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (hd : ∀ d m, CanonQM31 (arrayAt (arrayAt digits d) m))
    (n : Nat) (i : Usize) (hi : i.val+n = 5)
    (parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hp : ∀ j, CanonE (arrayAt parts j)) :
    ∃ out, weights.Weights.product_rows_loop {start := i, «end» := 5#usize}
      self ap0 ap1 digits parts = .ok (.Ok (),out) ∧
      (∀ j, CanonE (arrayAt out j)) ∧
      (fun j : Fin 7 => absE (arrayAt out j)) =
        weightsRowsTail (weightsRowValue self ap0 ap1 digits) n i.val
          (fun j => absE (arrayAt parts j)) := by
  induction n generalizing i parts with
  | zero =>
    refine ⟨parts,?_,hp,rfl⟩
    have hn := usize_range_next_ge i 5#usize (by scalar_tac)
    unfold weights.Weights.product_rows_loop
    rw [loop]
    simp [weights.Weights.product_rows_loop.body,hn,uncurry]
  | succ n ih =>
    have hil : i.val < 5 := by omega
    have hn := small_range_next i 5#usize (by scalar_tac) (by scalar_tac)
    have hin := small_increment i (by omega)
    let k : Fin 5 := ⟨i.val,hil⟩
    obtain ⟨r,hr,cr,er⟩ := weights_row_product_refines self i hil digits hd (fun d m => hf k _ m)
    obtain ⟨s0,hs0,cs0,es0⟩ := weights_scalar_array_refines
      (arrayAt (arrayAt self.factors k) (0 : Fin 5)) ap0 h0
    obtain ⟨s1,hs1,cs1,es1⟩ := weights_scalar_array_refines
      (arrayAt (arrayAt self.factors k) (1 : Fin 5)) ap1 h1
    obtain ⟨scale,hs,cs,es⟩ := wide_mul_refines s0 s1 cs0 cs1
    obtain ⟨v,hv,cv,ev⟩ := wide_mul_qm31_refines scale r cs
    have ev' : absE v = weightsRowValue self ap0 ap1 digits k := by
      unfold weightsRowValue
      rw [ev,es,es0,es1,er]
      congr 2
    let slot := arrayAt weights.Weights.product_rows.KINDS k
    have hslot : slot.val < (7#usize).val := by
      dsimp [slot]
      rw [weights_kind_source]
      have := (weightsKind k).isLt
      scalar_tac
    let parts1 := Aeneas.Std.Array.set parts slot v
    have cp1 : ∀ j, CanonE (arrayAt parts1 j) := by
      intro j
      dsimp [parts1]
      rw [arrayAt_set]
      split
      · exact cv
      · exact hp j
    obtain ⟨out,hout,cout,eout⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) parts1 cp1
    refine ⟨out,?_,cout,?_⟩
    · have body : weights.Weights.product_rows_loop.body self ap0 ap1 digits
          {start := i, «end» := 5#usize} parts =
          .ok (.cont ({start := Usize.wrapping_add i 1#usize, «end» := 5#usize},parts1)) := by
        change weights.Weights.scalar_factor
          (arrayAt (arrayAt self.factors ⟨i.val,hil⟩) ⟨0,by scalar_tac⟩) ap0 = .ok s0 at hs0
        change weights.Weights.scalar_factor
          (arrayAt (arrayAt self.factors ⟨i.val,hil⟩) ⟨1,by scalar_tac⟩) ap1 = .ok s1 at hs1
        simp only [weights.Weights.product_rows_loop.body,hn,bind_ok,uncurry,hr,
          core.result.Result.Insts.CoreOpsTry.branch,array_index_at self.factors i hil]
        rw [array_index_at (arrayAt self.factors ⟨i.val,hil⟩) 0#usize (by scalar_tac)]
        simp only [bind_ok,show (0#usize).val = 0 from by scalar_tac]
        rw [hs0]
        simp only [bind_ok]
        rw [array_index_at (arrayAt self.factors ⟨i.val,hil⟩) 1#usize (by scalar_tac)]
        simp only [bind_ok,show (1#usize).val = 1 from by scalar_tac]
        rw [hs1]
        simp only [bind_ok,hs,hv,array_index_at weights.Weights.product_rows.KINDS i hil]
        change (do
          let a ← Array.update parts slot v
          Result.ok (ControlFlow.cont (β := (core.result.Result Unit verifier.Error) ×
            Array aspis_core.field.wide_exact.WideExact 7#usize)
            (({start := Usize.wrapping_add i 1#usize, «end» := 5#usize} : core.ops.range.Range Usize),a))) = _
        rw [weights_array_update parts slot hslot v]
        simp [Bind.bind,parts1]

      unfold weights.Weights.product_rows_loop at hout ⊢
      rw [loop]
      simpa only [body,bind_ok] using hout
    · rw [eout,hin,weightsRowsTail,dif_pos hil]
      congr 1
      funext j
      dsimp [parts1]
      rw [arrayAt_set]
      by_cases hj : j = weightsKind k
      · subst j
        have hval : (weightsKind k).val = slot.val := (weights_kind_source k).symm
        simp [hval,Function.update,k,ev']
      · have hval : j.val ≠ slot.val := by
          intro h
          apply hj
          apply Fin.ext
          exact h.trans (weights_kind_source k)
        simp [hval,Function.update,k,hj]

/-- The deployed five-row call updates precisely the five product kinds. -/
theorem weights_product_rows_refines (self : weights.Weights)
    (hf : ∀ k d m, CanonQM31 (arrayAt (arrayAt (arrayAt self.factors k) d) m))
    (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (h0 : ∀ j, CanonE (arrayAt ap0 j)) (h1 : ∀ j, CanonE (arrayAt ap1 j))
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (hd : ∀ d m, CanonQM31 (arrayAt (arrayAt digits d) m))
    (parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hp : ∀ j, CanonE (arrayAt parts j)) :
    ∃ out, weights.Weights.product_rows self ap0 ap1 digits parts = .ok (.Ok (),out) ∧
      (∀ j, CanonE (arrayAt out j)) ∧
      (fun j : Fin 7 => absE (arrayAt out j)) =
        weightsRowsTail (weightsRowValue self ap0 ap1 digits) 5 0
          (fun j => absE (arrayAt parts j)) := by
  exact weights_product_loop_refines self hf ap0 ap1 h0 h1 digits hd 5 0#usize (by scalar_tac) parts hp

#print axioms weights_kind_source
#print axioms weights_array_update
#print axioms weights_product_loop_refines
#print axioms weights_product_rows_refines
end
end AspisRefine
