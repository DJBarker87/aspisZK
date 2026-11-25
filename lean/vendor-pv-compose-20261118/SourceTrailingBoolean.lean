import SourceNativeBoolean
import SourceCounter32

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ControlFlow ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- The exact invariant needed before sparse suffix construction. -/
def BooleanTail (point : Array K 10#usize) (count : Nat) : Prop :=
  ∀ i, i < count → NativeBoolean point.val[9-i]!

theorem usize_sub_value (word64 : PlatformWord64) (a b : Usize)
    (hb : b.val ≤ a.val) : (Usize.wrapping_sub a b).val = a.val-b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hs : UScalar.size .Usize = 2^64 := by
    simp [UScalar.size_def,UScalarTy.numBits,word64]
  have ha : a.val < 2^64 := by
    have h := a.hBounds
    simpa [UScalarTy.numBits,word64] using h
  rw [hs]
  omega

/-- Source scanner's indexing, separated from its state invariant. -/
theorem trailing_scan_index (word64 : PlatformWord64) (point : Array K 10#usize)
    (count : Usize) (hc : count.val < 10) :
    Array.index_usize point
      (Usize.wrapping_sub (Usize.wrapping_sub (Slice.len (Array.to_slice point)) 1#usize) count) =
      ok point.val[9-count.val]! := by
  have hlen : (Slice.len (Array.to_slice point)).val = 10 := by simp
  have hfirst : (Usize.wrapping_sub (Slice.len (Array.to_slice point)) 1#usize).val = 9 := by
    rw [usize_sub_value word64 _ _ (by scalar_tac)]
    simpa using hlen
  have hidx : (Usize.wrapping_sub
      (Usize.wrapping_sub (Slice.len (Array.to_slice point)) 1#usize) count).val = 9-count.val := by
    rw [usize_sub_value word64 _ _ (by omega),hfirst]
  have hp : point.length = 10 := by simp
  have hb : 9-count.val < point.length := by omega
  rw [array_index point _ (by rw [hidx]; exact hb)]
  congr 1
  simp only [hidx,getElem!_pos point.val (9-count.val) hb]

/-- Every skipped coordinate is a native zero or one; the next one is not.
No decoding or arithmetic interpretation is assumed. -/
theorem trailing_boolean_count_correct (word64 : PlatformWord64)
    (point : Array K 10#usize) :
    ∃ count, aspis_statement.constraints_v4.trailing_boolean_count point = ok count ∧
      count.val ≤ 10 ∧ BooleanTail point count.val ∧
      (count.val < 10 → ¬ NativeBoolean point.val[9-count.val]!) := by
  let Inv : Usize × U32 × Bool → Prop := fun s =>
    s.1.val ≤ 10 ∧ s.2.1.val = s.1.val ∧ BooleanTail point s.1.val ∧
      (s.2.2 = false → s.1.val < 10 → ¬ NativeBoolean point.val[9-s.1.val]!)
  let Post : U32 → Prop := fun c => c.val ≤ 10 ∧ BooleanTail point c.val ∧
    (c.val < 10 → ¬ NativeBoolean point.val[9-c.val]!)
  have step : ∀ s, Inv s → ∃ cf,
      aspis_statement.constraints_v4.trailing_boolean_count_loop.body point s.1 s.2.1 s.2.2 = ok cf ∧
      match cf with
      | .cont t => Inv t ∧ 2*(10-t.1.val)+(if t.2.2 then 1 else 0) <
          2*(10-s.1.val)+(if s.2.2 then 1 else 0)
      | .done c => Post c := by
    rintro ⟨c,c32,scanning⟩ ⟨hc,h32,htail,hstop⟩
    dsimp only at hc h32 htail hstop
    have hlen : Slice.len (Array.to_slice point) = 10#usize := by
      apply UScalar.eq_of_val_eq
      simp
    by_cases hit : c.val < 10
    · have hlt : c < Slice.len (Array.to_slice point) := by rw [hlen]; scalar_tac
      cases scanning with
      | false =>
        exact ⟨.done c32,by simp [lift,aspis_statement.constraints_v4.trailing_boolean_count_loop.body,hlt],
          by simpa only [Post,h32] using And.intro hc (And.intro htail (hstop rfl))⟩
      | true =>
        have hindex := trailing_scan_index word64 point c hit
        by_cases hz : point.val[9-c.val]! = aspis_core.field.QM31.ZERO
        · have hn : (Usize.wrapping_add c 1#usize).val = c.val+1 := by
            simpa using add_val word64 c 1#usize (by scalar_tac)
          have hn32 := round_next_value c32 (by omega)
          refine ⟨.cont (Usize.wrapping_add c 1#usize,U32.wrapping_add c32 1#u32,true),?_,?_,?_⟩
          · simp [lift,aspis_statement.constraints_v4.trailing_boolean_count_loop.body,hit,hindex,qm31_native_eq,hz]
          · refine ⟨by change (Usize.wrapping_add c 1#usize).val ≤ 10; omega,?_,?_,by simp⟩
            · change (U32.wrapping_add c32 1#u32).val = (Usize.wrapping_add c 1#usize).val
              omega
            · intro i hi
              change i < (Usize.wrapping_add c 1#usize).val at hi
              by_cases hi' : i < c.val
              · exact htail i hi'
              · have he : i = c.val := by omega
                subst i
                exact Or.inl hz
          · change 2*(10-(Usize.wrapping_add c 1#usize).val)+1 < 2*(10-c.val)+1
            omega
        · by_cases ho : point.val[9-c.val]! = aspis_core.field.QM31.ONE
          · have hn : (Usize.wrapping_add c 1#usize).val = c.val+1 := by
              simpa using add_val word64 c 1#usize (by scalar_tac)
            have hn32 := round_next_value c32 (by omega)
            refine ⟨.cont (Usize.wrapping_add c 1#usize,U32.wrapping_add c32 1#u32,true),?_,?_,?_⟩
            · simp only [aspis_statement.constraints_v4.trailing_boolean_count_loop.body,lift,bind_ok]
              simp only [show (c < Slice.len (Array.to_slice point)) from hlt,ite_true,hindex,qm31_native_eq,bind_ok]
              simp only [hz,ho,decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,ite_self]
            · refine ⟨by change (Usize.wrapping_add c 1#usize).val ≤ 10; omega,?_,?_,by simp⟩
              · change (U32.wrapping_add c32 1#u32).val = (Usize.wrapping_add c 1#usize).val
                omega
              · intro i hi
                change i < (Usize.wrapping_add c 1#usize).val at hi
                by_cases hi' : i < c.val
                · exact htail i hi'
                · have he : i = c.val := by omega
                  subst i
                  exact Or.inr ho
            · change 2*(10-(Usize.wrapping_add c 1#usize).val)+1 < 2*(10-c.val)+1
              omega
          · refine ⟨.cont (c,c32,false),?_,?_,?_⟩
            · simp only [aspis_statement.constraints_v4.trailing_boolean_count_loop.body,lift,bind_ok]
              simp only [show (c < Slice.len (Array.to_slice point)) from hlt,ite_true,hindex,qm31_native_eq,bind_ok]
              simp only [hz,ho,decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,ite_self]
            · exact ⟨hc,h32,htail,by intro _ _; exact fun h => h.elim hz ho⟩
            · change 2*(10-c.val)+0 < 2*(10-c.val)+1
              omega
    · have hn : ¬ c < Slice.len (Array.to_slice point) := by rw [hlen]; scalar_tac
      refine ⟨.done c32,?_,?_,?_,?_⟩
      · simp [lift,aspis_statement.constraints_v4.trailing_boolean_count_loop.body,hit]
      · omega
      · simpa only [h32] using htail
      · omega
  obtain ⟨out,he,hout⟩ := loop_total
    (fun s : Usize × U32 × Bool =>
      aspis_statement.constraints_v4.trailing_boolean_count_loop.body point s.1 s.2.1 s.2.2)
    Inv (fun s => 2*(10-s.1.val)+(if s.2.2 then 1 else 0)) Post (by
      intro s h
      obtain ⟨cf,hc,hp⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t => exact hp
      | done a => exact hp) (0#usize,0#u32,true) (by
        refine ⟨by scalar_tac,by scalar_tac,?_,by simp⟩
        intro i hi
        change i < 0 at hi
        omega)
  exact ⟨out,he,hout⟩

#print axioms usize_sub_value
#print axioms trailing_scan_index
#print axioms trailing_boolean_count_correct
end PVSim.SourceGuard
