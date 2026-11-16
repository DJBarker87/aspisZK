import AspisSemBPatternTable
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBPatternKey

abbrev SemBPatternTable := Array (Array (Array U8 16#usize) 14#usize) 4#usize

def semBPatternCell (a : SemBPatternTable) (g : Fin 4) (p : Fin 14) (l : Fin 16) : U8 :=
  arrayAt (arrayAt (arrayAt a g) p) l

theorem semB_pattern_scatter (a : SemBPatternTable) (g : Fin 4) (p : Fin 14) (l : Fin 16) (v : U8) :
    let gi := Usize.ofNat g.val (by have := g.isLt; scalar_tac)
    let pi := Usize.ofNat p.val (by have := p.isLt; scalar_tac)
    let li := Usize.ofNat l.val (by have := l.isLt; scalar_tac)
    ∃ out, (do let (row,back) ← Array.index_mut_usize a gi
               let (line,back1) ← Array.index_mut_usize row pi
               let line1 ← Array.update line li v
               .ok (back (back1 line1)))=.ok out ∧
      ∀ g' p' l', semBPatternCell out g' p' l'=
        if (g',p',l')=(g,p,l) then v else semBPatternCell a g' p' l' := by
  dsimp only
  let gi := Usize.ofNat g.val (by have := g.isLt; scalar_tac)
  have egi : gi.val=g.val := by scalar_tac
  obtain ⟨row1,hr,er⟩ := semB_nested_scatter (arrayAt a g) p l v
  let out := Aeneas.Std.Array.set a gi row1
  refine ⟨out,?_,?_⟩
  · have read : Array.index_usize a gi=.ok (arrayAt a g) := by
      convert array_index_at a gi (by rw [egi]; have := g.isLt; scalar_tac) using 1
      congr 2
    dsimp only [gi] at read
    simp only [Array.index_mut_usize,read,bind_tc_eq,bind_ok]
    have combined := congrArg (fun r : Result (Array (Array U8 16#usize) 14#usize) =>
      r >>= fun b => .ok (Aeneas.Std.Array.set a gi b)) hr
    simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok] at combined
    convert combined using 1 <;> rfl
  · intro g' p' l'
    dsimp only [semBPatternCell,out]
    rw [semB_array_set]
    by_cases hg : g'=g
    · subst g'
      simp only [egi,ite_true]
      rw [er]
      simp only [Prod.mk.injEq,true_and]
    · have hv : g'.val≠g.val := fun h => hg (Fin.ext h)
      simp only [egi,if_neg hv,Prod.mk.injEq,hg,false_and,ite_false]

def SemBPatternPrefix (a : SemBPatternTable) (processed : Nat) : Prop :=
  ∀ g p l, semBPatternCell a g p l=semBKeyPrefix semBPatternKey processed (g,p,l)

/-- Symbolic sparse-scatter loop: only one registry key changes per step. -/
theorem semB_pattern_build_loop (a : SemBPatternTable) (coordinate : Usize)
    (hc : coordinate.val≤43) (ha : SemBPatternPrefix a coordinate.val) :
    ∃ out, build_pattern_local_coordinates_loop a coordinate=.ok out ∧ SemBPatternPrefix out 43 := by
  have hlen : (Slice.len (Array.to_slice COPY_PATTERN_LOCAL_COORDINATE_GROUPS)).val=43 := by simp [Slice.len]
  by_cases h : coordinate.val<43
  · let k : Fin 43 := ⟨coordinate.val,h⟩
    let g := (semBPatternKey k).1
    let p := (semBPatternKey k).2.1
    let l := (semBPatternKey k).2.2
    let gi := Usize.ofNat g.val (by have := g.isLt; scalar_tac)
    let pi := Usize.ofNat p.val (by have := p.isLt; scalar_tac)
    let li := Usize.ofNat l.val (by have := l.isLt; scalar_tac)
    have egi : gi.val=g.val := by scalar_tac
    have epi : pi.val=p.val := by scalar_tac
    have eli : li.val=l.val := by scalar_tac
    have es := semB_pattern_key_source k
    have eg : UScalar.cast .Usize (arrayAt COPY_PATTERN_LOCAL_COORDINATE_GROUPS ⟨coordinate.val,by scalar_tac⟩)=gi := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_eq,es.1]
      rw [egi]
      exact Nat.mod_eq_of_lt (by have := g.isLt; scalar_tac)
    have ep : UScalar.cast .Usize (arrayAt COPY_PATTERN_LOCAL_COORDINATE_PATTERNS ⟨coordinate.val,by scalar_tac⟩)=pi := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_eq,es.2.1,epi]
      exact Nat.mod_eq_of_lt (by have := p.isLt; scalar_tac)
    have el : UScalar.cast .Usize (arrayAt COPY_PATTERN_LOCAL_COORDINATE_LOCALS ⟨coordinate.val,by scalar_tac⟩)=li := by
      apply UScalar.val_eq_imp
      rw [UScalar.cast_val_eq,es.2.2.1]
      rw [eli]
      exact Nat.mod_eq_of_lt (by have := l.isLt; scalar_tac)
    obtain ⟨a1,ha1,ea1⟩ := semB_pattern_scatter a g p l (semBIndexByte coordinate.val)
    have ca1 : SemBPatternPrefix a1 (coordinate.val+1) := by
      intro g' p' l'
      rw [ea1,semB_key_prefix_step semBPatternKey (fun _ _ h => semB_pattern_keys_unique _ _ h) coordinate.val h,ha]
    let next := Usize.wrapping_add coordinate 1#usize
    have en : next.val=coordinate.val+1 := semB_add_table coordinate 1#usize (by scalar_tac)
    obtain ⟨out,ho,eout⟩ := semB_pattern_build_loop a1 next (by omega) (by rw [en]; exact ca1)
    have step : build_pattern_local_coordinates_loop.body a coordinate=.ok (.cont (a1,next)) := by
      simp only [build_pattern_local_coordinates_loop.body,lift,bind_ok,
        show coordinate<Slice.len (Array.to_slice COPY_PATTERN_LOCAL_COORDINATE_GROUPS) from by change coordinate.val<_ ; rw [hlen]; exact h,ite_true,
        array_index_at COPY_PATTERN_LOCAL_COORDINATE_GROUPS coordinate (by scalar_tac),
        array_index_at COPY_PATTERN_LOCAL_COORDINATE_PATTERNS coordinate (by scalar_tac),
        array_index_at COPY_PATTERN_LOCAL_COORDINATE_LOCALS coordinate (by scalar_tac),eg,ep,el,semB_index_byte_cast]
      have hr := congrArg (fun r : Result SemBPatternTable => r >>= fun b =>
        .ok (ControlFlow.cont (b,next) : ControlFlow (SemBPatternTable × Usize) SemBPatternTable)) ha1
      simp only [bind_tc_eq,Aeneas.Std.bind_assoc,bind_ok] at hr
      convert hr using 1 <;> rfl
    refine ⟨out,?_,eout⟩
    unfold build_pattern_local_coordinates_loop
    rw [loop.eq_1]
    simp only [step,bind_ok]
    exact ho
  · have e : coordinate.val=43 := by omega
    refine ⟨a,?_,by simpa only [e] using ha⟩
    unfold build_pattern_local_coordinates_loop
    rw [loop.eq_1]
    simp only [build_pattern_local_coordinates_loop.body,lift,bind_ok,
      show ¬coordinate<Slice.len (Array.to_slice COPY_PATTERN_LOCAL_COORDINATE_GROUPS) from by change ¬coordinate.val<_ ; rw [hlen]; exact h,ite_false]
termination_by 43-coordinate.val
decreasing_by rw [en]; omega

/-- Complete emitted sparse pattern-coordinate table, including sentinel cells. -/
theorem SemBFact_copy_pattern_coordinates :
    ∃ out, COPY_PATTERN_LOCAL_COORDINATES=.ok out ∧ SemBPatternPrefix out 43 := by
  let initial := Array.repeat 4#usize (Array.repeat 14#usize (Array.repeat 16#usize core.num.U8.MAX))
  have hi : SemBPatternPrefix initial 0 := by
    intro g p l
    simp only [semBPatternCell,initial,semB_repeat_at,semB_key_prefix_zero]
  obtain ⟨out,ho,eout⟩ := semB_pattern_build_loop initial 0#usize (by scalar_tac) hi
  refine ⟨out,?_,eout⟩
  simpa only [COPY_PATTERN_LOCAL_COORDINATES,build_pattern_local_coordinates,initial] using ho


#check semB_pattern_scatter
#print axioms semB_pattern_scatter
#check semB_pattern_build_loop
#print axioms semB_pattern_build_loop
#check SemBFact_copy_pattern_coordinates
#print axioms SemBFact_copy_pattern_coordinates
end AspisRefine.Semantic
