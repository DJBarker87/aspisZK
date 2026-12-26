import WritePath
noncomputable section
namespace V2.ClientProof.Decoding
open Aeneas Aeneas.Std AspisV2Client f5w24_prover speed_kernels.m31_simd
open V2.ClientProof.Interval (inc number more ended)
open V2.ClientProof.Matrix (Range pick fromSpec)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem count {S T : Type} (top : Usize) (good : Nat → S → Prop)
    (finish : S → T) (body : Range × S → Result (ControlFlow (Range × S) T))
    (s : S) (hs : good 0 s)
    (step : ∀ i : Usize, i.val < top.val → ∀ v, good i.val v →
      ∃ u, body (⟨i,top⟩,v) = .ok (.cont (⟨inc i,top⟩,u)) ∧ good (i.val+1) u)
    (last : ∀ v, body (⟨top,top⟩,v) = .ok (.done (finish v))) :
    ∃ v, loop body (⟨0#usize,top⟩,s) = .ok (finish v) ∧ good top.val v := by
  let inv := fun n (x : Range × S) =>
    x.1.«end» = top ∧ x.1.start.val+n = top.val ∧ good x.1.start.val x.2
  obtain ⟨w,e,v,g,rfl⟩ := Perm.aeneas_loop_spec body inv
    (fun w => ∃ v, good top.val v ∧ w = finish v) (by
      rintro n ⟨⟨i,b⟩,v⟩ ⟨e,h,g⟩
      dsimp only at e h g
      subst b
      have lt : i.val < top.val := by omega
      obtain ⟨u,k,f⟩ := step i lt v g
      refine ⟨_,k,rfl,?_,?_⟩ <;> dsimp only <;> rw [number i top lt]
      · omega
      exact f) (by
      rintro ⟨⟨i,b⟩,v⟩ ⟨e,h,g⟩
      dsimp only at e h g
      subst b
      have j : i = top := UScalar.eq_of_val_eq (by omega)
      subst i
      exact ⟨_,last v,v,g,rfl⟩) top.val (⟨0#usize,top⟩,s) ⟨rfl,Nat.zero_add _,hs⟩
  exact ⟨v,e,g⟩

theorem read (bytes : Slice U8) (h : bytes.val.length = 16) :
    ∃ x, read_m31x4_le bytes = .ok x := by
  have atByte (i : Usize) (hi : i.val < 16) :
      Slice.index_usize bytes i = .ok (bytes.val.get ⟨i.val,by omega⟩) := by
    simp [Slice.index_usize,List.getElem?_eq_getElem (show i.val < bytes.val.length by omega)]
  unfold read_m31x4_le
  iterate 16
    rw [atByte _ (by decide)]
  simp only [lift,bind_ok,M31x4.from_array]
  exact ⟨_,rfl⟩

theorem word (bytes : Slice U8) (p : Usize) (h : p.val + 16 ≤ bytes.val.length) :
    ∃ s x, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      bytes ⟨p,Usize.wrapping_add p 16#usize⟩ = .ok s ∧ read_m31x4_le s = .ok x ∧
      (Usize.wrapping_add p 16#usize).val = p.val + 16 := by
  have size := (Slice.len bytes).hSize
  change bytes.val.length < _ at size
  have next : (Usize.wrapping_add p 16#usize).val = p.val + 16 := by
    rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s,hs,e,_⟩ := fromSpec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨p,Usize.wrapping_add p 16#usize⟩ bytes (by change p.val ≤ (Usize.wrapping_add p 16#usize).val; rw [next]; omega) (by change (Usize.wrapping_add p 16#usize).val ≤ bytes.val.length; rw [next]; omega))
  have len : s.val.length = 16 := by
    simp only [e,List.slice,List.length_take,List.length_drop,next]
    omega
  obtain ⟨x,hx⟩ := read s len
  exact ⟨s,x,hs,hx,next⟩

theorem put {α : Type} {n : Usize} (a : Array α n) (j : Usize)
    (x : α) (h : j.val < n.val) : ∃ b, Array.update a j x = .ok b := by
  have lt : j.val < a.val.length := by rw [a.property]; exact h
  simp [Array.update,List.getElem?_eq_getElem lt]

#print axioms word
end V2.ClientProof.Decoding
