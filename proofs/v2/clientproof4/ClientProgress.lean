import ClientLeafHash
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels speed_kernels.sha256_fast
open V2.ClientProof.Decoding (count put)
open V2.Prover8.Encoding (slice_subslice_mut_ok list_length_slice)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
private theorem vec_extend_from_slice_ok (v : alloc.vec.Vec U8) (s : Slice U8)
    (h : v.val.length + s.val.length ≤ 2 ^ 30) :
    ∃ v' : alloc.vec.Vec U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = Result.ok v' ∧
      v'.val = v.val ++ s.val := by
  have hmax : v.length + s.length ≤ Usize.max := by
    have := V2.Prover8.Encoding.usize_max_ge_big (2 ^ 30) le_rfl
    change v.val.length + s.val.length ≤ Usize.max; omega
  have hclone : List.clone core.clone.CloneU8.clone s.val = Result.ok ⟨s.val, rfl⟩ := by
    unfold List.clone
    generalize s.val = l
    induction l with
    | nil => rfl
    | cons a t ih =>
      unfold List.mapM_with_length
      dsimp only
      rw [ih]
      refine (bind_ok (⟨t, rfl⟩ : { l' : List U8 // l'.length = t.length }) _).trans ?_
      exact (bind_ok a _).trans rfl
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left hmax, hclone]
  exact ⟨_, (bind_ok _ _), by simp⟩

theorem appendRoot (v : Output) (s : Seed) (room : v.val.length + 32 ≤ 2^30) :
    ∃ u, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s.to_slice = .ok u ∧
      u.val.length = v.val.length + 32 := by
  obtain ⟨u,h,_⟩ := vec_extend_from_slice_ok v s.to_slice
    (by rw [Array.val_to_slice,s.property]; exact room)
  exact ⟨u,h,rootLength _ _ _ h⟩

theorem progress {S : Type} {run : Run S} {one} (it : Iterates run one)
    (inv : S → Prop) (x : S) (init : inv x) (b : Usize)
    (step : ∀ i : Usize, i.val < b.val → ∀ y, run 0#usize i x = .ok y → inv y →
      ∃ z, one i y = .ok z ∧ inv z) :
    ∃ y, run 0#usize b x = .ok y ∧ inv y := by
  suffices ∀ n : Nat, ∀ i : Usize, i.val+n = b.val →
      ∀ y, run 0#usize i x = .ok y → inv y → ∃ z, run i b y = .ok z ∧ inv z from
    this b.val 0#usize (Nat.zero_add _) x (it.empty _ _) init
  intro n
  induction n with
  | zero =>
    intro i e y _ g
    rw [UScalar.val_eq_imp i b (by omega)]
    exact ⟨_,it.empty _ _,g⟩
  | succ n ih =>
    intro i e y h g
    have lt : i.val < b.val := by omega
    have incr := number i b lt
    obtain ⟨z,f,l⟩ := step i lt y h g
    rw [it.next i b lt,f,bind_ok]
    apply ih _ (by omega) _ _ l
    rw [Interval.split it 0#usize i _ (Nat.zero_le _) (by omega),h,bind_ok,
      it.next i (inc i) (by omega),f,bind_ok,it.empty]

theorem innerFull (hash : Total) (v t : Roots) (o : Output)
    (data : v.slice.val.length = 1024) (buf : t.slice.val.length = 256)
    (room : o.val.length + 128 ≤ 2^30) :
    ∃ z, innerRun 256#usize v 0#usize 4#usize (t,o) = .ok z ∧ z.1.slice.val.length = 256 := by
  apply progress (innerIter ..) (fun z => z.1.slice.val.length = 256) _ buf
  rintro i hi ⟨a,b⟩ h len
  change i.val < 4 at hi
  change a.slice.val.length = 256 at len
  have left := innerLength _ _ _ _ _ _ h
  change b.val.length = o.val.length + i.val*32 at left
  let lo := Usize.wrapping_mul i 256#usize
  let high := Usize.wrapping_add lo 256#usize
  have l : lo.val = i.val * 256 := by
    rw [Usize.wrapping_mul_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (usize_lt_pow_w (i.val*256) (by omega))]
  have r : high.val = i.val * 256+256 := by
    rw [Usize.wrapping_add_val_eq,UScalar.size_def,l,UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (usize_lt_pow_w (i.val*256+256) (by omega))]
  obtain ⟨s,read,e,_⟩ := Matrix.fromSpec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨lo,high⟩ v.slice (by change lo.val ≤ high.val; omega)
      (by change high.val ≤ v.slice.val.length; omega))
  have size : s.val.length = 256 := by
    simp only [e,List.slice,List.length_take,List.length_drop]; omega
  have get : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Seed)
      v ⟨lo,high⟩ = .ok s := read
  have cp : core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 32#usize
      core.marker.CopyU8) a.slice s = .ok s :=
    ite_eq_left (show a.slice.len = s.len from UScalar.val_eq_imp _ _ (len.trans size.symm))
  obtain ⟨root,u,red,lu⟩ := reduced hash s (by omega)
  obtain ⟨out,add,_⟩ := appendRoot b root (by omega)
  unfold high lo at get
  simp only [innerStep,lift,bind_ok,alloc.vec.Vec.deref_mut,get,cp,red,uncurry,add]
  exact ⟨(⟨u⟩,out),rfl,lu.trans size⟩

#print axioms innerFull
end V2.ClientProof.Interval
