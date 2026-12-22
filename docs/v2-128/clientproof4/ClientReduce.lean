import ClientBuffers
import ClientDecode
import ClientBoth
noncomputable section
namespace V2.ClientProof.Interval
open Aeneas Aeneas.Std Result AspisV2Client f5w24_prover speed_kernels speed_kernels.sha256_fast
open V2.ClientProof.Decoding (count put)
open V2.Prover8.Encoding (slice_subslice_mut_ok list_length_slice)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem window {n : Usize} (arr : Array U8 n) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ n.val) :
    ∃ sub : Slice U8, ∃ back : Slice U8 → Array U8 n,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        arr ⟨a,b⟩ = Result.ok (sub, back) ∧ sub.val.length = b.val - a.val := by
  have le : b.val ≤ arr.to_slice.val.length := by rw [Array.val_to_slice,arr.property]; exact hb
  obtain ⟨s,f,h,e,_⟩ := slice_subslice_mut_ok arr.to_slice a b hab le
  refine ⟨s,fun t => arr.from_slice (f t),?_,by rw [e]; exact list_length_slice _ _ _ hab le⟩
  unfold core.slice.index.Slice.index_mut at h
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice core.slice.index.Slice.index_mut
  dsimp only [core.slice.index.SliceIndexRangeUsizeSlice] at h ⊢
  rw [h]; exact bind_ok _ _

theorem copied (s t : Slice U8) (len : s.val.length = t.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s t = .ok t :=
  ite_eq_left (show s.len = t.len from UScalar.val_eq_imp _ _ len)

def Total := ∀ s, ∃ v, AspisV2Client.speed_kernels.sha256_fast.sha256 s = .ok v

theorem binary (hash : Total) (a : Hashes) (k : Usize) (bound : 2*k.val ≤ a.val.length) :
    ∃ b, reduce_binary_level_inplace a k = .ok b ∧ b.val.length = a.val.length := by
  unfold reduce_binary_level_inplace
  obtain ⟨x,hx⟩ := put (Array.repeat 66#usize 0#u8) 0#usize 82#u8 (by decide)
  obtain ⟨y,hy⟩ := put x 1#usize 2#u8 (by decide)
  simp only [hx,hy,bind_ok,reduce_binary_level_inplace_loop]
  suffices ∃ v : Hashes × Array U8 66#usize,
      reduce_binary_level_inplace_loop ⟨0#usize,k⟩ a y = .ok v.1 ∧
        v.1.val.length = a.val.length by
    obtain ⟨v,h,l⟩ := this
    exact ⟨_,h,l⟩
  apply count k (fun _ v => v.1.val.length = a.val.length) Prod.fst
    (fun (r,b,t) => reduce_binary_level_inplace_loop.body r b t) (a,y) rfl
  · rintro i hi ⟨b,t⟩ len
    change b.val.length = a.val.length at len
    have size := b.len.hSize
    change b.val.length < _ at size
    have dbl : (Usize.wrapping_mul 2#usize i).val = 2*i.val := by
      rw [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq]
      exact Nat.mod_eq_of_lt (by omega)
    have nxt : (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize).val = 2*i.val+1 := by
      rw [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq,dbl]
      exact Nat.mod_eq_of_lt (by omega)
    have get (j : Usize) (lt : j.val < b.val.length) :
        Slice.index_usize b j = .ok (b.val[j.val]'lt) := by
      simp [Slice.index_usize,List.getElem?_eq_getElem lt]
    obtain ⟨s,f,h,l⟩ := window t 2#usize 34#usize (by decide) (by decide)
    have cp (w : Slice U8) (hw : w.val.length = 32) (d : Seed) :=
      copied w d.to_slice (by rw [hw,Array.val_to_slice,d.property]; rfl)
    have left := get (Usize.wrapping_mul 2#usize i) (by omega)
    have right := get (Usize.wrapping_add (Usize.wrapping_mul 2#usize i) 1#usize) (by omega)
    obtain ⟨u,g,j,m⟩ := window (f (b.val[2*i.val]'(by omega)).to_slice)
      34#usize 66#usize (by decide) (by decide)
    obtain ⟨z,hz⟩ := hash (g (b.val[2*i.val+1]'(by omega)).to_slice).to_slice
    obtain ⟨v,_,upd,_,lv,_⟩ := overwrite b b i z ⟨rfl,fun _ _ => rfl⟩ (by omega)
    simp only [reduce_binary_level_inplace_loop.body,more i k hi,uncurry,h,lift,bind_ok,
      left,dbl,cp s l,j,right,nxt,cp u m,hz,upd]
    exact ⟨_,rfl,lv.trans len⟩
  · rintro ⟨b,t⟩
    simp only [reduce_binary_level_inplace_loop.body,ended,bind_ok,uncurry]
#print axioms binary
end V2.ClientProof.Interval
