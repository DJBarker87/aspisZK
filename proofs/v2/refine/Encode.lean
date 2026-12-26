import Pair

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

def encodedF (x : Quintic) : Bytes :=
  le32 (limb x 0).val ++ le32 (limb x 1).val ++ le32 (limb x 2).val ++
  le32 (limb x 3).val ++ le32 (limb x 4).val

theorem put_tail (a b : List U8) (n k : ℕ) (h : a.length = n) (hb : b.length = k) :
    List.setSlice! (a ++ List.replicate k 0#u8) n b = a ++ b := by
  subst n k
  simp [List.setSlice!]

theorem put_next (a b : List U8) (n k m : ℕ) (h : a.length = n) (hb : b.length = k) :
    List.setSlice! (a ++ List.replicate (k+m) 0#u8) n b =
      a ++ b ++ List.replicate m 0#u8 := by
  subst n k
  simp [List.setSlice!,List.drop_append]

theorem f_encode (x : Quintic) :
    ∃ a, Quintic.to_le_bytes x = Result.ok a ∧ bytes a.val = encodedF x := by
  simp [Quintic.to_le_bytes,Quintic.write_le_bytes,idx0,idx1,idx2,idx3,idx4,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Aeneas.Std.lift,Slice.len,Slice.length,List.slice]
  have step (a : List U8) (n m : ℕ) (w : U32) (h : a.length = n) :=
    put_next a (core.num.U32.to_le_bytes w).val n 4 m h (by simp)
  have first := step [] 0 16 (limb x 0) rfl
  simp only [List.nil_append,Nat.reduceAdd] at first
  have init : List.replicate 20 0#u8 = [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := rfl
  rw [← init,first]
  let w := fun i => (core.num.U32.to_le_bytes (limb x i)).val
  have h1 := step (w 0) 4 12 (limb x 1) (by simp [w])
  have h2 := step (w 0 ++ w 1) 8 8 (limb x 2) (by simp [w])
  have h3 := step (w 0 ++ w 1 ++ w 2) 12 4 (limb x 3) (by simp [w])
  have h4 := put_tail (w 0 ++ w 1 ++ w 2 ++ w 3) (w 4) 16 4 (by simp [w]) (by simp [w])
  simp only [w,Nat.reduceAdd] at h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  simp only [bytes,List.map_append,encodedF]
  simp only [← show ∀ l : List U8, bytes l = l.map byte from fun _ => rfl,word_bytes]

theorem g_encode (x : Decic) :
    ∃ a, Decic.to_le_bytes x = Result.ok a ∧
      bytes a.val = encodedF x.lo ++ encodedF x.hi := by
  obtain ⟨l,el,hl⟩ := f_encode x.lo
  obtain ⟨r,er,hr⟩ := f_encode x.hi
  simp [Decic.to_le_bytes,el,er,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.array.Array.index_mut,core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    Array.to_slice,Array.from_slice,core.slice.Slice.copy_from_slice,
    Aeneas.Std.lift,Slice.len,Slice.length,List.slice]
  have init : List.replicate 40 0#u8 = [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := rfl
  have first := put_next [] l.val 0 20 20 rfl (by simp)
  simp only [List.nil_append,Nat.reduceAdd] at first
  rw [← init,first,put_tail l.val r.val 20 20 (by simp) (by simp),← hl,← hr]
  exact List.map_append

def modelF (a : F) : Bytes :=
  let m := Payload.quinticBasis a
  le32 (m 0).val ++ le32 (m 1).val ++ le32 (m 2).val ++ le32 (m 3).val ++ le32 (m 4).val

theorem coordinates (x : Quintic) :
    Payload.quinticBasis (absF x) = fun i => absM31 (limb x i.val) := by
  apply Payload.quinticBasis.symm.injective
  rw [Equiv.symm_apply_apply,basis5]
  rfl

theorem encoded_model (x : Quintic) (hx : CanonF x) : encodedF x = modelF (absF x) := by
  obtain ⟨a,b,c,d,e⟩ := hx
  rw [modelF,coordinates]
  simp only [encodedF,absM31,ZMod.val_natCast,Fin.val_zero,Fin.val_one,
    show (2 : Fin 5).val = 2 from rfl,show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e]

def modelG (a : G) : Bytes :=
  let m := Payload.limbs a
  modelF (Payload.quinticBasis.symm (m 0)) ++ modelF (Payload.quinticBasis.symm (m 1))

theorem g_model_encode (x : Decic) (hx : CanonG x) :
    ∃ a, Decic.to_le_bytes x = Result.ok a ∧ bytes a.val = modelG (absG x) := by
  obtain ⟨a,e,r⟩ := g_encode x
  let m : Fin 2 → Fin 5 → M := fun i =>
    Payload.quinticBasis (absF (if i = 0 then x.lo else x.hi))
  have h : Payload.limbs (absG x) = m := by
    apply Payload.limbs.symm.injective
    rw [Equiv.symm_apply_apply,basis2]
    simp [m,absG]
  refine ⟨a,e,?_⟩
  rw [modelG,h,r,encoded_model _ hx.1,encoded_model _ hx.2]
  simp [m]

#print axioms put_tail
#print axioms put_next
#print axioms f_encode
#print axioms g_encode
#print axioms coordinates
#print axioms encoded_model
#print axioms g_model_encode
end
end V2.Refine
