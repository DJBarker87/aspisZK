import Digest
import Formats

namespace V2.WalletWire
open Aeneas Aeneas.Std AspisV2Client f5w24_prover.client_wallet
open KeysProof.R13.Identity (Octet Quad little littleEndian)
open ClientProof (Raw Words agrees canonical)
set_option maxHeartbeats 550000

def octet (b : U8) : Octet := ⟨b.val,by simpa [UScalar.size_def] using b.hSize⟩
def bytes (d : Raw) := d.val.map octet
def group (d : Raw) (j : Fin 10) : Quad :=
  fun k => octet (d.val[4*j.val+k.val]?.getD 0#u8)

-- The byte recursion is the one in funds12/CanonicalOffer.lean.
private theorem leStep (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat =
      b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
  rw [BitVec.fromLEBytes, BitVec.or_comm,
    ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  have hw : 8 * (b :: bs).length = 8 * bs.length + 8 := by simp [Nat.mul_add]
  have hb := (BitVec.fromLEBytes bs ++ b).isLt
  rw [BitVec.toNat_setWidth, hw, Nat.mod_eq_of_lt hb,BitVec.toNat_append_eq_mul_add]
  simp only [Nat.reducePow]
  omega

theorem rustWord (d : Raw) (j : Fin 10) :
    (ClientProof.word d j.val).val = (little (group d j)).val := by
  rw [littleEndian]
  let b := fun i => d.val[4*j.val+i]?.getD 0#u8
  let arr := Array.make 4#usize [b 0,b 1,b 2,b 3]
  change (core.num.U32.from_le_bytes arr).val = _
  have e : (core.num.U32.from_le_bytes arr).val =
      (BitVec.fromLEBytes (arr.val.map U8.bv)).toNat := by
    unfold core.num.U32.from_le_bytes UScalar.val
    rw [BitVec.toNat_cast]
  have data : arr.val = [b 0,b 1,b 2,b 3] := Array.make_val _ _ _
  rw [e,data]
  rw [List.map_cons,leStep,List.map_cons,leStep,List.map_cons,leStep,List.map_cons,leStep,List.map_nil]
  rfl

private theorem sizeMany {A : Type} (c : Codec A) (n : Nat) (width : Nat)
    (sz : ∀ a, (c.put a).length = width) (x : Fin n → A) :
    ((Codec.many c n).put x).length = n*width := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    change (c.put (x 0) ++ (Codec.many c n).put (fun j => x j.succ)).length = _
    rw [List.length_append,sz,ih,Nat.succ_mul,Nat.add_comm]

theorem digestLength (v : Digest) : (digest.put v).length = 40 :=
  sizeMany _ 10 4 (fun _ => rfl) v

private theorem offset {A : Type} (c : Codec A) (n width : Nat)
    (sz : ∀ a, (c.put a).length = width) (v : Fin n → A) (j : Fin n) (k : Fin width) :
    ((Codec.many c n).put v)[width*j.val+k.val]? = (c.put (v j))[k.val]? := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    change (c.put (v 0) ++ (Codec.many c n).put (fun i => v i.succ))[_]? = _
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add]
      exact List.getElem?_append_left (by rw [sz]; exact k.isLt)
    | succ i =>
      rw [Fin.val_succ,Nat.mul_succ,List.getElem?_append_right (by rw [sz]; omega),sz,
        show width*i.val+width+k.val-width = width*i.val+k.val by omega]
      exact ih _ i

theorem digestByte (v : Digest) (j : Fin 10) (k : Fin 4) :
    (digest.put v)[4*j.val+k.val]? = some (little.symm (v j).val k) := by
  rw [digest,offset (limited 2147483647) 10 4 (fun _ => rfl) v j k]
  have h : ∀ x : Quad, ((Codec.many Codec.byte 4).put x)[k.val]? = some (x k) := by
    intro x
    rw [show k.val = 1*k.val+(0 : Fin 1).val by simp,
      offset Codec.byte 4 1 (fun _ => rfl) x k 0]
    rfl
  exact h _

theorem coordinates (d : Raw) (v : Digest) :
    digest.parse (bytes d) = some v ↔
      ∀ j : Fin 10, (ClientProof.word d j.val).val = (v j).val.val := by
  rw [Codec.exactBytes]
  have atByte (j : Fin 10) (k : Fin 4) :
      (bytes d)[4*j.val+k.val]? = some (group d j k) := by
    have len : d.val.length = 40 := d.property
    simp only [bytes,List.getElem?_map,group,List.getElem?_eq_getElem (show 4*j.val+k.val < d.val.length by omega)]
    rfl
  constructor
  · intro e j
    rw [rustWord]
    have eq : group d j = little.symm (v j).val := by
      funext k
      exact Option.some.inj ((atByte j k).symm.trans (e ▸ digestByte v j k))
    rw [eq,Equiv.apply_symm_apply]
  · intro h
    apply List.ext_getElem (by rw [bytes,List.length_map,digestLength]; exact d.property)
    intro i hi hv
    rw [digestLength] at hv
    let j : Fin 10 := ⟨i/4,by omega⟩
    let k : Fin 4 := ⟨i%4,by omega⟩
    have hi' : 4*j.val+k.val = i := Nat.div_add_mod _ _
    have row : group d j = little.symm (v j).val := by
      apply little.eq_symm_apply.mpr
      exact Fin.ext ((rustWord d j).symm.trans (h j))
    have a := atByte j k
    have b := digestByte v j k
    rw [row,hi'] at a
    rw [hi'] at b
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
      (a.trans (b.symm.trans (List.getElem?_eq_getElem (by rw [digestLength]; exact hv)))))

theorem clientDecoder (d : Raw) :
    (∃ (v : Digest) (a : Words), digest.parse (bytes d) = some v ∧
      dg24 d = .ok (.Ok a) ∧ ∀ j : Fin 10, (a.val[j.val]?.getD 0#u32).val = (v j).val.val) ∨
    (digest.parse (bytes d) = none ∧ dg24 d = .ok (.Err ())) := by
  rcases ClientProof.digest d with ⟨valid,a,same,ok⟩ | ⟨invalid,err⟩
  · let v : Digest := fun j => ⟨⟨(ClientProof.word d j.val).val,by simpa [UScalar.size_def] using (ClientProof.word d j.val).hSize⟩,
      valid _ j.isLt⟩
    refine .inl ⟨v,a,(coordinates d v).mpr (fun _ => rfl),ok,?_⟩
    intro j
    rw [same _ j.isLt]
    rfl
  · refine .inr ⟨?_,err⟩
    cases e : digest.parse (bytes d) with
    | none => rfl
    | some v =>
      exfalso
      apply invalid
      intro i hi
      rw [(coordinates d v).mp e ⟨i,hi⟩]
      exact (v ⟨i,hi⟩).property

#print axioms coordinates
#print axioms clientDecoder
end V2.WalletWire
