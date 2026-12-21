import ProofScan
import LibraryLaws
import Pin3Wire
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem node_bytes : NODES_BYTES = Result.ok 32032#usize := by
  have a : Array.index_usize SLOT_NODES 0#usize = Result.ok 347#usize := by rw [SLOT_NODES]; rfl
  have c : Array.index_usize SLOT_NODES 1#usize = Result.ok 347#usize := by rw [SLOT_NODES]; rfl
  have d : Array.index_usize SLOT_NODES 2#usize = Result.ok 307#usize := by rw [SLOT_NODES]; rfl
  simp only [NODES_BYTES,a,c,d,bind_ok,usize_add_result 347#usize 347#usize 694#usize (by simp),
    usize_add_result 694#usize 307#usize 1001#usize (by simp)]
  exact usize_mul_result _ _ _ (by simp)

theorem proof_size : PROOF_BYTES = Result.ok 65372#usize := by
  simp only [PROOF_BYTES,OFF_GEOMETRY,OFF_CERTIFICATE,nodes_start,node_bytes,CERTIFICATE_BYTES,
    GEOMETRY_BYTES,QUERIES,G_BYTES,bind_ok,
    usize_add_result 32440#usize 32032#usize 64472#usize (by simp),
    usize_mul_result 6#usize 2#usize 12#usize (by simp),
    usize_mul_result 12#usize 40#usize 480#usize (by simp),
    usize_add_result 64472#usize 480#usize 64952#usize (by simp),
    usize_mul_result 21#usize 20#usize 420#usize (by simp)]
  exact usize_add_result _ _ _ (by simp)

def magicBytes : Bytes := Pin3Wire.pin3MagicBytes
def wireHead (x : Bytes) :=
  x.length = 65372 ∧ x.take 16 = magicBytes ++ [2] ++ List.replicate 7 0

theorem header_split (s : Slice U8) (len : s.val.length = 65372) :
    wireHead (bytes s.val) ↔ (bytes s.val).take 8 = magicBytes ∧
      atByte s 8 = 2#u8 ∧ slice (bytes s.val) 9 7 = List.replicate 7 0 := by
  have n : (bytes s.val).length = 65372 := by rw [bytes_length,len]
  have hi : 8 < s.val.length := by omega
  have val : (bytes s.val)[8]? = some (byte (atByte s 8)) := by
    simp [atByte,bytes,List.getElem?_eq_getElem hi]
  have inj : byte (atByte s 8) = 2 ↔ atByte s 8 = 2#u8 := by
    simpa [bytes,show byte 2#u8 = 2 by rfl] using equal_bytes [atByte s 8] [2#u8]
  simp only [wireHead,n,true_and]
  constructor
  · intro h
    have a := congrArg (List.take 8) h
    have b := congrArg (fun x => x[8]?) h
    have c := congrArg (List.drop 9) h
    rw [List.take_take] at a
    change ((bytes s.val).take 16)[8]? = some 2 at b
    rw [List.getElem?_take,ite_eq_left (by decide),val,Option.some.injEq] at b
    rw [List.drop_take] at c
    exact ⟨a,inj.mp b,c⟩
  · rintro ⟨a,b,c⟩
    have h := List.take_append_drop 9 ((bytes s.val).take 16)
    rw [List.take_take,List.drop_take] at h
    have e : (bytes s.val).take 9 = magicBytes ++ [2] := by
      rw [List.take_succ_eq_append_getElem (by omega),a]
      rw [List.getElem?_eq_getElem (by omega)] at val
      rw [Option.some.inj val,inj.mpr b]
    exact h.symm.trans (congrArg₂ List.append e c)

#print axioms node_bytes
#print axioms proof_size
#print axioms header_split
end
end V2.Refine
