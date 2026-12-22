import Wire8
import Contracts8

namespace V2.Prover8.Witness
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange (Bytes)
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.Prover7.Withdrawal
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic alloc.vec
open V2.ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] log recordedProof body padded inverse atLine

def fromByte (b : UInt8) : U8 := UScalar.ofNatCore b.toNat b.toNat_lt

def vector (b : Bytes) (h : b.length ≤ 65372) : Vec U8 :=
  Vec.from (b.map fromByte) (by rw [List.length_map]; exact h.trans (usize_max_ge_big _ (by decide)))

theorem vector_bytes (b : Bytes) (h) : bytes (vector b h).val = b := by
  simp [vector,bytes,Function.comp_def,byte,fromByte]

theorem unique {v : Vec U8} {b : Bytes} (hb) (eq : bytes v.val = b) : v = vector b hb := by
  apply Vec.ext
  rw [vector,Vec.from_val,← eq,bytes,List.map_map]
  have f : fromByte ∘ byte = id := by
    funext x
    exact UScalar.val_eq_imp _ _ (byte_val x)
  rw [f,List.map_id]

def proofVec := vector recordedProof recorded_len.le
def paddedVec := vector padded padded_len.le
def hintVec := vector inverse (by rw [inverse_len]; decide)

theorem padded_bytes : bytes paddedVec.val = padded := vector_bytes _ _

private theorem take_prefix {a b c : Bytes} (e : a.length = 64472) :
    (a ++ b ++ c).take 64472 = a := by rw [List.append_assoc,← e,List.take_left]

theorem zero_tail : bytes proofVec.val = Wire.encode log 0 ∧
    bytes paddedVec.val = (bytes proofVec.val).take 64472 ++ List.replicate 900 0 := by
  rw [proofVec,vector_bytes,encode,padded_bytes,padded,recordedProof,take_prefix body_len]
  exact ⟨rfl,rfl⟩

def Ordered (q : Array U32 21#usize) := ∀ j : Fin 21,
  (Exchange.line (atLine j)).val = (q.val[j.val]'(by rw [q.property]; exact j.isLt)).val

theorem generated_hints (hie : ResultIsErrSpec) {q} (h : Ordered q) :
    f5w24_one_tx.compute_geometry_hints_f5 q = Result.ok (.Ok hintVec) := by
  obtain ⟨v,run,_,data⟩ := compute_geometry_hints_f5_refines hie q atLine h
  have eq : bytes v.val = inverse := by
    rw [← inverse_eq]
    unfold Wire.hintsAt
    rw [indices]
    exact data
  rw [run,unique (b := inverse) (by rw [inverse_len]; decide) eq]
  rfl

theorem buffer {r : ReplayIn} (prefixOK : bytes r.buf.val = body)
    (v : Vec U8) (h : v.val = (Vec.deref r.buf).val ++ List.replicate 900 0#u8) :
    v = paddedVec := by
  apply unique
  have e : (Vec.deref r.buf).val = r.buf.val := by simp [Vec.deref]
  rw [h,e,bytes,List.map_append,List.map_replicate,← bytes,prefixOK,padded]
  rfl

#print axioms zero_tail
#print axioms generated_hints
#print axioms buffer
end
end V2.Prover8.Witness
