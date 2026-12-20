import FoldPair
import Parent
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

abbrev Batch := Array Decic 30#usize
abbrev Buf35 := Array U8 35#usize

def seeded (buf : Buf35) (d : Block) := ∃ a b, buf.val = d.val ++ [1#u8,a,b]

def affineKey (d : Block) (i : ℕ) (k : UInt8) := octets (value d) ++ [1,i.toUInt8,k]

def weight (H : Bytes → Block) (d : Block) (i : ℕ) :=
  if i = 0 then 1 else pairedCoin (H (affineKey d i 0)) (H (affineKey d i 1))

def BatchPrefix (H : Bytes → Block) (d : Block) (out : Batch) (n : ℕ) :=
  ∀ i < n, ∃ z, out.val[i]? = some z ∧ CanonG z ∧ absG z = weight H d i

theorem batch_next {H : Bytes → Block} {d : Block} {out : Batch} {j : Usize}
    (pre : BatchPrefix H d out j.val) (lt : j.val < 30)
    {z : Decic} (hz : CanonG z) (e : absG z = weight H d j.val) :
    ∃ out', Array.update out j z = Result.ok out' ∧ BatchPrefix H d out' (j.val+1) := by
  refine ⟨Aeneas.Std.Array.set out j z,by simp [Array.update,Aeneas.Std.Array.set,lt],?_⟩
  intro i hi
  rw [Array.set_val_eq]
  by_cases eq : j.val = i
  · subst i
    exact ⟨z,by simp [lt],hz,e⟩
  rw [List.getElem?_set_ne eq]
  exact pre i (by omega)

theorem affine_step (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Buf35) (x y : Block) (out : Batch) (j : Usize)
    (ready : seeded buf d) (pre : BatchPrefix H d out j.val) (lo : 0 < j.val) (lt : j.val < 30) :
    ∃ v a b u, TranscriptF5.sample_affine_g_loop.body sha s buf x y out j =
        Result.ok (.cont (v,a,b,u,inc j)) ∧ seeded v d ∧ BatchPrefix H d u (j.val+1) := by
  obtain ⟨i,k,e⟩ := ready
  let t := UScalar.cast .U8 j
  have cast : t.val = j.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show j.val < 256 by omega)
  obtain ⟨p,ep,rp⟩ := set_byte buf 33#usize t (by simp)
  obtain ⟨q,eq,rq⟩ := set_byte p 34#usize 0#u8 (by simp)
  obtain ⟨v,ev,rv⟩ := set_byte q 34#usize 1#u8 (by simp)
  have len : d.val.length = 32 := d.property
  have first : q.val = d.val ++ [1#u8,t,0#u8] := by
    rw [rq,rp,e,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,
      List.set_append_right _ _ (by omega),List.set_append_right _ _ (by omega),len]
    rfl
  have last : v.val = d.val ++ [1#u8,t,1#u8] := by
    rw [rv,first,UScalar.ofNatCore_val_eq,List.set_append_right _ _ (by omega),len]
    rfl
  have l : bytes q.val = affineKey d j.val 0 := by
    rw [first,affineKey,octets_value,← cast]
    simp only [bytes,List.map_append]; rfl
  have r : bytes v.val = affineKey d j.val 1 := by
    rw [last,affineKey,octets_value,← cast]
    simp only [bytes,List.map_append]; rfl
  obtain ⟨z,ez,cz,rz⟩ := ordinary_pair (H (affineKey d j.val 0)) (H (affineKey d j.val 1))
  obtain ⟨u,eu,pu⟩ := batch_next pre lt cz (by rw [weight,ite_eq_right lo.ne',rz])
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := h parts
  refine ⟨v,H (affineKey d j.val 0),H (affineKey d j.val 1),u,?_,⟨_,_,last⟩,pu⟩
  unfold t at ep
  simp only [TranscriptF5.sample_affine_g_loop.body,COLS,show j < 30#usize from lt,
    ↓reduceIte,ep,eq,ev,bind_lift,bind_ok,call,key_one,Array.val_to_slice,l,r,ez,eu,inc]

#print axioms batch_next
#print axioms affine_step
end
end V2.Refine
