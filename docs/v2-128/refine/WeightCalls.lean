import OutsideRun
import PreparedCoins
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

open Observed

theorem affine_step_run (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Buf35) (x y : Block) (out : Batch) (j : Usize)
    (ready : seeded buf d) (pre : BatchPrefix H d out j.val) (lo : 0 < j.val) (lt : j.val < 30) :
    ∃ v a b u, Returns H (TranscriptF5_sample_affine_g_loop_body s buf x y out j)
        (.cont (v,a,b,u,inc j)) [affineKey d j.val 0,affineKey d j.val 1] ∧ seeded v d ∧ BatchPrefix H d u (j.val+1) := by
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
  refine ⟨v,H (affineKey d j.val 0),H (affineKey d j.val 1),u,?_,⟨_,_,last⟩,pu⟩
  unfold t at ep
  simp only [TranscriptF5_sample_affine_g_loop_body,COLS,show j < 30#usize from lt,
    ↓reduceIte,ep,eq,ev,Aeneas.Std.lift,returns_ok,askInto,returns_digest h,key_one,
    Array.val_to_slice,l,r,ez,eu,inc,returns_pure]
  exact ⟨_,rfl,[],rfl,trivial,rfl⟩

def weightKeys (d : Block) (i n : ℕ) :=
  (List.range' (i-1) n).flatMap fun j => [affineKey d (j+1) 0,affineKey d (j+1) 1]

theorem affine_loop_run (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Buf35) (x y : Block) (out : Batch) (j : Usize)
    (ready : seeded buf d) (pre : BatchPrefix H d out j.val) (lo : 0 < j.val) (le : j.val ≤ 30) :
    ∃ v u, Returns H (TranscriptF5_sample_affine_g_loop s buf x y out j)
        (v,u) (weightKeys d j.val (30-j.val)) ∧ seeded v d ∧ BatchPrefix H d u 30 := by
  generalize e : 30-j.val = n
  induction n generalizing buf x y out j with
  | zero =>
    have stop : j.val = 30 := by omega
    refine ⟨buf,out,?_,ready,stop ▸ pre⟩
    unfold TranscriptF5_sample_affine_g_loop
    apply returns_done h
    simp only [TranscriptF5_sample_affine_g_loop_body,COLS,
      show ¬j < 30#usize from Nat.not_lt.mpr stop.ge,↓reduceIte,returns_pure,
      weightKeys,stop,Nat.sub_self,List.range'_zero,List.flatMap_nil,and_self]
  | succ n ih =>
    have lt : j.val < 30 := by omega
    obtain ⟨v,a,b,u,run,r,p⟩ := affine_step_run H h s d buf x y out j ready pre lo lt
    have next : (inc j).val = j.val+1 := next_val j 30#usize lt
    obtain ⟨w,z,tail,c,g⟩ := ih v a b u (inc j) r (by rw [next]; exact p)
      (by omega) (by omega) (by omega)
    refine ⟨w,z,?_,c,g⟩
    unfold TranscriptF5_sample_affine_g_loop at tail ⊢
    rw [weightKeys,List.range'_succ,List.flatMap_cons,Nat.sub_add_cancel lo]
    rw [weightKeys,next,Nat.add_sub_cancel] at tail
    exact returns_cont h _ _ run tail

#print axioms affine_step_run
#print axioms affine_loop_run
end
end V2.Refine
