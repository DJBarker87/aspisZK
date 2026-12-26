import Draws
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

def stateKey (d : Block) (a b c : U8) := octets (value d) ++ [2,byte a,byte b,byte c]

theorem write_counters (buf : Scratch) (d : Block) (h : ActiveDraw buf d) (a b c : U8) :
    ∃ u v w z, Array.update buf 32#usize 2#u8 = Result.ok u ∧
      Array.update u 33#usize a = Result.ok v ∧ Array.update v 34#usize b = Result.ok w ∧
      Array.update w 35#usize c = Result.ok z ∧ bytes z.val = stateKey d a b c := by
  obtain ⟨u,eu,ru⟩ := set_byte buf 32#usize 2#u8 (by simp)
  obtain ⟨v,ev,rv⟩ := set_byte u 33#usize a (by simp)
  obtain ⟨w,ew,rw'⟩ := set_byte v 34#usize b (by simp)
  obtain ⟨z,ez,rz⟩ := set_byte w 35#usize c (by simp)
  obtain ⟨k,x,y,eq⟩ := h
  have len : d.val.length = 32 := d.property
  refine ⟨u,v,w,z,eu,ev,ew,ez,?_⟩
  rw [rz,rw',rv,ru,eq]
  simp only [UScalar.ofNatCore_val_eq]
  rw [List.set_append_right _ _ (by omega),List.set_append_right _ _ (by omega),
    List.set_append_right _ _ (by omega),List.set_append_right _ _ (by omega),
    len,stateKey,octets_value]
  simp [bytes,show byte 2#u8 = 2 from rfl]

def Different (u v w : QuinticCirclePoint) :=
  ¬samePoint u v ∧ ¬samePoint u w ∧ ¬samePoint v w

open scoped Classical in
theorem draw_finish (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (buf : Scratch) (old : Block) (ready : ActiveDraw buf d)
    (u v w : QuinticCirclePoint) (a b c : U8) :
    sample_ood_f_simul_loop0 sha s buf old (triple u v w) (triple a b c) 3#u8 =
      Result.ok (if Different u v w then some (triple u v w,H (stateKey d a b c)) else none) := by
  obtain ⟨p,ep,rp⟩ := point_compare u v
  obtain ⟨q,eq,rq⟩ := point_compare u w
  obtain ⟨r,er,rr⟩ := point_compare v w
  obtain ⟨i,j,k,l,ei,ej,ek,el,rl⟩ := write_counters buf d ready a b c
  have call (parts : Slice (Slice U8)) (o : Block) :
      SolanaDigest.Insts.Aspis_coreDigestDigest32.digest_into s parts o =
        Result.ok (H (keyBytes parts)) := h parts
  have read {α : Type} (x y z : α) :
      Array.index_usize (triple x y z) 0#usize = Result.ok x ∧
      Array.index_usize (triple x y z) 1#usize = Result.ok y ∧
      Array.index_usize (triple x y z) 2#usize = Result.ok z := ⟨rfl,rfl,rfl⟩
  obtain ⟨u0,u1,u2⟩ := read u v w
  obtain ⟨a0,a1,a2⟩ := read a b c
  unfold sample_ood_f_simul_loop0
  rw [loop]
  simp only [sample_ood_f_simul_loop0.body,lt_self_iff_false,↓reduceIte,u0,u1,u2,a0,a1,a2,
    ep,eq,er,ei,ej,ek,el,bind_ok,bind_lift,call,key_one,Array.val_to_slice,rl,Different,← rp,← rq,← rr]
  cases p <;> cases q <;> cases r <;> simp

#print axioms write_counters
#print axioms draw_finish
end
end V2.Refine
