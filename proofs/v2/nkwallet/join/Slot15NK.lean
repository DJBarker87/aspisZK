import nkwallet.join.NodeSplit15NK
import nkwallet.join.Layout14NK
noncomputable section
namespace V2.Coupling.NK.Fifteen
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 V2.ProverRefine2 V2.ProverRefine2.NK ProverRefine4.NK
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
private theorem usize_sub_wrap_eq (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  rw [Usize.wrapping_sub_val_eq]
  have ha : a.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact a.hBounds
  have hrew : a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem vec_deref_val_w {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _

theorem append_slot_refines (pref mp : alloc.vec.Vec U8) (cap : Usize)
    (hcap : cap.val ≤ 1024) (hpref : pref.val.length ≤ 100000)
    (hle : mp.val.length ≤ 32 * cap.val) :
    ∃ pref2 : alloc.vec.Vec U8,
      f5w24_prover.append_paths.append_slot pref mp cap = Result.ok (core.result.Result.Ok (), pref2) ∧
      pref2.val.length = pref.val.length + 32 * cap.val ∧
      V2.ProverRefine2.bytes pref2.val = V2.ProverRefine2.bytes pref.val ++
        (V2.ProverRefine2.bytes mp.val ++ List.replicate (32 * cap.val - mp.val.length) 0) := by
  have h32 : (32#usize).val = 32 := rfl
  let sb := Usize.wrapping_mul cap 32#usize
  have hsb : sb.val = 32 * cap.val := by
    rw [usize_mul_wrap_eq cap 32#usize (by rw [h32]; omega), h32]; omega
  have hnot_gt : ¬ (alloc.vec.Vec.len mp > sb) := by
    change ¬ (mp.val.length > sb.val); omega
  obtain ⟨pref1, hext, hp1_v⟩ := vec_extend_u8 pref (alloc.vec.Vec.deref mp)
    (by rw [vec_deref_val_w]; omega)
  have hp1_len : pref1.val.length = pref.val.length + mp.val.length := by
    rw [hp1_v, List.length_append, vec_deref_val_w]
  let rem_u := Usize.wrapping_sub sb (alloc.vec.Vec.len mp)
  have hrem_v : rem_u.val = 32 * cap.val - mp.val.length := by
    rw [usize_sub_wrap_eq sb (alloc.vec.Vec.len mp) (by change mp.val.length ≤ sb.val; omega), hsb]; rfl
  let target := Usize.wrapping_add (alloc.vec.Vec.len pref1) rem_u
  have htar_v : target.val = pref.val.length + 32 * cap.val := by
    rw [usize_add_wrap_eq (alloc.vec.Vec.len pref1) rem_u (by change pref1.val.length + rem_u.val ≤ 2 ^ 30; omega),
        hrem_v]; change pref1.val.length + (32 * cap.val - mp.val.length) = _; omega
  obtain ⟨pref2, hres, hp2_v⟩ := vec_resize_u8_ok pref1 target 0#u8 (by omega) (by omega)
  refine ⟨pref2, ?_, by rw [hp2_v, List.length_append, List.length_replicate]; omega, ?_⟩
  · unfold f5w24_prover.append_paths.append_slot
    rw [bind_lift]; dsimp only [sb] at hnot_gt
    rw [ite_eq_right hnot_gt]; dsimp only
    rw [hext, bind_ok, bind_lift, bind_lift]
    dsimp only [rem_u, target] at hres
    rw [hres, bind_ok]
  · rw [hp2_v, bytes_append, hp1_v, bytes_append, vec_deref_val_w, List.append_assoc]
    apply congrArg (V2.ProverRefine2.bytes pref.val ++ ·)
    apply congrArg (V2.ProverRefine2.bytes mp.val ++ ·)
    rw [show target.val - (pref.val ++ mp.val).length = 32 * cap.val - mp.val.length by rw [List.length_append]; omega]
    simp [V2.ProverRefine2.bytes, V2.ProverRefine2.byte]


#print axioms append_slot_refines
end V2.Coupling.NK.Fifteen
