import Replay8

namespace V2.Prover12.Geo
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_core.field f5w24_one_tx
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem cut {n : ℕ} (f : Fin n → Bytes) (w : ℕ) (h : ∀ i, (f i).length = w) (i : Fin n) :
    (((List.ofFn f).flatten.drop (w*i.val)).take w) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.mul_zero,List.drop_zero]
      exact List.take_left' (h 0)
    · rw [Fin.val_succ,Nat.mul_succ,Nat.add_comm,← List.drop_drop,
        show (f 0 ++ _).drop w = _ from List.drop_left' (h 0)]
      exact ih _ (fun k => h k.succ) j

def rowAt (li : Line₁) :=
  (List.ofFn (fun k : Fin 5 => le32 ((Exchange.Strict.Run.divisor li k)⁻¹).val)).flatten

theorem row_len (li : Line₁) : (rowAt li).length = 20 := by
  simp [rowAt,List.ofFn_succ,le32]

abbrev call := checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call

theorem accepted (d : U32) (hd : CanonM31 d) (nz : absM31 d ≠ 0)
    (s : Slice U8) (len : s.val.length = 4) (hs : bytes s.val = le32 ((absM31 d)⁻¹).val) :
    ∃ u, call () (d,s) = .ok (.Ok u) ∧ CanonM31 u ∧ absM31 u = (absM31 d)⁻¹ := by
  let a := Array.from s.val (show s.val.length = (4#usize).val from len)
  have arr : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s =
      Result.ok (.Ok a) := by simp [core.array.TryFromArrayCopySlice.try_from, Slice.length, len, a]
  let u := core.num.U32.from_le_bytes a
  have val : u.val = ((absM31 d)⁻¹).val := by
    rw [show u = _ from rfl, codec_u32_from_le_bytes]
    rw [show a.val = s.val by simp [a]]
    rw [hs]
    have hlt := ((absM31 d)⁻¹).val_lt
    change _ < 2147483647 at hlt
    unfold Payload.word le32
    simp only [Nat.zero_add,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,Nat.toUInt8,UInt8.toNat_ofNat']
    omega
  have cu : CanonM31 u := by rw [CanonM31,val]; exact ((absM31 d)⁻¹).val_lt
  have eu : absM31 u = (absM31 d)⁻¹ := by rw [absM31,val,ZMod.natCast_zmod_val]
  obtain ⟨m,em,cm,vm⟩ := m31_mul_refines u d cu hd
  rw [eu,inv_mul_cancel₀ nz] at vm
  have one : m = M31.ONE := by
    apply UScalar.val_eq_imp
    rw [← ZMod.val_natCast_of_lt cm]
    change (absM31 m).val = _
    rw [vm,M31.ONE]
    rfl
  have lt : ¬ u ≥ aspis_core.field.P := by
    change ¬ aspis_core.field.P.val ≤ u.val
    rw [emitted_P_val]
    exact Nat.not_le.mpr cu
  refine ⟨u,?_,cu,eu⟩
  rw [one] at em
  simp only [call,checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call,
    Aeneas.Std.uncurry,arr,bind_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_lift,
    show core.num.U32.from_le_bytes a = u from rfl,lt,↓reduceIte,em]
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,M31.Insts.CoreCmpPartialEqM31.eq,bind_ok]

#print axioms accepted
end
end V2.Prover12.Geo
