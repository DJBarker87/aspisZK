import Pair8

namespace V2.Prover8.Term
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP
open V2.ProverRefine2 V2.ProverRefine3
open aspis_core.field.quintic aspis_statement.pool_v1.f5w24_terminal
open aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def transfer : Variant24 → Bool
  | .Withdrawal => false
  | .PrivateTransfer => true

/-- The input leaf is block 4. The output leaf is block 33.
Only withdrawal fixes the right child on the output row. -/
theorem leaf_init (sel : Selectors24) (v : Variant24) (b : Prepared) (full : Quintic)
    (hb : built b) (hf : CanonF full) {x y : F}
    (hx : At sel.high 4 x) (hy : At sel.high 33 y) :
    ∃ i pair right occ,
      (∀ {T : Type} (k : Quintic → Quintic → Prepared → Quintic → Result T),
        leafInit sel v b full k = k i pair right occ) ∧
      CanonF i ∧ absF i = x * absF b.value ∧
      CanonF pair ∧ absF pair = x * absF b.value + y * absF b.value ∧
      built right ∧ absF right.value =
        (if transfer v then absF full else absF full + y * absF b.value) ∧
      CanonF occ ∧ absF occ = (if transfer v then y * absF b.value else 0) := by
  obtain ⟨u,hu,cu,vu⟩ := hx
  obtain ⟨w,hw,cw,vw⟩ := hy
  obtain ⟨i,ei,ci,vi⟩ := prepared_mul b u hb cu
  obtain ⟨o,eo,co,vo⟩ := prepared_mul b w hb cw
  obtain ⟨p,ep,cp,vp⟩ := f_add i o ci co
  rw [vu] at vi
  rw [vw] at vo
  rw [vi,vo] at vp
  cases v with
  | PrivateTransfer =>
    obtain ⟨r,er,vr,cr⟩ := build_multiplier full hf
    refine ⟨i,p,r,o,?_,ci,vi,cp,vp,cr,congrArg absF vr,co,vo⟩
    intro T k
    simp only [leafInit,array_index_of_getElem? sel.high 4#usize hu,
      array_index_of_getElem? sel.high 33#usize hw,ei,eo,ep,er,bind_ok]
    rfl
  | Withdrawal =>
    obtain ⟨f,ef,cf,vf⟩ := f_add full o hf co
    obtain ⟨r,er,vr,cr⟩ := build_multiplier f cf
    refine ⟨i,p,r,Quintic.ZERO,?_,ci,vi,cp,vp,cr,?_,quintic_zero_canon,quintic_zero_abs⟩
    · intro T k
      simp only [leafInit,array_index_of_getElem? sel.high 4#usize hu,
        array_index_of_getElem? sel.high 33#usize hw,ei,eo,ep,ef,er,bind_ok]
      rfl
    · rw [vr,vf,vo]; rfl

theorem tweak :
    CanonM31 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK ∧
    algebraMap M F (absM31 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK) =
      0x41531005 := by
  rw [aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK]
  constructor
  · unfold CanonM31; decide
  · change algebraMap M F (↑(1095962629 : ℕ)) = 0x41531005
    rw [map_natCast]
    norm_num

theorem adjust (z : Array Quintic 24#usize) (i pair occ node : Quintic)
    (ci : CanonF i) (cp : CanonF pair) (co : CanonF occ) (cn : CanonF node)
    {x : F} (hx : At z 22 x) :
    ∃ u v, (∀ {T : Type} (k : Quintic → Quintic → Result T),
        adjustments z i pair occ node k = k u v) ∧
      CanonF u ∧ absF u = absF i * x + absF occ ∧
      CanonF v ∧ absF v = absF node * 0x41531005 + absF pair := by
  obtain ⟨p,hp,cap,vp⟩ := hx
  obtain ⟨a,ea,ca,va⟩ := f_mul i p ci cap
  obtain ⟨u,eu,cu,vu⟩ := f_add a occ ca co
  obtain ⟨w,ew,cw,vw⟩ := f_mul_m31 node _ cn tweak.1
  obtain ⟨v,ev,cv,vv⟩ := f_add w pair cw cp
  refine ⟨u,v,?_,cu,by rw [vu,va,vp],cv,by rw [vv,vw,tweak.2]⟩
  intro T k
  simp only [adjustments,array_index_of_getElem? z 22#usize hp,ea,eu,ew,ev,bind_ok]

/-- Subtracting the two translated corrections gives the selected pair
residuals of initialD1 and the ordinary node residual for all other nodes. -/
theorem pair_residuals (s : Payment.Statement) (z : Payment.State) (i o n : F) :
    (i+o+n)*z 22 - (i*z 22 + (if s.transfer then o else 0)) =
      i * Payment.initialD1 s 4 z 22 + o * Payment.initialD1 s 33 z 22 + n * z 22 ∧
    (i+o+n)*z 23 - ((i+o+n)*0x41531005 + (i+o)) =
      i * Payment.initialD1 s 4 z 23 + o * Payment.initialD1 s 33 z 23 +
        n * (z 23 - 0x41531005) := by
  have a : Payment.node 4 := by unfold Payment.node; omega
  have b : Payment.node 33 := by unfold Payment.node; omega
  constructor <;> cases h : s.transfer <;> norm_num [Payment.initialD1,a,b,h] <;> ring

/-- The two B3 contributions passed to the shared accumulator, for either variant. -/
theorem occupancy (packed z : Array Quintic 24#usize) (v : Variant24)
    (sel : Selectors24) (weight : Quintic) (state : Payment.State)
    (row : Selectors24.row sel 1017#usize = Result.ok weight)
    (h0 : At z 0 (state 0)) (h1 : At z 1 (state 1)) :
    ∃ a b, add_occupancy_lanes_24 packed v z sel =
      add_preweighted_shared packed 0#usize (Array.to_slice (Array.make 2#usize [a,b])) weight ∧
      CanonF a ∧ absF a = Payment.occupancyB3 state 0 ∧
      CanonF b ∧ absF b = Payment.occupancyB3 state 1 := by
  obtain ⟨o,ho,co,vo⟩ := h0
  obtain ⟨s,hs,cs,vs⟩ := h1
  obtain ⟨p,ep,cp,vp⟩ := f_sub o Quintic.ONE co canon_quintic_one
  obtain ⟨a,ea,ca,va⟩ := f_mul o p co cp
  obtain ⟨q,eq,cq,vq⟩ := f_sub Quintic.ONE o canon_quintic_one co
  obtain ⟨b,eb,cb,vb⟩ := f_mul s q cs cq
  have idx : (Usize.wrapping_mul 16#usize VALUE_AUX_BLOCK).wrapping_add 9#usize = 1017#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,Usize.wrapping_mul_val_eq,VALUE_AUX_BLOCK]
    simp only [UScalar.ofNatCore_val_eq]
    have h := usize_size_ge
    rw [Nat.mod_eq_of_lt (show 16*63 < UScalar.size .Usize by omega),
        Nat.mod_eq_of_lt (show 16*63+9 < UScalar.size .Usize by omega)]
  refine ⟨a,b,?_,ca,?_,cb,?_⟩
  · simp only [add_occupancy_lanes_24,bind_lift,idx,row,array_index_of_getElem? z 0#usize ho,
      array_index_of_getElem? z 1#usize hs,ep,ea,eq,eb,bind_ok]
  · rw [va,vp,vo,absF_one]; rfl
  · rw [vb,vq,vo,vs,absF_one]; rfl

#print axioms occupancy
#print axioms leaf_init
#print axioms adjust
#print axioms pair_residuals
end
end V2.Prover8.Term
