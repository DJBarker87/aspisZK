import AspisBlitzRustConvW4Budget
import AspisBlitzRustConvW4Clone
import AspisDigClaimsFields
import AspisDigDecodeK

/-! Target 3: Row 25 `r1_semantic.claims` under the second proposed library-contract
row (`ProposedClaimsBoxArray3Success`) and the first proposed allocation row
(`ProposedVerifierTryReserveExactSuccess25015`), plus the general `decode_k`
converse for rows 14..26. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW6
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Relation AspisRefine.Messages
open AspisR1 OraclePortCompactDraft
open AspisBlitzRustConvW4

/-- PROPOSED second library-contract row (not adopted, not assumed):
For a length-3 vector of `[QM31; 29]` (1,392 payload bytes), `Vec::into_boxed_slice`
succeeds preserving length 3, and `Box::<[T; 3]>::try_from` succeeds on any
length-3 boxed slice of `[QM31; 29]`. -/
def ProposedClaimsBoxArray3Success : Prop :=
  (∀ (v : alloc.vec.Vec (Array aspis_core.field.QM31 29#usize)),
    v.val.length = 3 →
    ∃ s : Slice (Array aspis_core.field.QM31 29#usize),
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global v = .ok s ∧
      s.val.length = 3) ∧
  (∀ (s : Slice (Array aspis_core.field.QM31 29#usize)),
    s.val.length = 3 →
    ∃ a : Array (Array aspis_core.field.QM31 29#usize) 3#usize,
      BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize s = .ok (.Ok a))

/-- General converse of `decode_k` for any field-element record (`14 ≤ self.row.val`,
`k ≤ 29`, `off + k ≤ n ≤ 116`): constructs the native `Array QM31 k` with canonicality
and exact algebraic values. -/
theorem decode_k_low_converse (k : Usize) (hk : k.val ≤ 29)
    (self : r1_wire.ValidatedRecord) (hrow : 14 ≤ self.row.val)
    (n : Nat) (hn : n ≤ 116)
    (hlen : self.framed.val.length = 5 + 32 * n)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (hx : SelectedFieldSequenceCodec.decodeLow n
      (codecModelBytes (nativeSlice self.framed 5 (32 * n))) = some xs)
    (off : Usize) (hoff : off.val + k.val ≤ n) :
    ∃ out : Array aspis_core.field.QM31 k,
      r1_wire.ValidatedRecord.decode_k k self off = .ok (.Ok out) ∧
      ∀ j : Fin k.val, CanonQM31 (arrayAt out j) ∧
        algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
          (absQM31 (arrayAt out j)) = (xs ⟨off.val + j.val, by have := j.isLt; omega⟩).val := by
  let body := nativeSlice self.framed 5 (32 * n)
  let selected := nativeSlice body (32 * off.val) (32 * k.val)
  have hs : SelectedFieldSequenceCodec.decodeLow k.val (codecModelBytes selected) =
      some (fun j => xs ⟨off.val + j.val, by have := j.isLt; omega⟩) := by
    rw [nativeSlice_bytes]
    exact low_sequence_window _ n off.val k.val xs hx hoff
  obtain ⟨decoded, hd, ed⟩ := validated_values_low k (by omega) selected _ hs
  refine ⟨decoded, ?_, ed⟩
  unfold r1_wire.ValidatedRecord.decode_k
  have hge : ¬ (self.row < 14#u8) := by scalar_tac
  rw [ite_eq_right hge]
  rw [checked_mul_small off 32#usize (by scalar_tac),
      checked_mul_small k 32#usize (by scalar_tac)]
  simp only [lift, bind_ok]
  rw [checked_add_small _ _ (by scalar_tac)]
  simp only [lift, bind_ok]
  have hb : r1_wire.ValidatedRecord.payload self = .ok body := by
    simp only [r1_wire.ValidatedRecord.payload, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index, Slice.length, UScalar.le_equiv]
    simp only [show (5#usize).val = 5 from rfl, show 5 ≤ self.framed.val.length by omega, ite_true]
    congr 1
    apply Slice.ext
    simp [body, nativeSlice, hlen]
  rw [hb, bind_ok]
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) body
      { start := Usize.ofNat (off.val * (32#usize).val) (by scalar_tac),
        «end» := Usize.ofNat
          ((Usize.ofNat (off.val * (32#usize).val) (by scalar_tac)).val +
            (Usize.ofNat (k.val * (32#usize).val) (by scalar_tac)).val) (by scalar_tac) } =
        .ok (some selected) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
      UScalar.ofNat, UScalar.ofNatCore_val_eq, show (32#usize).val = 32 from rfl,
      Slice.length, UScalar.le_equiv]
    have bl : body.val.length = 32 * n := by simp [body, nativeSlice, hlen]
    simp only [show off.val * 32 ≤ off.val * 32 + k.val * 32 by omega,
      show off.val * 32 + k.val * 32 ≤ body.val.length by omega, true_and, ite_true]
    congr 2
    apply Slice.ext
    simp [selected, nativeSlice, List.slice, Nat.mul_comm]
  rw [hget, bind_ok]
  change (do let z ← r1_wire.validated_values k selected; Result.ok (core.result.Result.Ok z : core.result.Result _ r1_wire.Error)) = Result.ok (core.result.Result.Ok decoded)
  rw [hd, bind_ok]

/-- Row 25 `r1_semantic.claims` converse under the two named owner proposals
(`ProposedVerifierTryReserveExactSuccess25015` and `ProposedClaimsBoxArray3Success`)
and the adopted `tryReserveExact` preservation contract. -/
theorem claims_converse
    (alloc : ProposedVerifierTryReserveExactSuccess25015)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (box3 : ProposedClaimsBoxArray3Success)
    (p : r1_wire.Prefix) (vr : r1_wire.ValidatedRecord)
    (c0 c1 c2 : Array aspis_core.field.QM31 29#usize)
    (hvr : r1_wire.Prefix.validated_record p 25#u8 = .ok (.Ok vr))
    (h0 : r1_wire.ValidatedRecord.decode_k 29#usize vr 0#usize = .ok (.Ok c0))
    (h1 : r1_wire.ValidatedRecord.decode_k 29#usize vr 29#usize = .ok (.Ok c1))
    (h2 : r1_wire.ValidatedRecord.decode_k 29#usize vr 58#usize = .ok (.Ok c2)) :
    ∃ claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize,
      r1_semantic.claims p = .ok (.Ok claims) ∧
      ∀ j : Fin 3, arrayAt claims j = ![c0, c1, c2] j := by
  let zero29 := Array.repeat 29#usize aspis_core.field.QM31.ZERO
  obtain ⟨vec, hvec, hveclen⟩ := filled_success 25015 alloc reserve
    .qm31x29 (Array.Insts.CoreMarkerCopy 29#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
    3#usize zero29 (qm31_array_clone 29#usize zero29) (by decide)
  obtain ⟨box, hbox, hboxlen⟩ := box3.1 vec hveclen
  obtain ⟨seed, hseed⟩ := box3.2 box hboxlen
  let s1 := Aeneas.Std.Array.set seed 0#usize c0
  let s2 := Aeneas.Std.Array.set s1 1#usize c1
  let s3 := Aeneas.Std.Array.set s2 2#usize c2
  refine ⟨s3, ?_, ?_⟩
  · unfold r1_semantic.claims
    rw [hvr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine (first_bind_return _ _ _).2 ⟨.Ok vec, hvec, ?_⟩
    simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    refine (first_bind_return _ _ _).2 ⟨box, hbox, ?_⟩
    refine (first_bind_return _ _ _).2 ⟨.Ok seed, hseed, ?_⟩
    simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, h0]
    rw [Array.index_mut_usize, array_index_at seed 0#usize (by scalar_tac)]
    simp! only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, uncurry, h1,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [Array.index_mut_usize, array_index_at s1 1#usize (by scalar_tac)]
    simp! only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, uncurry, h2,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [array_update_at s2 2#usize (by scalar_tac), bind_ok]
  · intro j
    fin_cases j <;> simp [s3, s2, s1, arrayAt_set]

#check @ProposedClaimsBoxArray3Success
#check @decode_k_low_converse
#print axioms decode_k_low_converse
#check @claims_converse
#print axioms claims_converse
end AspisBlitzRustConvW6
end
