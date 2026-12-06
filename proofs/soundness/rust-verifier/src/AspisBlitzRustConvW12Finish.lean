import AspisBlitzRustConvW6Claims
import AspisBlitzRustConvW5Rounds
import AspisBlitzRustConvW4Semantic
import AspisSemanticFinishMasked

/-! STEP 3 (W12): converse for `r1_semantic.verify_finish_unobserved` after row 24,
given `semantic_rounds`, `claims`, `terminal_qm31`, row-25/26 records & decodes,
circle steps, row-2 root payload, canonicality, and the arithmetic/circle-point
inequality obligations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustConvW12
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Join AspisRefine.Relation AspisRefine.Semantic
open AspisRefine.SemanticTranscript
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConvW4 AspisBlitzRustConvW5 AspisBlitzRustConvW6
attribute [local instance] Classical.propDecidable

private theorem secure_circle_point_eq_returns
    (x y : aspis_core.circle.SecureCirclePoint) :
    aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq x y =
      .ok (decide (x = y)) := by
  cases x with
  | mk x1 x2 =>
    cases y with
    | mk y1 y2 =>
      by_cases hx : x1 = y1 <;> by_cases hy : x2 = y2 <;>
        simp_all [aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq,
          qm31_eq_returns]

theorem verify_finish_after_row24
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (H : Bytes → State)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (p : r1_wire.Prefix) (t : T)
    (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (running : aspis_core.field.QM31) (alpha : Array aspis_core.field.QM31 10#usize) (t1 : T)
    (hsr : r1_semantic.semantic_rounds (dig H) p t = .ok (.Ok (running, alpha, t1)))
    (crun : CanonQM31 running)
    (calpha : ∀ j, CanonQM31 (Relation.arrayAt alpha j))
    (ht1 : t1.next_row = 25#u8)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (hclaims : r1_semantic.claims p = .ok (.Ok claims))
    (cclaims : ∀ r j, CanonQM31 (Relation.arrayAt (Relation.arrayAt claims r) j))
    (terminal : aspis_core.field.QM31)
    (hterm : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
      pub claims alpha challenges = .ok (.Ok terminal))
    (cterm : CanonQM31 terminal)
    (ceta : CanonQM31 challenges.eta)
    (vr25 : r1_wire.ValidatedRecord)
    (hvr25 : r1_wire.Prefix.validated_record p 25#u8 = .ok (.Ok vr25))
    (hvr25_row : vr25.row = 25#u8)
    (extra : Array aspis_core.field.QM31 29#usize)
    (hextra : r1_wire.ValidatedRecord.decode_k 29#usize vr25 87#usize = .ok (.Ok extra))
    (cextra : ∀ j, CanonQM31 (Relation.arrayAt extra j))
    (vr26 : r1_wire.ValidatedRecord)
    (hvr26 : r1_wire.Prefix.validated_record p 26#u8 = .ok (.Ok vr26))
    (hvr26_row : vr26.row = 26#u8)
    (bz1 : Array aspis_core.field.QM31 29#usize)
    (hbz1 : r1_wire.ValidatedRecord.decode_k 29#usize vr26 0#usize = .ok (.Ok bz1))
    (payload : Slice U8)
    (hpay2 : r1_wire.Prefix.payload p 2#u8 = .ok (.Ok payload))
    (root : Array U8 32#usize)
    (htry : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 payload = .ok (.Ok root))
    (harith : ∀ (mask etaT sum eg masked : aspis_core.field.QM31),
      aspis_core.state_only_hiding.state_only_selected_mask_value
        (finish_openings_read H claims).choose (finish_mask_read H claims).choose
        (Relation.arrayAt (Relation.arrayAt claims ⟨0, by scalar_tac⟩) ⟨27, by scalar_tac⟩)
        alpha = .ok mask →
      aspis_core.field.QM31.mul challenges.eta terminal = .ok etaT →
      aspis_core.field.QM31.add mask etaT = .ok sum →
      eg = Relation.arrayAt extra ⟨28, by scalar_tac⟩ →
      aspis_core.field.QM31.add sum eg = .ok masked →
      running = masked)
    (hneq_pts : ∀ (z0 z1 : aspis_core.circle.SecureCirclePoint) (t2 t3 : T),
      r1_wire.SemanticTranscript.circle_validated (dig H) t1 vr25 = .ok (.Ok z0, t2) →
      r1_wire.SemanticTranscript.circle_validated (dig H) t2 vr26 = .ok (.Ok z1, t3) →
      z0 ≠ z1) :
    ∃ sem, r1_semantic.verify_finish_unobserved (dig H) pub p t challenges = .ok (.Ok sem) := by
  obtain ⟨a, ha, ea⟩ := finish_openings_read H claims
  obtain ⟨m, hm, em⟩ := finish_mask_read H claims
  have hrow0 : Array.index_usize claims 0#usize = .ok (Relation.arrayAt claims ⟨0, by scalar_tac⟩) :=
    AspisRefine.Semantic.array_index_at claims 0#usize (by scalar_tac)
  have hg : Array.index_usize (Relation.arrayAt claims ⟨0, by scalar_tac⟩) 27#usize =
      .ok (Relation.arrayAt (Relation.arrayAt claims ⟨0, by scalar_tac⟩) ⟨27, by scalar_tac⟩) :=
    AspisRefine.Semantic.array_index_at _ 27#usize (by scalar_tac)
  obtain ⟨mask, hmask, cmask, _⟩ := state_only_selected_mask_value_refines a m
    (Relation.arrayAt (Relation.arrayAt claims ⟨0, by scalar_tac⟩) ⟨27, by scalar_tac⟩) alpha
    (by intro j; rw [ea]; simpa only [Relation.arrayAt, Semantic.arrayAt] using
      cclaims ⟨0, by scalar_tac⟩ ⟨0 + j.val, by have := j.isLt; scalar_tac⟩)
    (by intro j; rw [em]; simpa only [Relation.arrayAt, Semantic.arrayAt] using
      cclaims ⟨0, by scalar_tac⟩ ⟨16 + j.val, by have := j.isLt; scalar_tac⟩)
    (cclaims _ _) (by intro j; simpa only [Relation.arrayAt, Semantic.arrayAt] using calpha j)
  obtain ⟨etaT, hetaT, cetaT, _⟩ := AspisRefine.qm31_mul_refines challenges.eta terminal ceta cterm
  obtain ⟨sum, hsum, csum, _⟩ := AspisRefine.qm31_add_refines mask etaT cmask cetaT
  have heg : Array.index_usize extra 28#usize =
      .ok (Relation.arrayAt extra ⟨28, by scalar_tac⟩) :=
    AspisRefine.Semantic.array_index_at extra 28#usize (by scalar_tac)
  obtain ⟨masked, hmasked, cmasked, _⟩ := AspisRefine.qm31_add_refines sum
    (Relation.arrayAt extra ⟨28, by scalar_tac⟩) csum (cextra _)
  have ha_eq : (finish_openings_read H claims).choose = a := by
    have hspec := (finish_openings_read H claims).choose_spec.1
    exact Result.ok_injective (hspec.symm.trans ha)
  have hm_eq : (finish_mask_read H claims).choose = m := by
    have hspec := (finish_mask_read H claims).choose_spec.1
    exact Result.ok_injective (hspec.symm.trans hm)
  have hmask' := hmask
  rw [← ha_eq, ← hm_eq] at hmask'
  have heq_run : running = masked := harith mask etaT sum _ masked hmask' hetaT hsum rfl hmasked
  have hne_run : core.cmp.PartialEq.ne.trait_default
      aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 running masked = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      qm31_eq_returns, heq_run]
  obtain ⟨z0, t2, hcirc25, ht2_next⟩ := semantic_circle_converse ContractUnwrap H t1 vr25
    (Or.inl hvr25_row) (hvr25_row.trans ht1.symm)
  have ht2 : t2.next_row = 26#u8 := by
    rw [ht2_next]
    change U8.wrapping_add t1.next_row 1#u8 = 26#u8
    rw [ht1]
    rfl
  obtain ⟨z1, t3, hcirc26, _⟩ := semantic_circle_converse ContractUnwrap H t2 vr26
    (Or.inr hvr26_row) (hvr26_row.trans ht2.symm)
  have hneq_z : z0 ≠ z1 := hneq_pts z0 z1 t2 t3 hcirc25 hcirc26
  have hz_eq : aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq z0 z1 =
      .ok false := by
    rw [secure_circle_point_eq_returns]
    simp [hneq_z]
  refine ⟨{ roots := Array.make 2#usize [p.c1_root, root],
            challenges := challenges, alpha := alpha, claims := claims,
            extra := extra, before_z1 := bz1, state_before_z0 := t1.state,
            z := Array.make 2#usize [z0, z1], transcript := t3 }, ?_⟩
  unfold r1_semantic.verify_finish_unobserved
  simp only [hsr, hclaims, hterm, ha, hm, hrow0, hg, hmask, hvr25, hextra,
    hetaT, hsum, heg, hmasked, hne_run, hcirc25, hvr26, hbz1, hcirc26, hz_eq,
    hpay2, htry, r1_wire.SemanticTranscript.impl.state,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.unwrap, bind_ok, bind_tc_eq, Bool.false_eq_true, ite_false,
    Aeneas.Std.lift, uncurry]

#check @verify_finish_after_row24
#print axioms verify_finish_after_row24
end AspisBlitzRustConvW12
end
