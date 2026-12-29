import nkwallet.join.ClientOpeningNK

noncomputable section
namespace V2.ClientProof.Construction.NK
open Aeneas Aeneas.Std AspisV2Client AspisV2ClientPin8
open AspisV2Client.aspis_statement.pool_v1.f5w24_trace
open AspisV2Client.aspis_statement.pool_v1.f5w24_types
open AspisV2Client.aspis_statement.poseidon24
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.NK V2.NKWallet.ClientParityNK
open V2.ClientProof.Interval (returned)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

private theorem copy2NK :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop2 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy3NK :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop3 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl
private theorem copy4NK :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop4 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy5NK :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop5 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl
private theorem copy6NK :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop6 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy7NK :
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop7 =
    AspisV2Client.aspis_statement.pool_v1.f5w24_trace.build_common_24_loop1 := by
  with_unfolding_all rfl

theorem commonNK (x : InputNK) (a : U32) (anchor nullifier : Words)
    (h : OpeningNK x a anchor nullifier) (t : CTrace) (g : Good t)
    (cv : x.value.val < P24) (ca : a.val < P24) (cn : DigestCanonical nullifier) :
    ∃ s u, AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_common_24 t x a =
      .ok (.Ok (anchor, nullifier, chosenNK x, s), u) ∧
      Good u ∧ StateCanonical s ∧ state24OfArray s = nf x.nullifier_key x.salt := by
  obtain ⟨ak, t₁, pre2, abs1, out, t₂, o, inp, t₃, hak, hinp, hout, ho, hi, ht, g₃⟩ :=
    openNoteNK h t g cv ca
  obtain ⟨t₄, t₅, ord, path, pair, g₅, c⟩ := openPairNK h t₃ g₃
  obtain ⟨t₆, localRun, g₆, c₆⟩ := localWalk _ x.membership_index h.siblings 20 0#usize t₅ _ rfl g₅ c
  obtain ⟨t₇, upper, g₇, _⟩ := upperWalk _ x.input_lane h.upper 3 0#usize t₆ _ rfl g₆ c₆
  rw [← rootNK.eq_def x, h.membership] at upper
  obtain ⟨s, u, final, gu, cs, es⟩ := finishOpenNK h t₇ g₇ cn
  refine ⟨s, u, ?_, gu, cs, es⟩
  have leafEq : x.pair_leaf.leaf_digest = .ok (Path.leaf x.pair_leaf) :=
    (Path.leafHash _).choose_spec.1
  have sel : (if x.selected_second then Result.ok x.pair_leaf.second_commitment
      else Result.ok x.pair_leaf.first_commitment) = .ok (chosenNK x) := by
    unfold chosenNK; split <;> rfl
  have oth : (if x.selected_second then Result.ok x.pair_leaf.first_commitment
      else Result.ok x.pair_leaf.second_commitment) = .ok (otherNK x) := by
    unfold otherNK; split <;> rfl
  unfold slotNK at ord path
  unfold occNK at pair
  simp only [finishInputNK, nfWords, firstTen, Std.bind_assoc, bind_ok, uncurry, lift,
    AspisV2Client.aspis_core.field.M31.ZERO] at final
  unfold AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.build_common_24
  simp only [
    eq_aspis_statement_poseidon24_digest24_canonical,
    eq_aspis_statement_pool_v1_f5w24_trace_write_sponge_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_permutation_24,
    eq_aspis_statement_pool_v1_f5w24_trace_note_input_24,
    eq_aspis_statement_pool_v1_f5w24_trace_ordered_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_path_aux_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_pair_leaf_24,
    eq_aspis_statement_pool_v1_f5w24_trace_write_sponge_state_24,
    eq_aspis_statement_pool_v1_f5w24_types_PairLeafWitness24_leaf_digest,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop0,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop1,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop2,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop3,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop4,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop5,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop6,
    eq_aspis_statement_pool_v1_f5w24_trace_build_common_24_loop7,
    eq_aspis_statement_spend_DOMAIN_NOTE,
    eq_aspis_statement_spend_DOMAIN_NULLIFIER,
    eq_aspis_core_field_M31_ZERO,
    eq_M31_ONE, eq_M31_Copy, eq_M31_PartialEq, eq_M31_PartialEq_eq,
    checked h.auth, checked h.key, ite_true,
    Std.bind_assoc, lift, bind_ok, uncurry, hak]
  unfold ownerInputsNK at hinp
  simp only [lift, bind_ok, uncurry] at hinp
  obtain ⟨⟨s1, back1⟩, hs1, hinp⟩ := returned hinp
  obtain ⟨s3, hs3, hinp⟩ := returned hinp
  obtain ⟨pre2', hpre2', hinp⟩ := returned hinp
  obtain ⟨⟨s4, back2⟩, hs4, hinp⟩ := returned hinp
  obtain ⟨s6, hs6, hinp⟩ := returned hinp
  simp only [Result.ok.injEq, Prod.mk.injEq] at hinp
  obtain ⟨rfl, rfl⟩ := hinp
  unfold firstTen at ho
  obtain ⟨m0, hm0, ho⟩ := returned ho
  obtain ⟨m1, hm1, ho⟩ := returned ho
  obtain ⟨m2, hm2, ho⟩ := returned ho
  obtain ⟨m3, hm3, ho⟩ := returned ho
  obtain ⟨m4, hm4, ho⟩ := returned ho
  obtain ⟨m5, hm5, ho⟩ := returned ho
  obtain ⟨m6, hm6, ho⟩ := returned ho
  obtain ⟨m7, hm7, ho⟩ := returned ho
  obtain ⟨m8, hm8, ho⟩ := returned ho
  obtain ⟨m9, hm9, ho⟩ := returned ho
  cases Result.ok_injective ho
  simp only [hs1, hs3, hpre2', hs4, hs6, hout, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9,
    hi, ht, bind_ok, uncurry, lift,
    copy2NK, copy3NK, copy4NK, copy5NK, copy6NK, copy7NK,
    sel, oth, equal, ord, path, leafEq, unequal,
    AspisV2Client.aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
    Bool.false_eq_true, ite_false]
  have one := h.occupied
  rcases h.bit with e | e
  · have off : x.selected_second = false := by
      by_contra! bad
      have f := one (by simpa using bad)
      rw [e] at f
      exact absurd f (by decide)
    simp only [e, ne_eq, not_true_eq_false, decide_false] at pair
    simp only [off, e, AspisV2Client.aspis_core.field.M31.ZERO, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true, ite_false, pair, bind_ok, uncurry, equal,
      localRun, upper]
    exact final
  have diff : (1#u32) ≠ 0#u32 := by decide
  simp only [e, ne_eq, diff, not_false_eq_true, decide_true] at pair
  simp only [e, AspisV2Client.aspis_core.field.M31.ZERO, AspisV2Client.aspis_core.field.M31.ONE,
    diff, ne_eq, not_false_eq_true, not_true_eq_false, decide_true, decide_false,
    Bool.false_eq_true, ite_false, pair, bind_ok, uncurry, equal, localRun, upper, ite_self]
  exact final

#print axioms commonNK
end V2.ClientProof.Construction.NK
