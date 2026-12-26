import ClientOpening
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)

theorem equal (d : Words) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 d d =
      .ok false := by simp [Forest.compareRoots]

theorem unequal (x y : U32) :
    core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31 x y =
      .ok (decide (x ≠ y)) := by
  unfold core.cmp.PartialEq.ne.trait_default aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  simp
  exact ⟨fun e => congrArg UScalar.val e,fun e => UScalar.val_eq_imp _ _ e⟩

private theorem copy2 : build_common_24_loop2 = build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy3 : build_common_24_loop3 = build_common_24_loop1 := by
  with_unfolding_all rfl
private theorem copy4 : build_common_24_loop4 = build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy5 : build_common_24_loop5 = build_common_24_loop1 := by
  with_unfolding_all rfl
private theorem copy6 : build_common_24_loop6 = build_common_24_loop0 := by
  with_unfolding_all rfl
private theorem copy7 : build_common_24_loop7 = build_common_24_loop1 := by
  with_unfolding_all rfl

theorem common (x : Input) (a : U32) (anchor nullifier : Words)
    (h : Opening x a anchor nullifier) (t : CTrace) (g : Good t)
    (cv : x.value.val < P24) (ca : a.val < P24) (cn : DigestCanonical nullifier) :
    ∃ s u, build_common_24 t x a = .ok (.Ok (anchor,nullifier,chosen x,s),u) ∧
      Good u ∧ StateCanonical s ∧ state24OfArray s = nf x.nullifier_key x.salt := by
  obtain ⟨o,t₁,inp,t₂,ho,hi,ht,g₂⟩ := openNote h t g cv ca
  obtain ⟨_,t₃,hz,g₃⟩ := padding t₂ 3#usize g₂ (by decide)
  obtain ⟨t₄,t₅,ord,path,pair,g₅,c⟩ := openPair h t₃ g₃
  obtain ⟨t₆,localRun,g₆,c₆⟩ := localWalk _ x.membership_index h.siblings 20 0#usize t₅ _ rfl g₅ c
  obtain ⟨t₇,upper,g₇,_⟩ := upperWalk _ x.input_lane h.upper 3 0#usize t₆ _ rfl g₆ c₆
  rw [← root.eq_def x,h.membership] at upper
  obtain ⟨s,u,final,gu,cs,es⟩ := finishOpen h t₇ g₇ cn
  refine ⟨s,u,?_,gu,cs,es⟩
  have leafEq : x.pair_leaf.leaf_digest = .ok (Path.leaf x.pair_leaf) :=
    (Path.leafHash _).choose_spec.1
  have sel : (if x.selected_second then Result.ok x.pair_leaf.second_commitment
      else Result.ok x.pair_leaf.first_commitment) = .ok (chosen x) := by
    unfold chosen; split <;> rfl
  have oth : (if x.selected_second then Result.ok x.pair_leaf.first_commitment
      else Result.ok x.pair_leaf.second_commitment) = .ok (other x) := by
    unfold other; split <;> rfl
  unfold zeroState zeroRate at hz
  unfold slot at ord path
  unfold occ at pair
  simp only [finishInput,nfWords,firstTen,Std.bind_assoc,bind_ok,uncurry,lift,aspis_core.field.M31.ZERO] at final
  simp only [build_common_24,lift,bind_ok,ho,hi,ht,hz,uncurry,copy2,copy3,copy4,copy5,copy6,copy7,
    sel,oth,equal,ord,path,leafEq,unequal,aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
    Bool.false_eq_true,ite_false]
  have one := h.occupied
  rcases h.bit with e|e
  · have off : x.selected_second = false := by
      by_contra! bad
      have f := one (by simpa using bad)
      rw [e] at f
      exact absurd f (by decide)
    simp only [e,ne_eq,not_true_eq_false,decide_false] at pair
    simp only [off,e,aspis_core.field.M31.ZERO,ne_eq,not_true_eq_false,decide_false,
      Bool.false_eq_true,ite_false,pair,bind_ok,uncurry,equal,localRun,upper]
    exact final
  have diff : (1#u32) ≠ 0#u32 := by decide
  simp only [e,ne_eq,diff,not_false_eq_true,decide_true] at pair
  simp only [e,aspis_core.field.M31.ZERO,aspis_core.field.M31.ONE,diff,ne_eq,not_false_eq_true,
    not_true_eq_false,decide_true,decide_false,Bool.false_eq_true,ite_false,pair,bind_ok,
    uncurry,equal,localRun,upper,ite_self]
  exact final

#print axioms common
end V2.ClientProof.Construction
