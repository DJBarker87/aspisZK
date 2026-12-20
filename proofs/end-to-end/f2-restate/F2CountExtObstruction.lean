import F2WitnessIdeal

set_option autoImplicit false

noncomputable section

namespace AspisE2E.F2CountExt

open AspisE2E.ExtractorCost
open AspisE2E.IdealKeyRecovery
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact P)

abbrev PState := Fin 16 → M31Exact

/-- The existing key-derivation alphabet observed under a supplied permutation. -/
def inducedKDF (p : PState → PState) (q : Key × Option Key) : Key :=
  match q.2 with
  | none => (ownerKeyP p q.1).1
  | some s => (nullifierHashP p q.1 s).1

theorem inducedKDF_real :
    inducedKDF R0P.poseidonPermutation = F2WitnessIdeal.realKDF := by
  funext ⟨key, tag⟩
  cases tag <;> rfl

private def offLane : PState := fun i => if i = 0 then 1 else 0

private def offLaneSwap : Equiv.Perm PState := Equiv.swap 0 offLane

private theorem swap_eq_of_lane9_ne (left right x : PState)
    (hl : left 9 = 0) (hr : right 9 = 0) (h : x 9 ≠ 0) :
    Equiv.swap left right x = x := by
  have hleft : x ≠ left := fun he => h ((congrFun he 9).trans hl)
  have hright : x ≠ right := fun he => h ((congrFun he 9).trans hr)
  exact Equiv.swap_apply_of_ne_of_ne hleft hright

private theorem absorb_lane9 (s : PState) (x : Key) :
    R0P.absorb s x 9 = s 9 := rfl

private theorem owner_lane9 (x : Key) :
    R0P.absorb (R0P.spongeInit 0x4153_0001 8) x 9 ≠ 0 := by
  change (8 : ZMod P) ≠ 0
  decide

private theorem nullifier_lane9 (x : Key) :
    R0P.absorb (R0P.spongeInit 0x4153_0002 16) x 9 ≠ 0 := by
  change (16 : ZMod P) ≠ 0
  decide

/-- A swap between two states with zero in lane 9 leaves the entire
owner/nullifier oracle of the identity permutation unchanged. -/
theorem inducedKDF_swap_lane9 (left right : PState) (hl : left 9 = 0) (hr : right 9 = 0) :
    inducedKDF (Equiv.swap left right) = inducedKDF (id : PState → PState) := by
  funext ⟨key, salt⟩
  cases salt with
  | none =>
    simp only [inducedKDF, ownerKeyP, spongeStepP, id_eq]
    rw [swap_eq_of_lane9_ne left right _ hl hr (owner_lane9 key)]
  | some salt =>
    simp only [inducedKDF, nullifierHashP, spongeStepP, id_eq]
    rw [swap_eq_of_lane9_ne left right _ hl hr (nullifier_lane9 key)]
    rw [swap_eq_of_lane9_ne left right _ hl hr (by rw [absorb_lane9]; exact nullifier_lane9 key)]

private theorem inducedKDF_swap :
    inducedKDF offLaneSwap = inducedKDF (id : PState → PState) :=
  inducedKDF_swap_lane9 0 offLane rfl (by simp [offLane])

private def tweakRight : Key := fun i => if i = 7 then 1051521018 else 0

private theorem zero_node_input :
    (fun l : Fin 16 =>
      if h : l.val < 8 then (0 : Key) ⟨l.val, h⟩
      else if l.val = 15 then tweakRight 7 - (1051521018 : M31Exact)
      else tweakRight ⟨l.val - 8, by omega⟩) = (0 : PState) := by
  funext l
  split
  · rfl
  · split
    · simp [tweakRight]
    · have hn : (⟨l.val - 8, by omega⟩ : Fin 8) ≠ 7 := by
        intro he
        have hv : l.val - 8 = 7 := congrArg Fin.val he
        omega
      simp [tweakRight, hn]

private theorem swap_node_ne_zero :
    (nodeCompressP offLaneSwap 0 tweakRight).1 ≠ (0 : Key) := by
  unfold nodeCompressP
  dsimp only
  rw [zero_node_input]
  intro he
  have h := congrFun he (0 : Fin 8)
  rw [offLaneSwap, Equiv.swap_apply_left] at h
  change (1 : M31Exact) = 0 at h
  exact one_ne_zero h

private theorem node_id (left right : Key) :
    (nodeCompressP (id : PState → PState) left right).1 = left := by
  funext i
  have hi : i.val < 8 := i.isLt
  simp only [nodeCompressP, R0P.digestOf, id_eq, dite_eq_left hi]

/-- Two genuine permutations suffice to distinguish node compression beyond the KDF alphabet. -/
theorem same_kdf_different_node :
    ∃ p p' : Equiv.Perm PState, ∃ left right : Key,
      inducedKDF p = inducedKDF p' ∧
      (nodeCompressP p left right).1 ≠ (nodeCompressP p' left right).1 := by
  refine ⟨offLaneSwap, Equiv.refl PState, 0, tweakRight, inducedKDF_swap, ?_⟩
  change (nodeCompressP offLaneSwap 0 tweakRight).1 ≠
    (nodeCompressP (id : PState → PState) 0 tweakRight).1
  rw [node_id]
  exact swap_node_ne_zero

/-- A black-box program using only the key-derivation oracle cannot simulate all
permutation instances of the node compression in the extractor's spend check. -/
theorem no_node_program_over_kdf :
    ¬ (∃ prog : Key → Key → QProg (Key × Option Key) Key Key,
      ∀ (p : Equiv.Perm PState) (left right : Key),
        run (inducedKDF p) (prog left right) = (nodeCompressP p left right).1) := by
  rintro ⟨prog, hprog⟩
  obtain ⟨p, p', left, right, hkdf, hnode⟩ := same_kdf_different_node
  apply hnode
  rw [← hprog p, ← hprog p', hkdf]

private def appendPublic : R0P.Public M31Exact where
  variant := .privateTransfer
  anchor := 0
  nullifier := 0
  assetId := 0
  recipient := some 0
  change := tweakRight
  withdrawalAmount := none
  nextPairIndex := 0
  snapshotFrontier := fun _ => 0
  nextRoot := 0
  nextFrontier := fun _ => 0
  pool := List.replicate 32 0
  deploymentDomain := List.replicate 32 0
  destination := none
  fee_amount := 0
  fee_payout_token_account := fun _ => 0
  delivery_digest := fun _ => 0
  anchor_sequence := 0

private theorem prefix_id (n : Nat) (leaf : Key) :
    (pathPrefixP (id : PState → PState) appendPublic leaf n).1 = leaf := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 20
    · have hbit : R0P.digestBitZero appendPublic ⟨n, h⟩ := by
        simp [R0P.digestBitZero, appendPublic]
      simpa only [pathPrefixP, dite_eq_left h, stepP, ite_eq_left hbit, node_id] using ih
    · simpa only [pathPrefixP, dite_eq_right h] using ih

private theorem appendPublic_check (p : PState → PState) :
    (appendCheckP p appendPublic).1 =
      (AspisR1.InputWitnessCheck.digestEqCheck 0
        (pathPrefixP p appendPublic (nodeCompressP p 0 tweakRight).1 20).1 &&
      AspisR1.InputWitnessCheck.digestEqCheck 0 (nodeCompressP p 0 tweakRight).1) := rfl

/-- The indistinguishability also applies to the Boolean append check called by
the extractor. With carry zero, its frontier check compares the output-pair
compression directly to the supplied frontier digest. -/
theorem same_kdf_different_append_check :
    ∃ p p' : Equiv.Perm PState, ∃ pub : R0P.Public M31Exact,
      inducedKDF p = inducedKDF p' ∧
      (appendCheckP p pub).1 = false ∧ (appendCheckP p' pub).1 = true := by
  refine ⟨offLaneSwap, Equiv.refl PState, appendPublic, inducedKDF_swap, ?_, ?_⟩
  · rw [appendPublic_check]
    have hfalse : AspisR1.InputWitnessCheck.digestEqCheck 0
        (nodeCompressP offLaneSwap 0 tweakRight).1 = false := by
      cases h : AspisR1.InputWitnessCheck.digestEqCheck 0
          (nodeCompressP offLaneSwap 0 tweakRight).1 with
      | false => rfl
      | true => exact (swap_node_ne_zero ((AspisR1.InputWitnessCheck.digestEqCheck_eq_true_iff _ _).mp h).symm).elim
    rw [hfalse, Bool.and_false]
  · change (appendCheckP (id : PState → PState) appendPublic).1 = true
    rw [appendPublic_check, node_id, prefix_id, Bool.and_self]
    exact (AspisR1.InputWitnessCheck.digestEqCheck_eq_true_iff _ _).mpr rfl

theorem no_append_program_over_kdf :
    ¬ (∃ prog : R0P.Public M31Exact → QProg (Key × Option Key) Key Bool,
      ∀ (p : Equiv.Perm PState) (pub : R0P.Public M31Exact),
        run (inducedKDF p) (prog pub) = (appendCheckP p pub).1) := by
  rintro ⟨prog, hprog⟩
  obtain ⟨p, p', pub, hkdf, hp, hp'⟩ := same_kdf_different_append_check
  have h := (hprog p pub).symm.trans (hkdf ▸ hprog p' pub)
  rw [hp, hp'] at h
  cases h

#print axioms inducedKDF_real
#print axioms inducedKDF_swap_lane9
#print axioms same_kdf_different_node
#print axioms no_node_program_over_kdf
#print axioms same_kdf_different_append_check
#print axioms no_append_program_over_kdf

end AspisE2E.F2CountExt
