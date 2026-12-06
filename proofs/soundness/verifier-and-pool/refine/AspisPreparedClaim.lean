import AspisPreparedDot

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisWideTower
open scoped BigOperators

noncomputable section

def preparedPart {H : Type} (sem : r1_semantic.Verified H) (ys : Fin 29 → WideExact)
    (inactive : WideExact) (g : Fin 29 → WideExact) (j : Fin 7) : WideExact :=
  if j.val = 0 then inactive else ∑ l : Fin 29, g l * claimY sem ys (Usize.ofNat (j.val-1) (by scalar_tac)) l

theorem array_update_at {α : Type} {N : Usize} (a : Array α N) (i : Usize)
    (hi : i.val < N.val) (x : α) :
    Array.update a i x = .ok (Aeneas.Std.Array.set a i x) := by
  simp [Array.update,Aeneas.Std.Array.set,hi]

theorem prepared_claim_loop_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (hsem : CanonSem sem)
    (bytes : Slice U8) (ys : Fin 29 → WideExact) (hlen : 928 ≤ bytes.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (fieldChunk bytes l.val)) = some (ys l))
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (hg : ∀ l, CanonE (arrayAt g l))
    (k : Array aspis_core.field.wide_exact.WideExact 7#usize) (hk : ∀ j, CanonE (arrayAt k j))
    (inactive : WideExact) (n : Nat) (i : Usize) (hi : i.val+n = 6)
    (parts : Array aspis_core.field.wide_exact.WideExact 7#usize)
    (hp : ∀ j, CanonE (arrayAt parts j))
    (ep : ∀ j : Fin 7, j.val ≤ i.val → absE (arrayAt parts j) =
      preparedPart sem ys inactive (fun l => absE (arrayAt g l)) j) :
    ∃ z, verifier.prepared_claim_loop D {start := i,«end» := 6#usize} sem bytes g k parts = .ok (.Ok z) ∧
      CanonE z ∧ absE z = ∑ j : Fin 7, absE (arrayAt k j) *
        preparedPart sem ys inactive (fun l => absE (arrayAt g l)) j := by
  induction n generalizing i parts with
  | zero =>
    obtain ⟨z,hz,cz,ez⟩ := prepared_claim_sum_refines k parts hk hp
    refine ⟨z,?_,cz,?_⟩
    · unfold verifier.prepared_claim_loop
      rw [loop]
      have hn := usize_range_next_ge i 6#usize (by scalar_tac)
      simp [verifier.prepared_claim_loop.body,hn,hz,Bind.bind,uncurry]
    · rw [ez]
      apply Finset.sum_congr rfl
      intro j _
      rw [ep j (by omega)]
  | succ n ih =>
    have hil : i.val < (6#usize).val := by scalar_tac
    have hin := small_increment i (by scalar_tac)
    have hn := small_range_next i 6#usize hil (by scalar_tac)
    have hi7 : (Usize.wrapping_add i 1#usize).val < (7#usize).val := by rw [hin]; scalar_tac
    obtain ⟨v,hv,cv,ev⟩ := prepared_claim_dot_refines D sem hsem bytes ys hlen hbytes g hg i
    let parts1 := Aeneas.Std.Array.set parts (Usize.wrapping_add i 1#usize) v
    have hp1 : ∀ j, CanonE (arrayAt parts1 j) := by
      intro j
      dsimp [parts1]
      rw [arrayAt_set]
      split
      · exact cv
      · exact hp j
    have ep1 : ∀ j : Fin 7, j.val ≤ (Usize.wrapping_add i 1#usize).val →
        absE (arrayAt parts1 j) = preparedPart sem ys inactive (fun l => absE (arrayAt g l)) j := by
      intro j hj
      dsimp [parts1]
      rw [arrayAt_set]
      split
      · rename_i he
        rw [ev]
        unfold preparedPart
        have hj0 : j.val ≠ 0 := by rw [he,hin]; omega
        rw [if_neg hj0]
        have hi' : Usize.ofNat (j.val-1) (by scalar_tac) = i := by
          apply UScalar.val_eq_imp
          have hv : (Usize.ofNat (j.val-1) (by scalar_tac)).val = j.val-1 := by scalar_tac
          rw [hv]
          omega
        rw [hi']
      · apply ep
        rw [hin] at hj
        omega
    obtain ⟨z,hz,cz,ez⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) parts1 hp1 ep1
    refine ⟨z,?_,cz,ez⟩
    unfold verifier.prepared_claim_loop at hz ⊢
    rw [loop]
    simp only [verifier.prepared_claim_loop.body,hn,bind_ok,Bind.bind,uncurry,hv,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,
      array_update_at parts (Usize.wrapping_add i 1#usize) hi7 v]
    simpa only [verifier.prepared_claim_loop.body,Bind.bind,uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_ok] using hz

/-- Prepared claim equals R1 claimedValue, with all six bounded dot callers and the
seven-term sum discharged. The only challenge premise is canonical kappa. -/
theorem prepared_claim_refines {H : Type} (D : aspis_core.digest.Digest32 H)
    (sem : r1_semantic.Verified H) (hsem : CanonSem sem)
    (bytes : Slice U8) (ys : Fin 29 → WideExact) (hlen : 928 ≤ bytes.val.length)
    (hbytes : ∀ l : Fin 29, AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (fieldChunk bytes l.val)) = some (ys l))
    (inactive kappa : aspis_core.field.wide_exact.WideExact) (hinactive : CanonE inactive)
    (SamplerFact_kappa : CanonE kappa)
    (g : Array aspis_core.field.wide_exact.WideExact 29#usize) (hg : ∀ l, CanonE (arrayAt g l))
    (gamma : WideExact) (eg : ∀ l : Fin 29, absE (arrayAt g l) = gamma^l.val) :
    ∃ z, verifier.prepared_claim D sem bytes inactive g kappa = .ok (.Ok z) ∧ CanonE z ∧
      absE z = AspisR1.JointFunctionalBinding.claimedValue
        (fun p l => claimY sem ys (Usize.ofNat p.val (by scalar_tac)) l) (absE inactive) gamma (absE kappa) := by
  obtain ⟨k,hk,ek⟩ := powers_refines 7#usize (by scalar_tac) kappa SamplerFact_kappa
  let parts := Aeneas.Std.Array.set (Array.repeat 7#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize inactive
  have hp : ∀ j, CanonE (arrayAt parts j) := by
    intro j
    dsimp [parts]
    rw [arrayAt_set]
    split
    · exact hinactive
    · simpa only [arrayAt,Array.repeat_val,List.getElem_replicate] using e_zero_canon
  have ep : ∀ j : Fin 7, j.val ≤ (0#usize).val → absE (arrayAt parts j) =
      preparedPart sem ys (absE inactive) (fun l => absE (arrayAt g l)) j := by
    intro j hj
    have hj0 : j.val = 0 := by scalar_tac
    simp [parts,arrayAt_set,preparedPart,hj0]
  obtain ⟨z,hz,cz,ez⟩ := prepared_claim_loop_refines D sem hsem bytes ys hlen hbytes g hg k
    (fun j => (ek j).1) (absE inactive) 6 0#usize (by scalar_tac) parts hp ep
  refine ⟨z,?_,cz,?_⟩
  · simp only [verifier.prepared_claim,hk,bind_ok,array_update_at (Array.repeat 7#usize aspis_core.field.wide_exact.WideExact.ZERO) 0#usize (by scalar_tac) inactive]
    exact hz
  · have e0 : absE (arrayAt k (0 : Fin 7)) = 1 := by
      simpa using (ek ⟨0,by scalar_tac⟩).2
    rw [ez,AspisR1.JointFunctionalBinding.claimedValue,Fin.sum_univ_succ]
    simp only [preparedPart,Fin.val_zero,ite_true,e0,one_mul]
    apply congrArg (fun z : WideExact => absE inactive + z)
    apply Finset.sum_congr rfl
    intro j _
    simp only [preparedPart,Fin.val_succ, Nat.add_eq_zero_iff,Nat.succ_ne_zero,ite_false,
      (ek j.succ).2,Nat.add_sub_cancel]
    apply congrArg (fun z : WideExact => absE kappa ^ (j.val+1) * z)
    apply Finset.sum_congr rfl
    intro l _
    rw [eg]

#print axioms array_update_at
#print axioms prepared_claim_loop_refines
#print axioms prepared_claim_refines
end
end AspisRefine.Relation
