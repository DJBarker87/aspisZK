import CoverEarlyCore
import CoverUFieldSupport

/-! Changing the terminal challenge need not change row25 claims, endpoints
or openings. Rebuild only mask/sumcheck rows in the public support equation. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot PTOP.TypedSpecPivot
open PTOP.SpecAttempt (Public)
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {F E Ch : Type} [Field F] [Field E]
variable {n m nq : Nat}

/-- All boundary residuals of the zero-round u-injection are zero. -/
theorem uRecord_boundary_zero (alpha : Fin n → F) (w : Fin 29 → List F → F)
    (u : UClaims F) : (earlyV alpha w (uRecord (n := n) u)).1 = 0 := by
  change (earlyV alpha w (0 : Early F n)).1 = 0
  exact congrArg Prod.fst (map_zero (earlyV alpha w))

/-- Preserve arbitrary claims while prescribing the terminal residual. -/
theorem early_claims_target (positive : 0 < n) (alpha : Fin n → F)
    (w : Fin 29 → List F → F) (claims : Claims F) (target : F) :
    ∃ e : Early F n, e.2.2 = claims ∧ earlyV alpha w e = (0,target) := by
  obtain ⟨p,hb,ht⟩ := rounds_boundary_terminal n positive alpha 0
    (target+maskClaims w (List.ofFn alpha) claims+claims.2 28)
  refine ⟨(0,p,claims),rfl,?_⟩
  change (boundaries n alpha 0 p,
    lastEval n alpha 0 p-maskClaims w (List.ofFn alpha) claims-claims.2 28) = (0,target)
  rw [hb,ht]
  congr 1
  ring

/-- Public support transport preserving U, row25 claims and the COMPLETE
late field record. No degree/validity/helper-clear premise is used. -/
theorem supportT_change_challenge_late [Fintype F] [Fintype E]
    (positive : 0 < n) (pivot : Fin n → Bool) (base : Subfield F)
    (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
    (c : Public F E Ch n m nq) (challenge : Ch) (eta : F)
    (y : UT pivot base c × V F E n m nq) (hy : y ∈ supportT pivot base terminal c) :
    ∃ y' : UT pivot base {c with challenge := challenge,eta := eta} × V F E n m nq,
      y' ∈ supportT pivot base terminal {c with challenge := challenge,eta := eta} ∧
      y'.1.val = y.1.val ∧
      (injectU y'.1.val+y'.2.2).1.2.2 = (injectU y.1.val+y.2.2).1.2.2 ∧
      (injectU y'.1.val+y'.2.2).2 = (injectU y.1.val+y.2.2).2 := by
  let v := y.2.2
  let target := eta*terminal y.1.val.1.1 (List.ofFn c.alpha) challenge -
    (earlyV c.alpha c.w (uRecord (n := n) y.1.val.1)).2
  obtain ⟨⟨running,p,claims⟩,hclaims,he⟩ := early_claims_target positive c.alpha c.w v.1.2.2 target
  dsimp only at hclaims
  subst claims
  let v' : Full F E n m nq := ((running,p,v.1.2.2),v.2)
  have old := (mem_supportT pivot base terminal c y).mp hy
  have oldVP := congrArg Prod.fst old
  have oldAux : (extractU v,(inactiveP v,repeatV c.cx c.cy v)) =
      (0,(0,-repeatV c.cx c.cy (injectU y.1.val))) :=
    congrArg (fun t => t.2.1.2) oldVP
  have oldFold : foldResidual c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
      c.queries c.cx c.cy c.lx c.ly v =
      -foldResidual c.embedding c.gamma (weights pivot c) c.alpha0 c.alpha1 c.kappa
        c.queries c.cx c.cy c.lx c.ly (injectU y.1.val) :=
    congrArg (fun t => t.2.2) oldVP
  have oldType : typingA (E := E) (n := n) (m := m) (nq := nq) base v = 0 :=
    congrArg Prod.snd old
  refine ⟨(y.1,(chartP v',v')),?_,rfl,rfl,rfl⟩
  apply (mem_supportT pivot base terminal _ _).mpr
  apply Prod.ext
  · change sVP pivot {c with challenge := challenge,eta := eta} (chartP v',v') =
      sRhs pivot terminal {c with challenge := challenge,eta := eta} (rangeIn pivot base _ y.1)
    apply Prod.ext
    · change chartP v'-chartP v' = 0
      exact sub_self _
    · apply Prod.ext
      · apply Prod.ext
        · change earlyV c.alpha c.w (running,p,v.1.2.2) =
            ((0,eta*terminal y.1.val.1.1 (List.ofFn c.alpha) challenge) -
              earlyV c.alpha c.w (uRecord (n := n) y.1.val.1))
          rw [he]
          apply Prod.ext
          · change 0 = 0-(earlyV c.alpha c.w (uRecord (n := n) y.1.val.1)).1
            rw [uRecord_boundary_zero,sub_zero]
          · rfl
        · exact oldAux
      · exact oldFold
  · exact oldType

end ManySpend.Cover
end
#print axioms ManySpend.Cover.uRecord_boundary_zero
#print axioms ManySpend.Cover.early_claims_target
#print axioms ManySpend.Cover.supportT_change_challenge_late
