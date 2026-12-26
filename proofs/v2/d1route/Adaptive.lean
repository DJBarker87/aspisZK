import d1route.Reduction
import model4.Redirect3

noncomputable section
namespace V2Model.D1Route
open Redirect3 FG V2.Campaign V2.Redirect2 V2.SimSound3 V2.ZK3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {I V : Type} {h n r k Q u m : ℕ} (g : Game d1 I V h n r k)
    (W : Wallet g) (p : Pin.Pool g) (law : PMF (Keys h))

private theorem lift {P B : Keys h → View I → Prop} (sub : ∀ x v, P x v → B x v) :
    mass (run g W law) (event P) ≤ mass (run g W law) (event B) := by
  apply yes_pure_decide_le
  rintro ⟨x,_|out⟩ e
  · exact False.elim e
  · exact sub x _ e

theorem chargeConflict {B : ℝ} (cost : mass (run g W law) (event (joint g W p)) ≤ B) :
    mass (run g W law) (event fun x v => altered g x v ∨ joint g W p x v) ≤
      min 1 (B + mass (run g W law) (event (conflict g))) := by
  refine le_min (yes_le_one _) ((splitMass _ _ (event (joint g W p)) (event (conflict g))
    ?_).trans (add_le_add cost le_rfl))
  rintro ⟨x,_|out⟩ e
  · exact False.elim e
  · rcases e with diff | bad
    · exact (alternatives g x _ diff).imp_left (fun red => Or.inr (Or.inl red))
    · exact .inl bad

/-- All probabilities refer to the same uniform draw of h accounts.
There are m spend rows in each ideal slice and n adaptive requests.
Under Option B3 (V2-PIN-5), `GoodKey = True` and the sentinel abort mass is `0`. -/
theorem secureD1Adaptive {S O : Type} [Fintype S] [NeZero h] {curve : ℕ → ℚ}
    (reg : Registry g W p) (a : Meter g W law Q)
    (w : Checks g W p reg law Q u curve)
    (ideal : Model (Live.simTapeJoint law n r) (candidates g W) S O m (Q+u)) :
    let K := keyCost (h+5*m) h k (Q+u) 6
    let F := fullBound n Q u 6 K curve
    let actual := run g W law
    mass actual (event (unsound g W)) ≤ min 1 (Work.error n Q) ∧
    mass actual (event (win g)) ≤ bound n Q u 6 K ∧
    Close actual (matched g W law) (pin3PrivacyBound n r 0 0) ∧
    mass actual (event (D1.joint g (recovery g W) (history g W p reg) (spends g W))) ≤ F ∧
    mass actual (event (joint g W p)) ≤ F ∧
    mass actual isAbort = 0 ∧
    Close actual (alwaysRun g law) (pin3PrivacyBound n r 0 0) ∧
    mass actual (fun z => event (joint g W p) z ∨ isAbort z) ≤ min 1 F ∧
    mass actual (event fun x v => altered g x v ∨ joint g W p x v) ≤
      min 1 (F + mass actual (event (conflict g))) := by
  have keys := estimate _ _ ideal
  have full := combined g W p reg law a w _ keys
  have complete : D1.Complete g (recovery g W) (history g W p reg) :=
    fun z ok => (reg z ok).complete
  have jointCost := (lift g W law (cover g W p reg)).trans full
  exact ⟨sound g W law a,redirectBound g W p reg law a w _ keys,privacy g W law,
    (lift g W law (D1.cover g _ _ _ complete)).trans full,
    jointCost,abortMass_zero g W law,privacyNoAbort g W law,
    chargeAbort g W law _ jointCost,chargeConflict g W p law jointCost⟩

#print axioms chargeConflict
#print axioms secureD1Adaptive
end V2Model.D1Route
