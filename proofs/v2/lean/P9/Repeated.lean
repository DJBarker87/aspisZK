import P9.Joint
import P9.Split

noncomputable section
namespace V2.ZK.Campaign.Stopped
open PMF Hybrid Hybrid.Lazy Honest Sound.IOP Sound.RO Sound.RO.Exchange
open Forest.Derivation.Extended
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

/-- The next history may depend on the stopped observation. A call
does not pass its private cache to the next state. -/
inductive Pair (S : Type) (Q : ℕ) : PMF S → PMF S → Prop where
  | payment {Z : Type} {a : ℕ} (pub : Forest.Derivation.Public)
      (b : Forest.Payload) (frames : Fin 8 → Schedule.Frames)
      (h : Hybrid.Lazy.History Bytes radix a) (e : Fin orderF ≃ F)
      (s : Payment.Statement) (D : Geometry M F G) (f : Trial.Family s D)
      (v : ValidTrace (Payment.relation s D))
      (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
      (error : List Reason → Bool → Z) (failure : List Reason → Z)
      (view : ForestTape → Z → PMF S) (budget : a ≤ Q) :
      Pair S Q (experiment (Schedule.runView (observe e s D f v encode error failure)
        view pub b frames h))
      ((retry (uniformOfFintype Trial.Pool) (Honest.guard (Trial.model e Trial.Domain.node))
        (simulated (publicData (Trial.model e Trial.Domain.node))
          (fun rs i k z => PMF.pure (encode rs i k z)) (fun rs t => PMF.pure (error rs t))) 8 []).bind
        (fun z => (uniformOfFintype ForestTape).bind (fun t => view t z)))

variable {S I View : Type}

theorem budget {Q a : ℕ} (h : a ≤ Q) :
    Schedule.cost a + (samplingCost + 8*(272*atom radix orderF)) ≤ charge Q radix orderF := by
  have up : Schedule.cost a ≤ oracle Q radix := by
    have num := counts (le_refl internal) (le_refl internal)
      (q := 0) (Q := Q) (a := a+1) (by omega)
    unfold Schedule.cost oracle
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold Lazy.cost at num
    push_cast at num
    rw [mul_add]
    simpa only [add_zero] using num
  unfold samplingCost charge
  rw [← add_assoc,← add_assoc]
  exact add_le_add (add_le_add (add_le_add up le_rfl) le_rfl) le_rfl

theorem single {Q : ℕ} {x y : PMF S} (h : Pair S Q x y) :
    Close x y (min 1 (charge Q radix orderF)) := by
  cases h with
  | payment pub b frames h e s D f v encode error failure view limit =>
    have law := (jointView pub b frames h e s D f v encode error failure view).mono (budget limit)
    exact fun test => le_min (Close.one _ _ test) (law test)

theorem repeated [Fintype S] (plan : Plan S I View) (n q k p : ℕ) (start : PMF S)
    (calls : ∀ i x, Pair S (reads n q k p) (plan.real i x) (plan.sim i x)) :
    Close (start.bind (Campaign.run plan plan.real n 0)) (start.bind (Campaign.run plan plan.sim n 0))
      (bound n q k p radix orderF) := by
  apply campaign
  intro j l _ x
  exact post (single (calls (plan.menu.get (plan.choose j x)) x)) _

#print axioms single
#print axioms repeated
end V2.ZK.Campaign.Stopped
