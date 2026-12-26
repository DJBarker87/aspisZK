import Priv.P7.Campaign
import Priv.P7.Privacy

noncomputable section
namespace V2.ZK.Campaign
open PMF Hybrid Hybrid.Lazy Honest V2.Sound.IOP V2.Sound.RO
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option maxRecDepth 2048
set_option autoImplicit false

/-- Place one proof in its surrounding computation. The session finishes
after the suffix has run. There is no comparison of hidden oracle states. -/
inductive Context (View : Type) (Q : ℕ) : PMF View → PMF View → Prop where
  | proof {B K S Z : Type} [Fintype B] [Nonempty B] {a q n m : ℕ}
      (h : Hybrid.Lazy.History K radix a) (e : Fin orderF ≃ F) (node : V2.Sound.Line₁ → M)
      (air : Relation M F) (c : Computation (Trial.model e node) air) (v : ValidTrace air)
      (encode : List Reason → Trial.Pool → Decode M F Z) (error : List Reason → Bool → PMF Z)
      (failure : List Reason → PMF Z) (s : Z → Session K S View radix n q)
      (L : V M 8250 → Trial.Rest → Module.End F (V F 270))
      (dirs : ∀ x (i : Trial.Pool), (Trial.model e node i).ready →
        ¬Helpers.singular (uniformOfFintype Trial.Pool) (Trial.helpers e) i →
        Directions (Trial.model e node) air c v i x (value e 21 i.2) (L x (Trial.remaining i)))
      (hn : n ≤ m) (hm : m ≤ internal) (budget : a + q ≤ Q+1)
      (prover : Circuit K S View B Z radix n m q)
      (shared : prover.publicView = s) (wiring : ∀ b, Wiring prover b)
      (observe : (uniformOfFintype B).map prover.observe =
        digests (Trial.model e node) (trialProjection e node) air c (uniformOfFintype Trial.Pool) encode error e failure v) :
      Context View Q (experiment (execute h prover))
        (simulator h (Trial.model e node) (uniformOfFintype Trial.Pool) encode error s)

variable {View S I : Type} {Q : ℕ} {real sim : PMF View}

theorem one (z : Context View Q real sim) :
    Close real sim (min 1 (charge Q radix orderF)) := by
  cases z with
  | proof h e node air c v encode error failure s L dirs hn hm budget prover shared wiring observe =>
    exact stoppedPrivacy h e node air encode error failure s c v L dirs hn hm budget prover shared wiring observe

theorem many [Fintype S] (d : Plan S I View) (n q k p : ℕ) (start : PMF S)
    (ctx : ∀ j l, j+l+1 = n → ∀ x, Context View (reads n q k p)
      ((step d d.real j x).bind (run d d.real l (j+1)))
      ((step d d.sim j x).bind (run d d.real l (j+1)))) :
    Close (start.bind (run d d.real n 0)) (start.bind (run d d.sim n 0))
      (bound n q k p radix orderF) :=
  campaign d n q k p _ _ start fun j l eq x => one (ctx j l eq x)

#print axioms one
#print axioms many
end V2.ZK.Campaign
