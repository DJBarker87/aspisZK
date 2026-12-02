import T1AssemblyPivot
import PrivacyGame5

/-! Deterministic erasure of the stronger internal replay observation.
No implementation or real-payment satisfier is assumed by these finite-law facts. -/
noncomputable section
namespace PTOP.PublicationProjectionS5

/-- Keep terminal/refusal tags and the successful index, erase the replay payload. -/
def dropReplay {Terminal Pi Log : Type} {K : Nat} :
    Terminal ⊕ Option (Fin K × (Pi × Log)) → Terminal ⊕ Option (Fin K × Pi)
  | .inl tag => .inl tag
  | .inr none => .inr none
  | .inr (some (i, (p, _))) => .inr (some (i, p))

/-- Optional further erasure of the successful attempt index. -/
def dropIndex {Terminal Pi : Type} {K : Nat} :
    Terminal ⊕ Option (Fin K × Pi) → Terminal ⊕ Option Pi
  | .inl tag => .inl tag
  | .inr none => .inr none
  | .inr (some (_, p)) => .inr (some p)

theorem push_comp {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (w : X → ℚ) (f : X → Y) (g : Y → Z) :
    T1AssemblyPivot.push (T1AssemblyPivot.push w f) g =
      T1AssemblyPivot.push w (fun x => g (f x)) := by
  funext z
  exact T1AssemblyPivot.push_event w f (fun y => g y = z)

/-- Every observer event after erasure pulls back to an event on the old view. -/
theorem near_projection {X Y : Type} [Fintype X] [Fintype Y]
    (w v : X → ℚ) (project : X → Y) (eps : ℚ)
    (h : T1AssemblyPivot.Near w v eps) :
    T1AssemblyPivot.Near (T1AssemblyPivot.push w project)
      (T1AssemblyPivot.push v project) eps := by
  intro event
  rw [T1AssemblyPivot.push_event, T1AssemblyPivot.push_event]
  exact h (fun x => event (project x))

/-- Pull a projected observer back to the stronger internal view. Its first
phase and its query budgets are unchanged. -/
def pullObserver {A B X Y R : Type} {Q1 Q2 : Nat} (project : X → Y)
    (d : PrivacyGame.Chain.TwoPhase A B Y R Q1 Q2) :
    PrivacyGame.Chain.TwoPhase A B X R Q1 Q2 where
  before := d.before
  after := fun x r => d.after (project x) r

/-- Postprocess only the result of a query tree; keep every oracle operation. -/
def mapOutput {A B X Y : Type} (project : X → Y) : {N : Nat} →
    PrivacyGame.Chain.Tree A B X N → PrivacyGame.Chain.Tree A B Y N
  | _, .done x => .done (project x)
  | _, .skip t => .skip (mapOutput project t)
  | _, .ask mode a k => .ask mode a (fun b => mapOutput project (k b))

theorem real_mapOutput {A B X Y : Type} (project : X → Y) {N : Nat}
    (t : PrivacyGame.Chain.Tree A B X N) (h : A → B) :
    PrivacyGame.Chain.real (mapOutput project t) h = project (PrivacyGame.Chain.real t h) := by
  induction t with
  | done x => rfl
  | skip t ih => exact ih
  | ask mode a k ih => exact ih (h a)

/-- Exact real-game transport, including the adaptive second oracle phase. -/
theorem G0_projection {A B C X Y R : Type} [Fintype A] [Fintype B] [Nonempty B]
    [Fintype X] [Fintype Y] {N Q1 Q2 : Nat} (project : X → Y)
    (p : C → PrivacyGame.Chain.Tree A B X N)
    (d : PrivacyGame.Chain.TwoPhase A B Y R Q1 Q2)
    (x : PrivacyGame.Chain.Space A B C N) :
    PrivacyGame.Chain.G0 (fun c => mapOutput project (p c)) d x =
      PrivacyGame.Chain.G0 p (pullObserver project d) x := by
  simp only [PrivacyGame.Chain.G0, pullObserver, real_mapOutput]

/-- The ideal comparison keeps its old internal programming, including nonce
operands; only the observer's publication argument is projected. -/
theorem G4_pullObserver {A B X Y R : Type} [Fintype A] [Fintype B] [Nonempty B]
    [Fintype X] [Fintype Y] {Q1 Q2 : Nat} (project : X → Y)
    (det : X → A → Option B) (d : PrivacyGame.Chain.TwoPhase A B Y R Q1 Q2)
    (h : A → B) (x : X) :
    PrivacyGame.Chain.G4 det (pullObserver project d) (h,x) =
      PrivacyGame.Chain.real (d.after (project x) (PrivacyGame.Chain.real d.before h))
        (PrivacyGame.programmed det x h) := rfl

#print axioms pullObserver
#print axioms mapOutput
#print axioms real_mapOutput
#print axioms G0_projection
#print axioms G4_pullObserver
#print axioms dropReplay
#print axioms dropIndex
#print axioms push_comp
#print axioms near_projection
end PTOP.PublicationProjectionS5
