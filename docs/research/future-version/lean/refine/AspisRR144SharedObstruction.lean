import AspisRR143Evidence
import AspisRR142Compatibility

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round144
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode fresh cached run replay)
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

/-- Round144 candidate events: only non-shared renewing asks are tested.
The execution, abort behaviour and tape positions are exactly round142's.
These definitions supersede the old events only in the statements below;
this STOP does not establish the requested MEMO/adaptive-mode chain. -/
def event (test : Table I A → I → Prop) (m : Nat → Mode)
    (S : I → Prop) (H : I → A) (u : Nat → A) :
    Program I A O → Table I A → Nat → Prop
  | .done _, _, _ => False
  | .ask i k, own, j =>
    match m j with
    | .cache => match own i with
      | none => False
      | some a => event test m S H u (k a) own (j+1)
    | .renew => (¬S i ∧ test own i) ∨ event test m S H u
        (k (if S i then H i else u j))
        (put own i (if S i then H i else u j)) (j+1)

def Alias := @event I A O _ (fun own i => own i ≠ none)
def PreAny (D : Table I A) := @event I A O _ (fun _ i => D i ≠ none)

/-- The unchanged round142 suffix conclusion, with the revised events.
It quantifies over ARBITRARY D, as round142.suffix_oracle does. -/
def ArbitraryPrefixSuffix : Prop :=
  ∀ (m : Nat → Mode) (S : I → Prop) (H : I → A) (D : Table I A)
    (u : Nat → A) (p : Program I A O),
    ¬Alias m S H u p (fun _ => none) 0 →
    ¬PreAny D m S H u p (fun _ => none) 0 →
    ∀ i, complete (replay D (cached m S H D u p (fun _ => none) 0).1) H i =
      if D i = none then
        complete (Round139.freshCache S (fresh m S H D u p (fun _ => none) 0).1) H i
      else (D i).getD (H i)

namespace Shared

def modes : Nat → Mode := fun _ => .renew
def shared : Unit → Prop := fun _ => True
def H : Unit → Bool := fun _ => false
def D : Table Unit Bool := fun _ => some true
def tape : Nat → Bool := fun _ => false
def ask : Program Unit Bool Bool := .ask () (fun a => .done a)

def actualSuffix (base : Unit → Bool) (d : Table Unit Bool) (u : Nat → Bool) :=
  complete (replay d (cached modes shared base d u ask (fun _ => none) 0).1) base ()
def claimedSuffix (base : Unit → Bool) (d : Table Unit Bool) (u : Nat → Bool) :=
  if d () = none then
    complete (Round139.freshCache shared
      (fresh modes shared base d u ask (fun _ => none) 0).1) base ()
  else (d ()).getD (base ())

/-- ALL premises hold simultaneously; the honest views agree, but the
unchanged suffix conclusion evaluates to false = true. D is deliberately
arbitrary, not the answer cache of a prefix evaluated against this H. -/
theorem suffix_counterexample :
    ¬Alias modes shared H tape ask (fun _ => none) 0 ∧
    ¬PreAny D modes shared H tape ask (fun _ => none) 0 ∧
    cached modes shared H D tape ask (fun _ => none) 0 =
      fresh modes shared H D tape ask (fun _ => none) 0 ∧
    actualSuffix H D tape = false ∧ claimedSuffix H D tape = true := by
  simp [Alias,PreAny,event,modes,shared,H,D,tape,ask,cached,fresh,run,
    actualSuffix,claimedSuffix,replay,complete,put]

theorem suffix_statement_false :
    ¬ArbitraryPrefixSuffix (I := Unit) (A := Bool) (O := Bool) := by
  intro h
  have eq := h modes shared H D tape ask
    suffix_counterexample.1 suffix_counterexample.2.1 ()
  change actualSuffix H D tape = claimedSuffix H D tape at eq
  rw [suffix_counterexample.2.2.2.1,suffix_counterexample.2.2.2.2] at eq
  cases eq

/-- Failure mass1 and revised Bad mass0 on an independent uniform tape.
The full suffix view also differs: its only read returns these values. -/
theorem counterexample_masses :
    mean (fun u : Fin 1 → Bool => if
      actualSuffix H D (Round141.extend false u) ≠
        claimedSuffix H D (Round141.extend false u) then (1:ℚ) else 0) = 1 ∧
    mean (fun u : Fin 1 → Bool => if
      Alias modes shared H (Round141.extend false u) ask (fun _ => none) 0 ∨
      PreAny D modes shared H (Round141.extend false u) ask (fun _ => none) 0
      then (1:ℚ) else 0) = 0 := by
  simp [actualSuffix,claimedSuffix,Alias,PreAny,event,modes,shared,H,D,ask,
    cached,fresh,run,replay,complete,put,mean_const]

/-- The requested genuine-prefix diagnostic. The prefix and honest program
both ask the shared address. Its FULL prefix answer cache is consistent.
Old Bad is certain, revised Bad is impossible, honest and suffix views agree. -/
theorem genuine_prefix_point (base : Unit → Bool) (u : Nat → Bool) :
    let d := Round139.cache (eval base ask).1
    (Round142.Alias modes shared base u ask (fun _ => none) 0 ∨
      Round142.PreAny d modes shared base u ask (fun _ => none) 0) ∧
    ¬(Alias modes shared base u ask (fun _ => none) 0 ∨
      PreAny d modes shared base u ask (fun _ => none) 0) ∧
    cached modes shared base d u ask (fun _ => none) 0 =
      fresh modes shared base d u ask (fun _ => none) 0 ∧
    actualSuffix base d u = claimedSuffix base d u := by
  simp [Round142.Alias,Round142.PreAny,Round142.event,Alias,PreAny,event,
    Round139.cache,eval,ask,modes,shared,cached,fresh,run,put,
    actualSuffix,claimedSuffix,replay,complete]

theorem genuine_prefix_masses :
    mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      if Round142.Alias modes shared base (Round141.extend false u) ask (fun _ => none) 0 ∨
        Round142.PreAny (Round139.cache (eval base ask).1) modes shared base
          (Round141.extend false u) ask (fun _ => none) 0 then (1:ℚ) else 0)) = 1 ∧
    mean (fun base : Unit → Bool => mean (fun u : Fin 1 → Bool =>
      if Alias modes shared base (Round141.extend false u) ask (fun _ => none) 0 ∨
        PreAny (Round139.cache (eval base ask).1) modes shared base
          (Round141.extend false u) ask (fun _ => none) 0 then (1:ℚ) else 0)) = 0 := by
  constructor
  · simp only [(genuine_prefix_point _ _).1,ite_true,mean_const]
  · simp only [(genuine_prefix_point _ _).2.1,ite_false,mean_const]

end Shared

/-- Literal round140 collision remains a non-shared RENEW collision. -/
theorem round140_collision :
    Alias (fun _ => .renew) Round140.shared Round140.H (Round140.tape 0)
      Round140.honest (fun _ => none) 0 := by
  norm_num [Alias,event,Round140.honest,Round140.shared,Round140.tape,put]

/-- Reuse the unchanged diagnostics by application, without replaying their
source modules. These are their original masses, not a MEMO-mode lift. -/
theorem round143_violators :
    (mean (fun h : Unit → Bool =>
      if h () = true ∧ h () = false then (1:ℚ) else 0) = 0 ∧
    mean (fun h : Unit → Bool => mean (fun k : Unit → Bool =>
      if h () = true ∧ k () = false then (1:ℚ) else 0)) = 1/4) ∧
    (mean (fun h : Unit → Bool => if h () = h () then (1:ℚ) else 0) = 1 ∧
    mean (fun h : Unit → Bool => mean (fun a : Bool =>
      if (cached (fun _ => .renew) (fun _ : Unit => False) h
        (fun _ => none) (fun _ => a) Shared.ask (fun _ => none) 0).2 = some (h ())
      then (1:ℚ) else 0)) = 1/2) ∧
    ((∑ _ : Unit, (2:ℚ)) = 2 ∧ (∑ _ : Unit, (2:ℚ) * 1) = 2 ∧
      (∑ _ : Unit, (2:ℚ) * 0) = 0 ∧
      ¬ (∑ _ : Unit, (2:ℚ) * 1) ≤ (∑ _ : Unit, (2:ℚ) * 0) + 1) :=
  ⟨Round143.Evidence.independent_suffix_violator,
    Round143.Evidence.dropped_prefix_violator,Round143.Evidence.observer_weight_violator⟩

#print axioms Shared.suffix_counterexample
#print axioms Shared.suffix_statement_false
#print axioms Shared.counterexample_masses
#print axioms Shared.genuine_prefix_point
#print axioms Shared.genuine_prefix_masses
#print axioms round140_collision
#print axioms round143_violators
end AspisRR.Round144
