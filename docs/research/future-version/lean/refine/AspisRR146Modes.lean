import AspisRR146Transfer

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O R Z : Type} [DecidableEq I]

/-- Modes are code at each ask node; a continuation may choose its next mode
from any earlier answers. MEMO reads own, else samples and records. -/
inductive Mode | renew | cache | memo deriving DecidableEq
inductive Code (I A O : Type) where
  | done (o : O)
  | ask (mode : Mode) (i : I) (k : A → Code I A O)

/-- Structural expansion. `seen` is the honest own domain, never the prefix
cache. Every branch is expanded separately. A MEMO hit is CACHE; its first
touch is RENEW. This introduces no additional asks or tape coordinates. -/
def lower : Code I A O → (I → Prop) → Core.Code I A O
  | .done o, _ => .done o
  | .ask .cache i k, seen => .ask .cache i (fun a => lower (k a) seen)
  | .ask .renew i k, seen =>
      .ask .renew i (fun a => lower (k a) (fun x => x = i ∨ seen x))
  | .ask .memo i k, seen => if seen i then
      .ask .cache i (fun a => lower (k a) seen) else
      .ask .renew i (fun a => lower (k a) (fun x => x = i ∨ seen x))

def erase : Code I A O → Program I A O
  | .done o => .done o
  | .ask _ i k => .ask i (fun a => erase (k a))

theorem erase_lower (p : Code I A O) (seen : I → Prop) :
    Core.erase (lower p seen) = erase p := by
  induction p generalizing seen with
  | done o => rfl
  | ask mode i k ih =>
    cases mode <;> simp only [lower]
    · simp only [Core.erase,erase]; congr 1; funext a; exact ih a _
    · simp only [Core.erase,erase]; congr 1; funext a; exact ih a _
    · split_ifs <;> simp only [Core.erase,erase] <;>
        (congr 1; funext a; exact ih a _)

/-- Transparent structural predicates: these inspect all code branches.
CACHE requires a previous own read; MEMO never needs a previous read. -/
def Valid (p : Code I A O) (seen : I → Prop) : Prop := Core.Valid (lower p seen) seen 0
def Bounded (n : Nat) (p : Code I A O) : Prop :=
  Core.Bounded n (lower p (fun _ => False))

theorem valid_index (p : Core.Code I A O) (seen : I → Prop) (j t : Nat) :
    Core.Valid p seen j ↔ Core.Valid p seen t := by
  induction p generalizing seen j t with
  | done o => rfl
  | ask mode i k ih =>
    cases mode with
    | cache => exact and_congr_right (fun _ => forall_congr' (fun a => ih a seen (j+1) (t+1)))
    | renew => exact forall_congr' (fun a => ih a (fun x => x = i ∨ seen x) (j+1) (t+1))

@[simp] theorem valid_done (o : O) (seen : I → Prop) : Valid (.done o : Code I A O) seen := trivial
@[simp] theorem valid_cache (i : I) (k : A → Code I A O) (seen : I → Prop) :
    Valid (.ask .cache i k) seen ↔ seen i ∧ ∀ a, Valid (k a) seen := by
  simp only [Valid,lower,Core.Valid]; simp_rw [valid_index (j := 1) (t := 0)]
@[simp] theorem valid_renew (i : I) (k : A → Code I A O) (seen : I → Prop) :
    Valid (.ask .renew i k) seen ↔ ∀ a, Valid (k a) (fun x => x = i ∨ seen x) := by
  simp only [Valid,lower,Core.Valid]; simp_rw [valid_index (j := 1) (t := 0)]
@[simp] theorem valid_memo (i : I) (k : A → Code I A O) (seen : I → Prop) :
    Valid (.ask .memo i k) seen ↔
      if seen i then ∀ a, Valid (k a) seen
      else ∀ a, Valid (k a) (fun x => x = i ∨ seen x) := by
  by_cases h : seen i <;> simp only [Valid,lower,h,ite_true,ite_false,Core.Valid] <;>
    simp_rw [valid_index (j := 1) (t := 0)] <;> simp [h]

abbrev emptyCode (p : Code I A O) := lower p (fun _ => False)
def fresh (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) (p : Code I A O) :=
  Core.fresh S H D u (emptyCode p) (fun _ => none) 0
def cached (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) (p : Code I A O) :=
  Core.cached S H D u (emptyCode p) (fun _ => none) 0
def Alias (S : I → Prop) (H : I → A) (u : Nat → A) (p : Code I A O) : Prop :=
  Core.Alias S H u (emptyCode p) (fun _ => none) 0
def PreAny (D : Table I A) (S : I → Prop) (H : I → A) (u : Nat → A) (p : Code I A O) : Prop :=
  Core.PreAny D S H u (emptyCode p) (fun _ => none) 0
abbrev SharedAgree := @Round145.SharedAgree
abbrev prefix_agrees := @Round145.prefix_agrees

theorem hop12_point (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
    (p : Code I A O) (na : ¬Alias S H u p) (np : ¬PreAny D S H u p) :
    cached S H D u p = fresh S H D u p := Core.hop12_point S H D u _ na np

theorem suffix_oracle (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
    (p : Code I A O) (agree : SharedAgree S H D)
    (na : ¬Alias S H u p) (np : ¬PreAny D S H u p) (i : I) :
    complete (Round142.replay D (cached S H D u p).1) H i =
      if D i = none then complete (Round139.freshCache S (fresh S H D u p).1) H i
      else (D i).getD (H i) := Core.suffix_oracle S H D u _ agree na np i

theorem plain_modes (H : I → A) (p : Code I A O) (valid : Valid p (fun _ => False)) :
    Core.realModes H (emptyCode p) (fun _ => none) 0 =
      ((eval H (erase p)).1,some (eval H (erase p)).2) := by
  simpa only [erase_lower] using Core.plain_modes H (emptyCode p) (fun _ => False)
    (fun _ => none) 0 valid (by simp) (by simp)

abbrev CompleteView := Core.CompleteView
abbrev score := @Core.score
def actual (H : I → A) (pre : Program I A R) (p : Code I A O)
    (post : Option O → R → Program I A Z) := Core.actual H pre (emptyCode p) post
def cachedGame (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z) :=
  Core.cachedGame S H u pre (emptyCode p) post
def freshGame (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z) :=
  Core.freshGame S H u pre (emptyCode p) post
def Bad (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Code I A O) : Prop :=
  Alias S H u p ∨ PreAny (Round139.cache (eval H pre).1) S H u p

theorem actual_plain (H : I → A) (pre : Program I A R) (p : Code I A O)
    (post : Option O → R → Program I A Z) :
    actual H pre p post = Round143.actual H pre (erase p) post := by
  simp only [actual,Core.actual,erase_lower,Round143.actual]

theorem retained_sampling [Fintype I] [Fintype A] [Nonempty A]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
    (bound : Bounded n p) (valid : Valid p (fun _ => False))
    (test : CompleteView I A R O Z → ℚ) :
    mean (fun H => test (actual H pre p post)) =
      mean (fun H => mean (fun u : Fin n → A =>
        test (cachedGame S H (Round141.extend default u) pre p post))) :=
  Core.retained_sampling S default n pre (emptyCode p) post bound valid test

theorem event_transfer [Fintype I] [Fintype A] [Nonempty A]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
    (bound : Bounded n p) (valid : Valid p (fun _ => False))
    (E : CompleteView I A R O Z → Prop) :
    mean (fun H => score E (actual H pre p post)) ≤
      mean (fun H => mean (fun u : Fin n → A =>
        score E (freshGame S H (Round141.extend default u) pre p post))) +
      mean (fun H => mean (fun u : Fin n → A =>
        score (fun v => Bad S H (Round141.extend default v) pre p) u)) :=
  Core.event_transfer S default n pre (emptyCode p) post bound valid E

#print axioms Core.shared_answers
#print axioms Core.full_log_completion
#print axioms valid_index
#print axioms erase_lower
#print axioms valid_done
#print axioms valid_cache
#print axioms valid_renew
#print axioms valid_memo
#print axioms hop12_point
#print axioms suffix_oracle
#print axioms plain_modes
#print axioms actual_plain
#print axioms retained_sampling
#print axioms event_transfer
end AspisRR.Round146
