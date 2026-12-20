import F2AverageFirstReach
import F2MorningTraceFactor

/-! The compiled public oracle at an adaptive query has exactly two
possible outputs. Track only splits of the still compatible tables. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open Classical F2Fac F2Reduction F2WitnessIdeal
local notation "Pub" => AspisRR.Public

abbrev Family := Table → Prop
abbrev Forecast := Family → Query → Bool

def hit (t : Table) (q : Query) : Bool := decide (q.2.publicInput = t q.2.note)
def reply (q : Query) (b : Bool) : Option Pub := if b then some q.2.publicInput else none

theorem answer_eq (t : Table) (q : Query) : answer t q = reply q (hit t q) := by
  simp [answer,reply,hit]

theorem answer_iff (s t : Table) (q : Query) : answer s q = answer t q ↔ hit s q = hit t q := by
  rw [answer_eq,answer_eq]
  cases hit s q <;> cases hit t q <;> simp [reply]

def keep (P : Family) (q : Query) (b : Bool) : Family := fun t => P t ∧ hit t q = b

def possible (P : Family) (q : Query) (b : Bool) := ∃ t, keep P q b t

theorem repeated (P : Family) (q : Query) (b : Bool) :
    ¬ possible (keep P q b) q (!b) := by
  rintro ⟨t,⟨_,h⟩,e⟩
  rw [h] at e
  cases b <;> contradiction

theorem fixed_note (P : Family) (q r : Query) (h : r.2.note = q.2.note)
    (s t : Table) (hs : keep P q true s) (ht : keep P q true t) :
    hit s r = hit t r := by
  have a := of_decide_eq_true hs.2
  have b := of_decide_eq_true ht.2
  unfold hit
  rw [h,← a,← b]

variable {J : Type} (f : Forecast) (t : Table)
abbrev Tree (J : Type) := Inter Query Pub J

/-- First counter counts genuine binary choices. Second counts wrong
forecasts at those choices. The same real KDF is used on both branches. -/
def effort : Tree J → Family → Nat × Nat
  | .done _, _ => (0,0)
  | .kdf x k, P => effort (k (realKDF x)) P
  | .pub q k, P =>
    let b := hit t q
    let z := effort (k (reply q b)) (keep P q b)
    if possible P q (!b) then (z.1+1,z.2 + if b = f P q then 0 else 1) else z

theorem effort_le (p : Tree J) (P : Family) :
    (effort f t p P).2 ≤ (effort f t p P).1 ∧
    (effort f t p P).1 ≤ (replies (answer t) p).length := by
  induction p generalizing P with
  | done => exact ⟨le_rfl,le_rfl⟩
  | kdf x k ih => exact ih _ _
  | pub q k ih =>
    rw [effort,replies,answer_eq,List.length_cons]
    have h := ih (reply q (hit t q)) (keep P q (hit t q))
    split
    · split <;> omega
    · omega

#print axioms answer_eq
#print axioms answer_iff
#print axioms repeated
#print axioms fixed_note
#print axioms effort_le
end AspisE2E.F2Average.Routing
