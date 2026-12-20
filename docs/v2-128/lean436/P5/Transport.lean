import P5.Reserve
import P5.Numbers

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange
open IOP

variable {Q : ℕ} (e : Fin orderF ≃ F) (u : User)

local notation "X" => Raw (v2 e)

/-- A description in terms of individual reads. On repeats byteRun
ignores the offered value. Ordinary calls take the digest coordinate.
A squeeze takes a word reserved by an earlier call. -/
structure Lift (Q : ℕ) (trace : Exchange.Trace) (l : Log Bytes X) where
  offers : Words Q
  calls : Group e Q
  noise : Noise e Q
  byteLog : byteRun u Q [] offers = trace
  groupedLog : logAt (fun _ i => parse (request u i (past i offers))) calls Q = l
  link : ∀ i, offers i = (once (proposed e u) i (past i offers)).elim
    (calls i).1 (fun j => bundle e ((calls j.1).2,noise j.1) j.2)

def liftLog (d : Noise e Q) (w : Group e Q) := logAt (reads e u d) w Q

theorem realisation (d : Noise e Q) (w : Group e Q) :
    Nonempty (Lift e u Q (transcript e u (once (proposed e u)) (w,d)) (liftLog e u d w)) := by
  refine ⟨⟨exposed e u d w,w,d,rfl,?_,oracleOffer e u d w⟩⟩
  have ext (t : ℕ) :
      logAt (fun _ i => parse (request u i (past i (exposed e u d w)))) w t =
        logAt (reads e u d) w t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [logAt,logAt,ih]; rfl
  exact ext Q

variable (D : Geometry M F G)
local notation "S" => Game D Record.excluded

def uncovered (decode : Packing (v2 e) S) (book : Book S Bytes X) (Q : ℕ)
    (trace : Exchange.Trace) :=
  ¬∃ l, Nonempty (Lift e u Q trace l) ∧ Clean (fault S (grouped (v2 e) S decode) book) l

theorem reduction (decode : Packing (v2 e) S) (book : Book S Bytes X)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => uncovered e u D decode book Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q := by
  let bad := fault S (grouped (v2 e) S decode) book
  have hf : 1 ≤ factor := by unfold factor; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have localLaw : ∀ l k, prob (event (bad l k)) ≤ factor * readLimit := by
    apply local_error S _ book (fun _ => factor) (fun _ => zero_le_one.trans hf) _
      (per_stage D bch) (fun i => mul_le_mul_of_nonneg_left (read_bound i) (zero_le_one.trans hf))
    intro i z
    exact (grouped_density (v2 e) S decode i z).trans
      (div_le_div_of_nonneg_right (limits e i) (Nat.cast_nonneg _))
  rw [bytes e u (once (proposed e u))]
  have h := sections (Equiv.refl (Group e Q × Noise e Q))
    (fun d => event fun w => ¬Clean bad (liftLog e u d w))
    (fun d => bound _ bad localLaw (causal e u d))
  apply le_trans _ h
  apply prob_mono
  rintro ⟨w,d⟩ hw
  rw [occurs,occurs]
  exact fun ok => occurs.mp hw ⟨_,realisation e u d w,ok⟩

/-- Apply the reduction to any byte event for which every clean
completion preserves the submitted transcript and its failed extraction. -/
theorem transportWin (decode : Packing (v2 e) S) (book : Book S Bytes X)
    (layout : Layout M F G Bytes) (order : Scan)
    (submit : Log Bytes X → Submission D Bytes X → Prop)
    (C : Codes D) (restore : Restoration D layout submit (grouped (v2 e) S decode) book C)
    (bch : BCH25_Theorem_4_6 G) (Q : ℕ) (E : Exchange.Trace → Prop)
    (transfer : ∀ t l, Lift e u Q t l → Clean (fun _ _ _ => False) l →
      E t → win D layout order submit l) :
    prob (event fun y => E (byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q := by
  apply le_trans _ (reduction e u D decode book bch Q)
  apply prob_mono
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨l,⟨v⟩,ok⟩
  exact extractable D layout order submit _ book C restore l ok
    (transfer _ _ v (unmarked ok) hy)

#print axioms realisation
#print axioms reduction
#print axioms transportWin
end V2.Sound.RO.Exchange
