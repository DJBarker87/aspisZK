import AspisPrivacyCertificate63_67c

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pure range invariant for a first-touch cache. All ADDED hypotheses state
only membership in the supplied predicate, with no protocol row. -/
theorem tapeEval_cache_pred67 {A O : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (cut : O) (P : State → Prop) :
    ∀ (n : Nat) (p : Program Bytes State O) (c : Cache A State)
      (u : Fin n → State) (sigma : ↥S → State),
      (∀ a v, c a = some v → P v) → (∀ i, P (u i)) → (∀ a, P (sigma a)) →
      ∀ a v, (tapeEval29 S encode id cut n p c u sigma).cache a = some v → P v := by
  intro n
  induction n with
  | zero =>
    intro p c u sigma hc_added hu_added hs_added
    cases p <;> exact hc_added
  | succ n ih =>
    intro p c u sigma hc_added hu_added hs_added
    cases p with
    | done o => exact ih (.done o) c (Fin.tail u) sigma hc_added (fun i => hu_added i.succ) hs_added
    | ask a k =>
      let b : State := if h : encode a ∈ S then sigma ⟨encode a,h⟩ else (c (encode a)).getD (u 0)
      let c' := Function.update c (encode a) (some b)
      have pb : P b := by
        by_cases shared_added : encode a ∈ S
        · simpa only [b,dif_pos shared_added] using hs_added ⟨encode a,shared_added⟩
        · cases cache_added : c (encode a) with
          | none => simpa only [b,dif_neg shared_added,cache_added,Option.getD_none] using hu_added 0
          | some v => simpa only [b,dif_neg shared_added,cache_added,Option.getD_some] using hc_added _ _ cache_added
      have pc : ∀ a v, c' a = some v → P v := by
        intro a' v equal_added
        by_cases same_added : a' = encode a
        · subst a'
          have bv : b = v := by simpa [c'] using equal_added
          exact bv ▸ pb
        · exact hc_added a' v (by simpa [c',Function.update_of_ne same_added] using equal_added)
      exact ih (k b) c' (Fin.tail u) sigma pc (fun i => hu_added i.succ) hs_added

/-- Completion adds only the shared answers or zero to the tape range. -/
theorem firstTouchHash_pred67 {A O : Type} [Fintype A] (S : Finset A)
    (encode : Bytes → A) (n : Nat) (p : Program Bytes State O) (cut : O)
    (u : Fin n → State) (sigma : ↥S → State) (P : State → Prop)
    (tape_added : ∀ i, P (u i)) (shared_added : ∀ a, P (sigma a))
    (zero_added : P zero) (a : A) :
    P (firstTouchHash29 S encode n p cut u sigma a) := by
  have range_added := tapeEval_cache_pred67 S encode cut P n p (fun _ => none) u sigma
    (by intro a v impossible_added; cases impossible_added) tape_added shared_added
  unfold firstTouchHash29 PrivacyGame.Chain.complete
  cases cache_added : (tapeEval29 S encode id cut n p (fun _ => none) u sigma).cache a with
  | none =>
    simp only [Option.getD_none]
    split_ifs with ha
    · exact shared_added ⟨a,ha⟩
    · exact zero_added
  | some v =>
    simp only [Option.getD_some]
    exact range_added a v cache_added

#print axioms tapeEval_cache_pred67
#print axioms firstTouchHash_pred67
end PTOP.AspisPrivacyCertificate62
