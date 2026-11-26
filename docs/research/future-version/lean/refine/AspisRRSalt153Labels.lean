import AspisRRSalt117Window
import AspisRRSalt130Alias
import AspisRRSalt144Family

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt153
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.RoundSalt8 AspisRR.RoundSalt144
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Distinct salted leaf inputs give distinct LABEL coordinates. Payloads
may vary by position. No leaf-preimage event occurs in this statement. -/
theorem salted_label_addresses (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (distinct : Function.Injective salts) :
    Function.Injective (fun i : Fin 262144 => famAddr f.val pay (familySalt salts) i.val) := by
  intro i j eq
  apply distinct
  have h := RoundSalt130.leaf_alias_salts f.val f.val pay pay
    (familySalt salts) (familySalt salts) i.val j.val eq
  simpa only [familySalt,dite_eq_left i.isLt,dite_eq_left j.isLt] using h

/-- Exact pre-sampling of the oracle's leaf ANSWERS, distinct from its salt
derivation answers. It applies to every adaptive continuation and score.
Freshness is relative to the retained table, not to an empty history. -/
theorem salted_label_law {O : Type} (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (distinct : Function.Injective salts)
    (p : Program Bytes State O) (t : Table Bytes State)
    (fresh : ∀ i : Fin 262144, t (famAddr f.val pay (familySalt salts) i.val) = none)
    (score : View Bytes State O → ℚ) :
    lazyMean p t score = mean (fun labels : Fin 262144 → State =>
      lazyMean p (Round102.install
        (fun i : Fin 262144 => famAddr f.val pay (familySalt salts) i.val) labels t) score) :=
  Round102.presample_distinct _ (salted_label_addresses f pay salts distinct) p t fresh score

/-- A label-independent lazy reference can choose stored bytes adaptively.
The independent label average is outside that SAME lazy law. No assumption
about which bytes the adversary chooses or queries is made. -/
theorem reference_stored_labels (B W : Nat) (q : Program Bytes State Bytes)
    (t : Table Bytes State)
    (budget : ∀ H, ((eval (complete t H) q).2.length - 31) ≤ W) :
    mean (fun labels : Fin B → State => lazyMean q t (fun z =>
      if ∃ i, Round56.SuppliedLabel z.2 (labels i) then (1:ℚ) else 0)) ≤
      (W:ℚ)*B/(2:ℚ)^256 := by
  rw [← lazyMean_mean]
  apply Round102.lazyMean_bound
  intro H
  apply le_trans (RoundSalt117.fixed_stored_windows B (eval (complete t H) q).2)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast budget H

#print axioms salted_label_addresses
#print axioms salted_label_law
#print axioms reference_stored_labels
end AspisRR.RoundSalt153
end
