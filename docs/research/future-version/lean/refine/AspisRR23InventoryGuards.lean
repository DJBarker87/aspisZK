import AspisRR23Satisfiers

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
variable {Tape : Type}
attribute [local instance] Classical.propDecidable

theorem missing_cache_fails_inventory (inventory : History → PriorInventory)
    (externalKnowledge : History → Finset Bytes) (h : History) (a : Bytes)
    (cached : h.table a ≠ none) (missing : a ∉ (inventory h).tableSupport) :
    ¬ HistoryInvariant inventory externalKnowledge h := by
  intro good
  exact missing ((good.2.1 a).mp cached)

theorem missing_external_guess_fails_inventory (inventory : History → PriorInventory)
    (externalKnowledge : History → Finset Bytes) (h : History) (a : Bytes)
    (known : a ∈ externalKnowledge h) (missing : a ∉ (inventory h).knowledge) :
    ¬ HistoryInvariant inventory externalKnowledge h := by
  intro good
  exact missing (good.1 a known)

theorem missing_cached_value_fails_inventory (inventory : History → PriorInventory)
    (externalKnowledge : History → Finset Bytes) (h : History) (a : Bytes) (v : State)
    (cached : h.table a = some v) (missing : bytes v ∉ (inventory h).knowledge) :
    ¬ HistoryInvariant inventory externalKnowledge h := by
  intro good
  have support := (good.2.1 a).mp (by rw [cached]; exact Option.some_ne_none v)
  exact missing ((good.2.2.1 a support).2 v cached)

#print axioms missing_cached_value_fails_inventory

/-- The explicit outside-domain charge cannot be dropped or set tiny when a
unit-mass prior-knowledge hit is present outside the certified domain. -/
theorem outside_draw_fails_small_charge (r : JointCall Tape) (x : Public) (h : History)
    (drawn : DrawsObserver Tape) (reachable : History → Prop)
    (inventory : History → PriorInventory) (externalKnowledge : History → Finset Bytes)
    (charge outsideCharge : History → ℚ) (outside : ¬ reachable h)
    (hit : DrawHit (drawn x h r) (inventory h).knowledge) (small : outsideCharge h < 1) :
    ¬ DrawsFresh (singletonSimulator r) drawn reachable inventory externalKnowledge charge outsideCharge := by
  intro good
  have bound := (good.2 x h).2.2
  rw [if_neg (fun both => outside both.1)] at bound
  have one : (1 : ℚ) ≤ outsideCharge h := by
    simpa [singletonSimulator, probability, hit] using bound
  exact (not_le_of_gt small) one

/-- Equal erased records do not justify replacing a private execution index.
An independently different run in the joint law is detected by a joint test. -/
theorem wrong_private_run_fails_joint_law (tape other : Tape) (different : tape ≠ other)
    (x : Public) (h : History) :
    ¬ JointLaw (abortSimulator tape) 1 (abortCode other) := by
  intro good
  have eq := good.2.2 x h (fun r => if r.privateRun = tape then (1 : ℚ) else 0)
  have ne : other ≠ tape := Ne.symm different
  simp [abortSimulator, abortCode, abortRecord, mean, lazyMean, ne] at eq

theorem opening_start_exact (x : Public) (variant : Fin 256) (state : State) :
    frameAddress x (.openingStart variant state) = openingStartAddress variant state := rfl

theorem empty_attempts_no_prefix (x : Public) :
    ([] : List AttemptPublic).flatMap (attemptPrefix x) = [] := rfl

theorem digest_only_prefix (x : Public) (attempt : Nat) :
    attemptPrefix x ⟨attempt,none⟩ = [AspisRR.Fixed.statementDigestAddress x] := rfl

theorem retry_precommit_retained (x : Public) (before after : List AttemptPublic)
    (attempt : Nat) (variant : Fin 256) (digest nonce : State) :
    AspisRR.Fixed.precommitAddress x variant digest nonce ∈
      (before ++ ⟨attempt,some (variant,digest,nonce)⟩ :: after).flatMap (attemptPrefix x) := by
  simp [List.flatMap_append, attemptPrefix]

#print axioms missing_cache_fails_inventory
#print axioms missing_external_guess_fails_inventory
#print axioms outside_draw_fails_small_charge
#print axioms wrong_private_run_fails_joint_law
#print axioms opening_start_exact
#print axioms empty_attempts_no_prefix
#print axioms digest_only_prefix
#print axioms retry_precommit_retained
end AspisRR.Repaired
end
