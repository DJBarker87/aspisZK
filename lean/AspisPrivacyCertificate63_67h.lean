import AspisPrivacyCertificate63_67g

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Cache update operations in the native trace and the pure criterion agree. -/
theorem put_update67 (own : Table Bytes State) (a : Bytes) (b : State) :
    put own a b = Function.update own a (some b) := by
  funext z
  by_cases equal_added : z = a <;> simp [put,Function.update,equal_added]

theorem logConsumed_append67 (S : Bytes → Prop) (own : Table Bytes State)
    (xs ys : List (Bytes × State)) :
    logConsumed66 S own (xs ++ ys) = logConsumed66 S own xs ++
      logConsumed66 S (cacheAfter67 own xs) ys := by
  induction xs generalizing own with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append,logConsumed66,cacheAfter67,put_update67,ih]

theorem logConsumed_length67 (S : Bytes → Prop) (own : Table Bytes State)
    (xs : List (Bytes × State)) : (logConsumed66 S own xs).length = xs.length := by
  induction xs generalizing own with
  | nil => rfl
  | cons e es ih => simp only [logConsumed66,List.length_cons,ih]

/-- A cached read has a false consumption flag at its exact physical slot.
The ADDED cache_added input is the exact native prefix-cache fact. -/
theorem cached_flag_false67 (S : Bytes → Prop) (own : Table Bytes State)
    (before after_reads : List (Bytes × State)) (a : Bytes) (b : State)
    (cache_added : cacheAfter67 own before a ≠ none) :
    (logConsumed66 S own (before ++ (a,b) :: after_reads))[before.length]? = some false := by
  rw [logConsumed_append67]
  rw [List.getElem?_append_right (by rw [logConsumed_length67])]
  rw [logConsumed_length67,Nat.sub_self]
  simp only [logConsumed66,List.getElem?_cons_zero]
  simp [cache_added]

/-- Initial-store nonce reservation is an input check, not oracle-cache
seeding. Even the terminal path performs its precommit read. -/
theorem prelude_reservation67 (H : Hash) (st : Statement) (w : Witness) (coins : Coins)
    (enc : Encoder480) (available : Fin 16 → Bool) (store : Store) (sec : Secrets)
    (entropy_added : getSecrets coins available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    eval H (preludeCode st w coins enc available store) =
      (reads H [.statement st.pub.pubBytes,
        .precommit st.pub.pubBytes st.variant (answer H (.statement st.pub.pubBytes)) sec.nonce],
       ⟨.Rejected .reservation,store,[.statement st.pub.pubBytes,
         .precommit st.pub.pubBytes st.variant (answer H (.statement st.pub.pubBytes)) sec.nonce]⟩) := by
  rw [preludeCode_eval]
  simp only [prelude,entropy_added,reserve,if_pos reserved_added,finiteResult,finiteOutcome]

#print axioms put_update67
#print axioms logConsumed_append67
#print axioms logConsumed_length67
#print axioms cached_flag_false67
#print axioms prelude_reservation67
end PTOP.AspisPrivacyCertificate62
