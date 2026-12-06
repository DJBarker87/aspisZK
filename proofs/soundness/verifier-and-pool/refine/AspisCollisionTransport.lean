import AspisDigTransport
import AspisCollisionFailureBound

/-! Probability composition interface. The concrete emitted caller obligations
are explicit premises here and are NOT discharged by this generic theorem. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRefine.Collision
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4
open Transport LengthDomain Extension
attribute [local instance] Classical.propDecidable
attribute [local irreducible] AspisR33.exp

/-- Off-collision acceptance and accepted-run collision coverage suffice.
The context may depend on the entire oracle, just as in P0-DIG. This is a
generic probability transport, not a proof of either premise for Rust. -/
theorem transport_offCollision {Context : Type}
    (Accepts : Context → (Bytes → State) → Input → Prop)
    (Bad : Context → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (refines : ∀ c H input, Accepts c H input → ¬ Bad c H input → ModelAccepts D H input)
    (covered : ∀ c H, Accepts c H (eval H P).2 → Bad c H (eval H P).2 →
      RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D P)))
    (ctx : (Bytes → State) → Context) (g : Bytes → State) :
    mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
      rustFailureMass Accepts (ctx (extendWith (domain (lengthLimit P)) H g)) D P
        (extendWith (domain (lengthLimit P)) H g)) ≤
      lazyMean (AspisR33.exp D P) emptyTable (failureOrCollisionMass (Q+1111)) := by
  have pointwise : ∀ H : Bytes → State,
      rustFailureMass Accepts (ctx H) D P H ≤
        failureOrCollisionMass (Q+1111) (eval H (AspisR33.exp D P)) := by
    intro H
    unfold rustFailureMass failureOrCollisionMass
    apply mean_mono
    intro coins
    apply indicator_mono
    rintro ⟨ha,hf⟩
    by_cases hb : Bad (ctx H) H (eval H P).2
    · exact Or.inr (covered (ctx H) H ha hb)
    · exact Or.inl ⟨(experiment_acceptance D P H).mpr (refines (ctx H) H _ ha hb),hf⟩
  calc
    _ ≤ mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
        failureOrCollisionMass (Q+1111)
          (eval (extendWith (domain (lengthLimit P)) H g) (AspisR33.exp D P))) :=
      mean_mono (fun H => pointwise _)
    _ = _ := finite_support_extension_law (AspisR33.exp D P) _
      (experiment_domain D P) g _

/-- The same bound40P RHS after the two explicit caller obligations above.
No extra kappa is introduced by probability composition. -/
theorem failure_bound_offCollision {Context : Type}
    (Accepts : Context → (Bytes → State) → Input → Prop)
    (Bad : Context → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (refines : ∀ c H input, Accepts c H input → ¬ Bad c H input → ModelAccepts D H input)
    (covered : ∀ c H, Accepts c H (eval H P).2 → Bad c H (eval H P).2 →
      RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D P)))
    (ctx : (Bytes → State) → Context) (g : Bytes → State) :
    mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
      rustFailureMass Accepts (ctx (extendWith (domain (lengthLimit P)) H g)) D P
        (extendWith (domain (lengthLimit P)) H g)) +
        QueryScanModelFailure.failureProbability (2^18) ≤
      BinCombinedMerkleCollision.kappa (Q+1111) +
        ((Q:ℚ)*AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1/(2:ℚ)^126 + 1/(2:ℚ)^454 :=
  (add_le_add (transport_offCollision Accepts Bad D P Q refines covered ctx g) le_rfl).trans
    (failure_union_collision_bound40P_model D P Q hq)

/-- The unchanged per-query constant for the same conditional composition. -/
theorem failure_per_query_offCollision {Context : Type}
    (Accepts : Context → (Bytes → State) → Input → Prop)
    (Bad : Context → (Bytes → State) → Input → Prop)
    (D : LiteralByteProtocol.Decoder) (P : Prover) (Q : Nat) (hQ : Q ≤ 2^150)
    (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ Q)
    (refines : ∀ c H input, Accepts c H input → ¬ Bad c H input → ModelAccepts D H input)
    (covered : ∀ c H, Accepts c H (eval H P).2 → Bad c H (eval H P).2 →
      RecordedBinaryExperimentBin.binaryCollision (Q+1111) (eval H (AspisR33.exp D P)))
    (ctx : (Bytes → State) → Context) (g : Bytes → State) :
    mean (fun H : {q // q ∈ domain (lengthLimit P)} → State =>
      rustFailureMass Accepts (ctx (extendWith (domain (lengthLimit P)) H g)) D P
        (extendWith (domain (lengthLimit P)) H g)) +
        QueryScanModelFailure.failureProbability (2^18) ≤ ((Q:ℚ)+1)/2^100 :=
  (failure_bound_offCollision Accepts Bad D P Q hq refines covered ctx g).trans
    (AspisNumeric.rhs_per_query Q hQ)

#print axioms failure_per_query_offCollision

#print axioms transport_offCollision
#print axioms failure_bound_offCollision
end AspisRefine.Collision
end
