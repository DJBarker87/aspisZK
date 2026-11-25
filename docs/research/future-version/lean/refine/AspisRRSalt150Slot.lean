import AspisRRSalt150Observation

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt17
open AspisRR.RoundSalt145 AspisRR.RoundSalt146 AspisRR.RoundSalt147
open AspisRR.RoundSalt148 AspisRR.RoundSalt149
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

def slotMass {Private : Type} {n : Nat} (D : OrderedData Private) (shown : ShowPlan)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State)
    (post : Reply → Program Bytes State Input) (base : Input) (q : Nat) : ℚ :=
  lazyMean (observationProgram D s m k post) (reserved D s v)
    (fun z => if leafStep D shown s v m k f i r (cutObservation base q z.2) then 1 else 0)

/-- One actual adversary read slot, viewed on the full observation program.
There is no hypothesis on the input at this slot or on the submitted bytes. -/
theorem leaf_slot_bound {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input) (base : Input) (q : Nat) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        slotMass D shown s v m k f i r post base q else 0)) ≤ 2/(2:ℚ)^256 := by
  have same (v : Values n) (r : State) :
      slotMass D shown s v m k f i r post base q =
      leafStepMass D shown s v m k f i r
        (fun reply => beforeRead base q (post reply)) := by
    unfold slotMass leafStepMass
    apply Round179.cached_eval_transport
      (observationProgram D s m k post)
      (observationProgram D s m k (fun reply => beforeRead base q (post reply)))
      (reserved D s v)
    intro H
    rw [observation_before_read]
  simp_rw [same]
  exact leaf_step_bound D shown factors s distinct m k f i _

#print axioms leaf_slot_bound
end AspisRR.RoundSalt150
end
