import AspisRRSalt148Adaptive

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt148
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.RoundSalt2 AspisRR.RoundSalt17 AspisRR.RoundSalt144
open AspisRR.RoundSalt145 AspisRR.RoundSalt147
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

def saltPairGood {n : Nat} (v : Values n) (j : RoundSalt147.Coord n) (r : State) : Prop :=
  Function.Injective v ∧ Function.Injective (Function.update v j r)

private theorem update_exchange {n : Nat} (v : Values n) (j : RoundSalt147.Coord n) (r : State) :
    Function.update (Function.update v j r) j (v j) = v := by
  funext l
  by_cases h : l = j
  · subst l; simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

/-- Both salt-collision complements are preserved by the coordinate exchange. -/
theorem salt_pair_good_exchange {n : Nat} (v : Values n) (j : RoundSalt147.Coord n) (r : State) :
    saltPairGood (Function.update v j r) j (v j) ↔ saltPairGood v j r := by
  simp only [saltPairGood, update_exchange, and_comm]

/-- Two-world law with the ACTUAL adaptive payload prefix. Both salt
collision complements remain in the unnormalised submass. Every complete
suffix score is allowed, so additional event indicators may be retained there.
This does not assert that an adversary view is independent of its selected salt. -/
theorem actual_payload_two_world_law {Private O : Type} {n : Nat}
    (D : OrderedData Private) (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144)
    (q : Values n → Program Bytes State O)
    (score : Values n → State → View Bytes State O → ℚ) :
    mean (fun v : Values n => mean (fun r : State =>
      let fresh := Function.update v (coordinate m k f i) r
      let t := Round102.install (derivAddress (inventoryData D) s) fresh emptyTable
      if saltPairGood v (coordinate m k f i) r then
        lazyMean (payloadPrefix D v m k f) t (fun pre =>
          let e := payloadSwap v m k f i r pre.2
          lazyMean (rekey e (q fresh)) (Round167.cacheWrites pre.1 t)
            (fun z => score fresh (v (coordinate m k f i)) (rekeyView e.symm z)))
      else 0)) =
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        lazyMean (q v) (Round102.install (derivAddress (inventoryData D) s) v emptyTable)
          (score v r)
      else 0)) := by
  let j := coordinate m k f i
  let F := fun (v : Values n) (r : State) =>
    if saltPairGood v j r then
      lazyMean (q v) (Round102.install (derivAddress (inventoryData D) s) v emptyTable)
        (score v r) else 0
  calc
    _ = mean (fun v : Values n => mean (fun r : State =>
        F (Function.update v j r) (v j))) := by
      apply mean_congr
      intro v
      apply mean_congr
      intro r
      dsimp only [F]
      rw [salt_pair_good_exchange]
      by_cases good : saltPairGood v j r
      · rw [ite_eq_left good, ite_eq_left good]
        exact actual_payload_adaptive_law D s v (Function.update v j r) m k f i r
          good.1 good.2 (q (Function.update v j r)) (score (Function.update v j r) (v j))
      · rw [ite_eq_right good, ite_eq_right good]
    _ = _ := exchange_law j F

#print axioms salt_pair_good_exchange
#print axioms actual_payload_two_world_law
end AspisRR.RoundSalt148
end
