import AspisRRSalt149Cut

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt149
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt148
attribute [local instance] Classical.propDecidable

open AspisV8R19.OracleResampling

attribute [local irreducible] mean

def observationMass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (v : Values n)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144) (r a : State)
    (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) : ℚ :=
  lazyMean (observationProgram D s m k post) (reserved D s v)
    (fun z => dataScore D shown s v m k f i r a score z.2)

private theorem resolved_mass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v w : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r a : State) (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) :
    lazyMean (resolvedObservation D s v m k post) (reserved D s w)
      (fun z => dataScore D shown s v m k f i r a score z.2.2) =
      observationMass D shown s v m k f i r a post score := by
  unfold resolvedObservation reserved observationMass
  exact resolved_law (derivAddress (inventoryData D) s)
    (RoundSalt131.derivation_inputs_distinct (inventoryData D) s distinct) v w
    (observationProgram D s m k post)
    (fun z => dataScore D shown s v m k f i r a score z.2)

private theorem cut_mass {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (score : State → View Bytes State Input → ℚ) :
    lazyMean (payloadPrefix D v m k f)
      (reserved D s (Function.update v (coordinate m k f i) r)) (fun pre =>
        lazyMean (rekey (payloadSwap v m k f i r pre.2)
          (resolvedObservation D s (Function.update v (coordinate m k f i) r) m k post))
          (Round167.cacheWrites pre.1 (reserved D s (Function.update v (coordinate m k f i) r)))
          (fun z => dataScore D shown s (Function.update v (coordinate m k f i) r) m k f i
            (v (coordinate m k f i)) r score z.2.2)) =
      observationMass D shown s v m k f i r r post score := by
  have captureLaw := Round180.captured_bind (payloadPrefix D v m k f)
    (fun pre => rekey (payloadSwap v m k f i r pre.2)
      (resolvedObservation D s (Function.update v (coordinate m k f i) r) m k post))
    (reserved D s (Function.update v (coordinate m k f i) r))
    (fun z : View Bytes State Observation =>
      dataScore D shown s (Function.update v (coordinate m k f i) r) m k f i
        (v (coordinate m k f i)) r score z.2)
  exact captureLaw.symm.trans
    ((observable_cut_join D shown factors s distinct v m k f i r post old fresh score).trans
      (resolved_mass D shown s distinct v _ m k f i r r post score))

/-- M2''(i): exact unnormalised no-read observable law. The selected old salt
can be replaced by an independent uniform cell in every observable-view score.
Both salt-injectivity indicators, the accepted-only opening exclusion and all
three no-read tests remain; no conditioning mass is divided out. -/
theorem no_read_observable_law {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (post : Reply → Program Bytes State Input)
    (score : State → View Bytes State Input → ℚ) :
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r (v (coordinate m k f i)) post score
      else 0)) =
    mean (fun v : Values n => mean (fun r : State =>
      if saltPairGood v (coordinate m k f i) r then
        observationMass D shown s v m k f i r r post score
      else 0)) := by
  let q := fun v : Values n => resolvedObservation D s v m k post
  let test := fun (v : Values n) (r : State)
    (z : View Bytes State (View Bytes State Observation)) =>
      dataScore D shown s v m k f i r (v (coordinate m k f i)) score z.2.2
  have law := actual_payload_two_world_law D s m k f i q test
  calc
    _ = mean (fun v : Values n => mean (fun r : State =>
        if saltPairGood v (coordinate m k f i) r then
          lazyMean (q v) (reserved D s v) (test v r) else 0)) := by
      apply mean_congr; intro v
      apply mean_congr; intro r
      by_cases good : saltPairGood v (coordinate m k f i) r
      · rw [ite_eq_left good, ite_eq_left good]
        exact (resolved_mass D shown s distinct v v m k f i r _ post score).symm
      · rw [ite_eq_right good, ite_eq_right good]
    _ = _ := law.symm
    _ = _ := by
      apply mean_congr; intro v
      apply mean_congr; intro r
      by_cases good : saltPairGood v (coordinate m k f i) r
      · rw [ite_eq_left good, ite_eq_left good]
        simpa only [q, test, rekeyView, Function.update_self, reserved] using
          cut_mass D shown factors s distinct v m k f i r post good.1 good.2 score
      · rw [ite_eq_right good, ite_eq_right good]

#print axioms no_read_observable_law
end AspisRR.RoundSalt149
end
