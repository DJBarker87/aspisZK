import AspisRRSalt149Tables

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

def reserved {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) : Table Bytes State :=
  Round102.install (derivAddress (inventoryData D) s) v emptyTable

def resolvedObservation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (post : Reply → Program Bytes State Input) : Program Bytes State (View Bytes State Observation) :=
  Round179.cachedProgram (reserved D s v) (observationProgram D s m k post)

def exchangedObservation {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State)
    (post : Reply → Program Bytes State Input) : Program Bytes State (View Bytes State Observation) :=
  bind (Round87.capture (payloadPrefix D v m k f)) fun pre =>
    rekey (payloadSwap v m k f i r pre.2)
      (resolvedObservation D s (Function.update v (coordinate m k f i) r) m k post)

/-- Join M1' to the actual adaptive cut, on the observable projection and
its preserved event. Both programs retain every honest and adversary cache hit. -/
theorem observable_cut_join {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (score : State → View Bytes State Input → ℚ) :
    lazyMean (exchangedObservation D s v m k f i r post)
      (reserved D s (Function.update v (coordinate m k f i) r)) (fun z =>
        dataScore D shown s (Function.update v (coordinate m k f i) r) m k f i
          (v (coordinate m k f i)) r score z.2.2) =
    lazyMean (resolvedObservation D s v m k post)
      (reserved D s (Function.update v (coordinate m k f i) r)) (fun z =>
        dataScore D shown s v m k f i r r score z.2.2) := by
  apply Round179.cached_eval_transport
  intro H
  simp only [exchangedObservation, eval_bind, Round87.capture_eval, rekey_output,
    payload_prefix_actual, resolvedObservation, Round179.cached_program_eval]
  change dataScore D shown s (Function.update v (coordinate m k f i) r) m k f i
      (v (coordinate m k f i)) r score
      (eval (RoundSalt147.installed D s (Function.update v (coordinate m k f i) r)
        ((complete (reserved D s (Function.update v (coordinate m k f i) r)) H) ∘
          leafSwap D v m k f i r
            (complete (reserved D s (Function.update v (coordinate m k f i) r)) H)))
        (observationProgram D s m k post)).2 =
    dataScore D shown s v m k f i r r score
      (eval (RoundSalt147.installed D s v
        (complete (reserved D s (Function.update v (coordinate m k f i) r)) H))
        (observationProgram D s m k post)).2
  rw [data_score_actual D shown s distinct, data_score_actual D shown s distinct]
  exact observable_score_swap D shown factors s distinct v m k f i r _ post old fresh score

#print axioms observable_cut_join
end AspisRR.RoundSalt149
end
