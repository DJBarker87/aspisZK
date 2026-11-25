import AspisRRSalt148CutLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt148
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundSalt2 AspisRR.RoundSalt17 AspisRR.RoundSalt144
open AspisRR.RoundSalt145 AspisRR.RoundSalt147

/-- An unobserved oracle prefix only fills the cache. Its reads, repeats and
adaptive branches do not change the law of a later complete observation. -/
theorem invisible_prefix_law {X O : Type} (preProg : Program Bytes State X)
    (q : Program Bytes State O) (t : Table Bytes State) (score : View Bytes State O → ℚ) :
    lazyMean preProg t (fun pre =>
      lazyMean q (Round167.cacheWrites pre.1 t) score) = lazyMean q t score := by
  let joined := bind (Round87.capture preProg) (fun _ => Round87.capture q)
  have join := Round180.captured_bind preProg (fun _ => Round87.capture q) t score
  simp only [Round201.lazy_capture] at join
  calc
    _ = lazyMean joined t (fun z => score z.2) := join.symm
    _ = _ := by
      apply Round179.cached_eval_transport
      intro H
      simp only [joined, eval_bind, Round87.capture_eval]

/-- Integrating the actual payload selector is an exact law for every complete
suffix score. No cache guard remains, and no prefix is shown to the suffix. -/
theorem actual_payload_adaptive_law {Private O : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v w : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (q : Program Bytes State O) (score : View Bytes State O → ℚ) :
    let t := Round102.install (derivAddress (inventoryData D) s) w emptyTable
    lazyMean (payloadPrefix D v m k f) t (fun pre =>
      let e := payloadSwap v m k f i r pre.2
      lazyMean (rekey e q) (Round167.cacheWrites pre.1 t)
        (fun z => score (rekeyView e.symm z))) = lazyMean q t score := by
  dsimp only
  exact (payload_prefix_rekey_law D s v w m k f i r old fresh
    (fun _ => q) (fun _ => score)).trans
      (invisible_prefix_law (payloadPrefix D v m k f) q _ score)

#print axioms invisible_prefix_law
#print axioms actual_payload_adaptive_law
end AspisRR.RoundSalt148
end
