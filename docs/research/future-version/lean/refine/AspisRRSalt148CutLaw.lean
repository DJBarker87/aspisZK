import AspisRRSalt148Avoid

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt148
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt2 AspisRR.RoundSalt8 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145
open AspisRR.RoundSalt146 AspisRR.RoundSalt147
attribute [local instance] Classical.propDecidable

def payloadSwap {n : Nat} (v : Values n) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (r : State) (pay : Nat → Bytes) : Bytes ≃ Bytes :=
  Equiv.swap (familyLeaf f pay (saltsAt v m k f) i.val).address
    (familyLeaf f pay (Function.update (saltsAt v m k f) i r) i.val).address

/-- The swap selected by the actual prefix fixes its accumulated cache.
The initial installed vector may be arbitrary; no oracle value is assumed fresh. -/
theorem payload_prefix_cache_fixed {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v w : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (H : Bytes → State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r)) :
    let t := Round102.install (derivAddress (inventoryData D) s) w emptyTable
    let pre := eval (complete t H) (payloadPrefix D v m k f)
    fixesCache (payloadSwap v m k f i r pre.2) (Round167.cacheWrites pre.1 t) := by
  dsimp only
  apply cache_writes_fixed
  · apply installed_table_fixed
    intro j
    exact Equiv.swap_apply_of_ne_of_ne
      (Ne.symm (RoundSalt128.leaf_ne_derivAddress (inventoryData D) s j _))
      (Ne.symm (RoundSalt128.leaf_ne_derivAddress (inventoryData D) s j _))
  · intro av mem
    have sep := payload_prefix_avoids D v m k f i r _ old fresh
      (eval (complete (Round102.install (derivAddress (inventoryData D) s) w emptyTable) H)
        (payloadPrefix D v m k f)).2 av mem
    exact Equiv.swap_apply_of_ne_of_ne sep.1 sep.2

/-- Exact stopped-prefix law for the actual three-family payload cut.
The adaptive leaf swap is now selected from the real prefix, and its cache
condition is discharged. The suffix and complete suffix score are arbitrary. -/
theorem payload_prefix_rekey_law {Private O : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v w : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (suffix : View Bytes State (Nat → Bytes) → Program Bytes State O)
    (score : View Bytes State (Nat → Bytes) → View Bytes State O → ℚ) :
    let t := Round102.install (derivAddress (inventoryData D) s) w emptyTable
    lazyMean (payloadPrefix D v m k f) t (fun pre =>
      let e := payloadSwap v m k f i r pre.2
      lazyMean (rekey e (suffix pre)) (Round167.cacheWrites pre.1 t)
        (fun z => score pre (rekeyView e.symm z))) =
    lazyMean (payloadPrefix D v m k f) t (fun pre =>
      lazyMean (suffix pre) (Round167.cacheWrites pre.1 t) (score pre)) := by
  dsimp only
  let t := Round102.install (derivAddress (inventoryData D) s) w emptyTable
  let pp := payloadPrefix D v m k f
  let choose := fun pre : View Bytes State (Nat → Bytes) => payloadSwap v m k f i r pre.2
  let left := fun pre : View Bytes State (Nat → Bytes) =>
    lazyMean (rekey (choose pre) (suffix pre)) (Round167.cacheWrites pre.1 t)
      (fun z => score pre (rekeyView (choose pre).symm z))
  let right := fun pre : View Bytes State (Nat → Bytes) =>
    lazyMean (suffix pre) (Round167.cacheWrites pre.1 t) (score pre)
  let good := fun pre : View Bytes State (Nat → Bytes) =>
    fixesCache (choose pre) (Round167.cacheWrites pre.1 t)
  have guard (H : Bytes → State) : good (eval (complete t H) pp) :=
    payload_prefix_cache_fixed D s v w m k f i r H old fresh
  have addGuard (test : View Bytes State (Nat → Bytes) → ℚ) :
      lazyMean pp t test = lazyMean pp t (fun pre => if good pre then test pre else 0) := by
    apply Round179.cached_eval_transport
    intro H
    rw [ite_eq_left (guard H)]
  calc
    _ = lazyMean pp t (fun pre => if good pre then left pre else 0) := addGuard left
    _ = lazyMean pp t (fun pre => if good pre then right pre else 0) :=
      stopped_rekey_law pp suffix choose t score
    _ = _ := (addGuard right).symm

#print axioms payload_prefix_cache_fixed
#print axioms payload_prefix_rekey_law
end AspisRR.RoundSalt148
end
