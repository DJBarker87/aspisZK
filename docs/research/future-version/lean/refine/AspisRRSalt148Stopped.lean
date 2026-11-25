import AspisRRSalt144Worlds
import AspisRR201Run

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt148
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RoundSalt144
attribute [local instance] Classical.propDecidable

/-- This is an event on the stopped cache, not a constraint on the suffix. -/
def fixesCache (e : Bytes ≃ Bytes) (t : Table Bytes State) : Prop :=
  t ∘ e.symm = t

/-- Actual prefix writes are fixed when their keys and the initial table are fixed. -/
theorem cache_writes_fixed (e : Bytes ≃ Bytes) (t : Table Bytes State)
    (log : List (Bytes × State)) (base : fixesCache e t)
    (keys : ∀ av ∈ log, e av.1 = av.1) :
    fixesCache e (Round167.cacheWrites log t) := by
  induction log generalizing t with
  | nil => exact base
  | cons av log ih =>
    change fixesCache e (Round167.cacheWrites log (put t av.1 av.2))
    apply ih
    · unfold fixesCache
      have hk := keys av (by simp)
      have hp := put_rekey e t av.1 av.2
      rw [show t ∘ e.symm = t from base, hk] at hp
      exact hp.symm
    · intro b hb
      exact keys b (by simp [hb])

/-- The permutation may be chosen from the complete stopped prefix.
The cache-fixing guard is retained on both sides, with no normalization.
All suffix branches and all scores are arbitrary. -/
theorem stopped_rekey_law {X O : Type} (preProg : Program Bytes State X)
    (suffix : View Bytes State X → Program Bytes State O)
    (choose : View Bytes State X → Bytes ≃ Bytes) (t : Table Bytes State)
    (score : View Bytes State X → View Bytes State O → ℚ) :
    lazyMean preProg t (fun pre =>
      let u := Round167.cacheWrites pre.1 t
      if fixesCache (choose pre) u then
        lazyMean (rekey (choose pre) (suffix pre)) u
          (fun z => score pre (rekeyView (choose pre).symm z))
      else 0) =
    lazyMean preProg t (fun pre =>
      let u := Round167.cacheWrites pre.1 t
      if fixesCache (choose pre) u then lazyMean (suffix pre) u (score pre) else 0) := by
  apply congrArg (lazyMean preProg t)
  funext pre
  dsimp only
  by_cases h : fixesCache (choose pre) (Round167.cacheWrites pre.1 t)
  · rw [ite_eq_left h, ite_eq_left h]
    have law := lazy_rekey_back (choose pre) (suffix pre)
      (Round167.cacheWrites pre.1 t) (score pre)
    rw [show (Round167.cacheWrites pre.1 t) ∘ (choose pre).symm =
      Round167.cacheWrites pre.1 t from h] at law
    exact law
  · rw [ite_eq_right h, ite_eq_right h]

/-- A concrete address swap needs no guard on the adversary's allowed reads.
Only the cache already accumulated before choosing the swap is tested. -/
theorem stopped_leaf_swap_law {X O : Type} (preProg : Program Bytes State X)
    (suffix : View Bytes State X → Program Bytes State O)
    (a b : View Bytes State X → AspisRR.Repaired.Leaf)
    (t : Table Bytes State)
    (score : View Bytes State X → View Bytes State O → ℚ) :
    lazyMean preProg t (fun pre =>
      let e := Equiv.swap (a pre).address (b pre).address
      let u := Round167.cacheWrites pre.1 t
      if fixesCache e u then
        lazyMean (rekey e (suffix pre)) u (fun z => score pre (rekeyView e.symm z))
      else 0) =
    lazyMean preProg t (fun pre =>
      let e := Equiv.swap (a pre).address (b pre).address
      let u := Round167.cacheWrites pre.1 t
      if fixesCache e u then lazyMean (suffix pre) u (score pre) else 0) :=
  stopped_rekey_law preProg suffix (fun pre => Equiv.swap (a pre).address (b pre).address) t score

#print axioms cache_writes_fixed
#print axioms stopped_rekey_law
#print axioms stopped_leaf_swap_law
end AspisRR.RoundSalt148
end
