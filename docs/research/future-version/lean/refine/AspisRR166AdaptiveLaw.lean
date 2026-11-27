import AspisRR164Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round166
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable

variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Two successive installations retain the first stage. The second address
map may depend on the entire first answer vector. Bad first vectors use the
original first-stage experiment, rather than overwriting repeated cells. -/
theorem adaptive_presampling (N B : Nat) (first : Fin N → I)
    (second : (Fin N → A) → Fin B → I) (good : (Fin N → A) → Prop)
    (firstDistinct : Function.Injective first)
    (secondDistinct : ∀ s, good s → Function.Injective (second s))
    (separate : ∀ s, good s → ∀ i j, first i ≠ second s j)
    (p : Program I A O) (t : Table I A)
    (firstFresh : ∀ i, t (first i) = none)
    (secondFresh : ∀ s, good s → ∀ j, t (second s j) = none)
    (score : View I A O → ℚ) :
    lazyMean p t score = mean (fun s : Fin N → A =>
      if good s then mean (fun labels : Fin B → A =>
        lazyMean p (Round102.install (second s) labels (Round102.install first s t)) score)
      else lazyMean p (Round102.install first s t) score) := by
  rw [Round102.presample_distinct first firstDistinct p t firstFresh score]
  apply mean_congr
  intro s
  by_cases hg : good s
  · rw [if_pos hg]
    apply Round102.presample_distinct (second s) (secondDistinct s hg)
    intro j
    rw [Round102.install_outside first s t (second s j) (fun i => separate s hg i j)]
    exact secondFresh s hg j
  · rw [if_neg hg]

/-- Equality of complete END observation laws, with adaptive leaf addresses.
No publication-independence conclusion is part of this equality. -/
theorem adaptive_event_log_law
    (T : VisitTrace.Trace PVSim.Round23.Provenance.SRun (AspisRR.Outcome × Bool))
    (N B : Nat) (derive : Fin N → AspisV8R19.DuplexFrames.Bytes)
    (leaf : (Fin N → State) → Fin B → AspisV8R19.DuplexFrames.Bytes)
    (good : (Fin N → State) → Prop)
    (deriveDistinct : Function.Injective derive)
    (leafDistinct : ∀ s, good s → Function.Injective (leaf s))
    (separate : ∀ s, good s → ∀ i j, derive i ≠ leaf s j)
    (E : Round56.Observation → Prop) :
    Round154.mass T E = mean (fun salt : Fin N → State =>
      if good salt then mean (fun labels : Fin B → State =>
        lazyMean (Round104.materialize T)
          (Round102.install (leaf salt) labels (Round102.install derive salt emptyTable))
          (fun r => if E r.2 then (1:ℚ) else 0))
      else lazyMean (Round104.materialize T) (Round102.install derive salt emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0)) := by
  exact adaptive_presampling N B derive leaf good deriveDistinct leafDistinct separate
    (Round104.materialize T) emptyTable (fun _ => rfl) (fun _ _ _ => rfl) _

/-- Both installed vectors have their intended values; in particular the
adaptive second installation never changes a derivation answer. -/
theorem staged_answers (N B : Nat) (first : Fin N → I) (second : Fin B → I)
    (fd : Function.Injective first) (sd : Function.Injective second)
    (separate : ∀ i j, first i ≠ second j)
    (s : Fin N → A) (labels : Fin B → A) (t : Table I A) (H : I → A) :
    (∀ i, complete (Round102.install second labels (Round102.install first s t)) H
      (first i) = s i) ∧
    (∀ j, complete (Round102.install second labels (Round102.install first s t)) H
      (second j) = labels j) := by
  constructor
  · intro i
    apply complete_cached
    rw [Round102.install_outside second labels _ (first i) (fun j => (separate i j).symm)]
    exact Round102.install_at first fd s t i
  · intro j
    exact complete_cached _ H _ _ (Round102.install_at second sd labels _ j)

#print axioms adaptive_presampling
#print axioms adaptive_event_log_law
#print axioms staged_answers
end AspisRR.Round166
end
