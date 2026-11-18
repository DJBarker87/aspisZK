import AspisRR128HiddenHistoryTransport
import AspisRR125WindowAccounting
import AspisRR80Outside
import Mathlib.Data.List.Infix

/-! Round131: the requested per-read bound fails for the specified byte-window
containment event. Enumeration below is symbolic; no concrete SHA-sized list
is evaluated. Existing events and the source game are not edited. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round131
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- Chronological input event. Inventories are execution data at the read's
cut: honest labels already built, and labels shown by that cut. Containment
means a literal in-bounds 32-byte window, as in Round56.SuppliedLabel. -/
def HiddenLabelQuery (reads : List (VisitTrace.Origin × Bytes))
    (honest shown : Nat → List State) : Prop :=
  ∃ k origin input label, reads[k]? = some (origin,input) ∧
    Round80.NonHonest origin ∧ label ∈ honest k ∧ label ∉ shown k ∧
    Round56.SuppliedLabel input label

/-- One fixed finite input, independent of the hidden draw. No size bound on
arbitrary non-honest query inputs is present in the requested event. -/
def exhaustiveInput : Bytes := (Finset.univ.toList : List State).flatMap bytes

/-- Every possible label is a window of this single input. -/
theorem exhaustive_contains (label : State) :
    Round56.SuppliedLabel exhaustiveInput label := by
  have mem : label ∈ (Finset.univ.toList : List State) := by simp
  have memberWindow := (List.singleton_infix_iff label _).mpr mem
  have expanded := memberWindow.flatMap bytes
  have window : bytes label <:+: exhaustiveInput := by
    simpa only [List.flatMap_singleton,exhaustiveInput] using expanded
  obtain ⟨left,right,eq⟩ := window
  refine ⟨left.length,?_,?_⟩
  · rw [← eq]
    simp only [List.length_append,bytes_length]
    omega
  · rw [← eq]
    simp [List.drop_append,bytes_length]

/-- Exact event on the first adversary read, one already built hidden label,
no publication. Stopping at this read retains the bad-event marker. -/
theorem first_read_hits (label : State) :
    HiddenLabelQuery [(.adversary,exhaustiveInput)]
      (fun _ => [label]) (fun _ => []) := by
  exact ⟨0,.adversary,exhaustiveInput,label,by simp,
    by simp [Round80.NonHonest],by simp,by simp,exhaustive_contains label⟩

/-- Its stopped bad-event mass is one, even for a perfectly uniform hidden
label independent of the attempted read. Q_H=1, Q_S=0, B=1. -/
theorem first_read_mass :
    mean (fun label : State =>
      if HiddenLabelQuery [(.adversary,exhaustiveInput)]
        (fun _ => [label]) (fun _ => []) then (1:ℚ) else 0) = 1 := by
  simp only [if_pos (first_read_hits _)]
  exact mean_const 1

/-- Counterexample to the numerical bound in the brief, on the precise
containment event above. No entropy or coverage assumption is used. -/
theorem requested_bound_false :
    ¬ (mean (fun label : State =>
      if HiddenLabelQuery [(.adversary,exhaustiveInput)]
        (fun _ => [label]) (fun _ => []) then (1:ℚ) else 0)
      ≤ ((1+0:ℚ)*1)/(2:ℚ)^256) := by
  rw [first_read_mass]
  norm_num

/-- Already a 64-byte input suffices: its two aligned windows are guesses. -/
theorem two_window_contains (a b : State) :
    Round56.SuppliedLabel (bytes a ++ bytes b) a ∧
    Round56.SuppliedLabel (bytes a ++ bytes b) b := by
  constructor
  · refine ⟨0,by simp [bytes_length],?_⟩
    simp [bytes_length]
  · refine ⟨32,by simp [bytes_length],?_⟩
    simp [List.drop_append,bytes_length]

/-- Two distinct guesses give at least 2/2^256 per single read. No large
input, dependent query, publication or cached parent is needed. -/
theorem two_window_lower (a b : State) (different : a ≠ b) :
    2/(2:ℚ)^256 ≤ mean (fun label : State =>
      if HiddenLabelQuery [(.adversary,bytes a ++ bytes b)]
        (fun _ => [label]) (fun _ => []) then (1:ℚ) else 0) := by
  have hits (label : State) (guess : label = a ∨ label = b) :
      HiddenLabelQuery [(.adversary,bytes a ++ bytes b)]
        (fun _ => [label]) (fun _ => []) := by
    refine ⟨0,.adversary,bytes a ++ bytes b,label,by simp,
      by simp [Round80.NonHonest],by simp,by simp,?_⟩
    rcases guess with ha | hb
    · rw [ha]; exact (two_window_contains a b).1
    · rw [hb]; exact (two_window_contains a b).2
  have lower := FS.mean_mono (fun label : State =>
    show (if label = a then (1:ℚ) else 0) + (if label = b then 1 else 0) ≤
      (if HiddenLabelQuery [(.adversary,bytes a ++ bytes b)]
        (fun _ => [label]) (fun _ => []) then 1 else 0) from by
      by_cases ha : label = a
      · subst label; simp [different,hits a (Or.inl rfl)]
      · by_cases hb : label = b
        · subst label; simp [ha,hits b (Or.inr rfl)]
        · simp only [if_neg ha,if_neg hb,zero_add]
          split <;> norm_num)
  have card : Fintype.card State = 2^256 := by
    simp [State,AspisV8R19.DuplexFrames.Byte]
  have mass : mean (fun label : State =>
      (if label = a then (1:ℚ) else 0) + (if label = b then 1 else 0)) =
      2/(2:ℚ)^256 := by
    simp [mean,Finset.sum_add_distrib,card]
    <;> ring
  rw [mass] at lower
  exact lower

/-- The requested one-read bound is false already for a 64-byte query. -/
theorem two_window_bound_false (a b : State) (different : a ≠ b) :
    ¬ (mean (fun label : State =>
      if HiddenLabelQuery [(.adversary,bytes a ++ bytes b)]
        (fun _ => [label]) (fun _ => []) then (1:ℚ) else 0)
      ≤ ((1+0:ℚ)*1)/(2:ℚ)^256) := by
  intro bound
  have impossible := le_trans (two_window_lower a b different) bound
  norm_num at impossible

/-- Even the full Round128 transport identity holds for this fixed public
input. Thus independence/transport cannot repair the missing window count.
The prefix stops immediately before the first non-honest read and reports
its attempted input, so there are no parent reads or cache modifications. -/
theorem stopped_prefix_transport (f : Bytes → State → ℚ) :
    mean (fun label : State =>
      lazyMean (.done exhaustiveInput : Program Bytes State Bytes) emptyTable
        (fun r => f r.2 label)) =
    mean (fun _ : State => mean (fun label : State =>
      lazyMean (.done exhaustiveInput : Program Bytes State Bytes) emptyTable
        (fun r => f r.2 label))) := by
  exact HiddenHistoryTransport
    (fun (_ _ : State) (_ _ : Bytes) (_ : State ≃ State) => True)
    (fun _ => .done exhaustiveInput) (fun _ => emptyTable)
    (fun _ _ => .done exhaustiveInput)
    (fun _ _ => .done exhaustiveInput emptyTable emptyTable) f

#print axioms exhaustive_contains
#print axioms first_read_hits
#print axioms first_read_mass
#print axioms requested_bound_false
#print axioms two_window_contains
#print axioms two_window_lower
#print axioms two_window_bound_false
#print axioms stopped_prefix_transport
end AspisRR.Round131
