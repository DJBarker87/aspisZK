import AspisRR153Labels

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

/-- Honest answers here are literally entries of the complete view's honest
log. Shown answers are indexed by the suffix cut and derived from publication. -/
def HonestLabelWindow {I A R O Z : Type} (candidates : I → List A)
    (shown : Option O → Nat → List A) (v : Round146.CompleteView I A R O Z) : Prop :=
  LabelWindow candidates (fun v _ => v.2.1.1.map Prod.snd) (fun v => shown v.2.1.2) v

/-- Exact consumer direction after the named inventory and publication
attachments. Neither attachment is inferred from the visibility predicate. -/
theorem consumer_honest_included {R O Z : Type}
    (v : Round146.CompleteView Bytes State R O Z)
    (reads : List (VisitTrace.Origin × Bytes)) (honest shown : Nat → List State)
    (publication : Option O → Nat → List State)
    (inputs : reads.map Prod.snd = v.2.2.1.map Prod.fst)
    (inventory : ∀ k label, label ∈ honest k → label ∈ v.2.1.1.map Prod.snd)
    (visibility : ∀ k, publication v.2.1.2 k = shown k)
    (event : Round133.HiddenLabelQuery reads honest shown) :
    HonestLabelWindow byteCandidates publication v := by
  obtain ⟨k,i,a,label,read,owned,unseen,window⟩ := consumer_included v reads honest shown inputs event
  exact ⟨k,i,a,label,read,inventory k label owned,by simpa only [visibility] using unseen,window⟩

/-- Consumer visibility is exactly KnownLabel, not coordinate selection,
address determination, slot consumption, or an independence assertion. -/
theorem consumer_visibility (calls : List (VisitTrace.Invocation PVSim.Round23.Provenance.SRun))
    (id : VisitTrace.CommitmentId) (label : State) :
    label ∉ Round132.shownFor calls id ↔ ¬ Round59.KnownLabel calls id label :=
  not_congr (Round132.mem_shownFor calls id label)

/-- W1 is derived from all possible suffix logs on the finite producer space.
All lengths and offsets are retained inside the maximum, including repeats. -/
def W1 {T A : Type} [Fintype T] (logs : T → List (Bytes × A)) : Nat :=
  Finset.univ.sup (fun t => suffixW (logs t))

theorem W1_budget {T A : Type} [Fintype T] (logs : T → List (Bytes × A)) (t : T) :
    ((logs t).flatMap (fun r => byteCandidates r.1)).length ≤ W1 logs :=
  (suffix_budget (logs t)).trans (Finset.le_sup (f := fun t => suffixW (logs t)) (Finset.mem_univ t))

theorem suffixW_read_lengths {A : Type} (log : List (Bytes × A)) (L : Nat)
    (lengths : ∀ r ∈ log, r.1.length ≤ L) : suffixW log ≤ log.length * (L-31) := by
  induction log with
  | nil => simp [suffixW]
  | cons r rs ih =>
    have head := lengths r (by simp)
    have tail := ih (fun r hr => lengths r (by simp [hr]))
    simp only [suffixW,List.map_cons,List.sum_cons,List.length_cons] at *
    nlinarith [Nat.sub_le_sub_right head 31]

theorem W1_read_lengths {T A : Type} [Fintype T]
    (logs : T → List (Bytes × A)) (Q L : Nat)
    (count : ∀ t, (logs t).length ≤ Q)
    (lengths : ∀ t r, r ∈ logs t → r.1.length ≤ L) : W1 logs ≤ Q * (L-31) := by
  apply Finset.sup_le
  intro t _
  exact (suffixW_read_lengths (logs t) L (lengths t)).trans (Nat.mul_le_mul_right _ (count t))

#print axioms consumer_honest_included
#print axioms consumer_visibility
#print axioms W1_budget
#print axioms suffixW_read_lengths
#print axioms W1_read_lengths
end AspisRR.Round153
