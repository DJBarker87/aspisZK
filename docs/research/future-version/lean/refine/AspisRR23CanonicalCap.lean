import AspisRRKSSelectedScan
import AspisRR23SelectedCap

/-! Actual KS ledger gate, using the fixed path Props on the canonical KS
selection. This is a deterministic statement, not a mixed probability bound.
It does not infer a uniform law for programmed entries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired.KSCanonicalCap
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.DecodedFirstReadUnionBound AspisPerStep.WeightedFirstRead
open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.ReadScope
variable {Tape : Type}
attribute [local instance] Classical.propDecidable

/-- The final selection is the KS library scan, not an arbitrary observer. -/
def canonicalFinal (h : History) (parsed : (FinalObserver Tape)) : (FinalObserver Tape) :=
  fun r => { parsed r with selected := selected AspisRows40.FinalStarts.decFinal h.table r.log }

theorem finalTable_eq_applyTrace {I A : Type} [DecidableEq I]
    (t : Table I A) (log : List (I × A)) :
    AspisRR.LazyContext.finalTable t log = applyTrace t log := by
  induction log generalizing t with
  | nil => rfl
  | cons av rest ih =>
    exact ih (put t av.1 av.2)

/-- Selected-cap separation now empties the ACTUAL KS scan on the call log.
The fixed DecoderPathsFixed premise is exposed on canonicalFinal. Its source
instance is still owed; replacing its old selected domain silently is invalid. -/
theorem simulator_scan_empty {O : Type} (iv : State) (Q : Nat)
    (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
    (source : SourcePathsFixed S drawn path)
    (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q r)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (parsed : (FinalObserver Tape))
    (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) (canonicalFinal h parsed))
    (fresh : ∀ root ∈ (parsed ow.1).roots, root ∉ (drawn x h ow.1).roots) :
    scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log = [] := by
  have impossible : ∀ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log, False := by
    intro s member
    obtain ⟨pre,eq,idx,tab,freshAddress,decoded⟩ := scan_spec _ _ _ _ s member
    have idx' : s.index = pre.length := by simpa using idx
    have position : ow.1.log[s.index]? = some (s.address,s.answer) := by
      rw [eq,idx']
      simp
    have chosen : s.index ∈ (canonicalFinal h parsed ow.1).selected := by
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,member,rfl⟩)
    have absent := SelectedCap.no_selected_decode iv Q S drawn path source x h ow
      supported positive H r consistent budget outside complete (canonicalFinal h parsed)
      decoder fresh s.index (s.address,s.answer) chosen position
    have before : AspisRR.LazyContext.finalTable h.table (ow.1.log.take s.index) = s.before := by
      rw [eq,idx', List.take_left,finalTable_eq_applyTrace,← tab]
    rw [before] at absent
    exact decoded absent
  cases hs : scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log with
  | nil => rfl
  | cons s rest => exact False.elim (impossible s (by rw [hs]; exact List.mem_cons_self))

/-- The adversary's actual KS weight has its ordinary capMax charge. -/
theorem adversary_weight_cap (t : Table Bytes State) (log : List (Bytes × State)) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 t log ≤
      (log.length : ℚ) * AspisPerStep.RowStarts.capMax := by
  apply (decoderFirstWeight_le_count_mul _ AspisCharge40.charge40 _
    AspisRowStarts40.charge40_le_capMax t log).trans
  apply mul_le_mul_of_nonneg_right _ AspisPerStep.RowStarts.capMax_nonneg
  exact_mod_cast (AspisR1.DecoderQueryAccounting.starts_le_queries
    AspisRows40.FinalStarts.decFinal t log)

/-- Full KS weight of the S call, at the chronological table, is zero outside
Coll and has its ordinary cap inside Coll. No parallel RR cap ledger remains. -/
theorem simulator_weight_gate {O : Type} (iv : State) (Q : Nat)
    (S : (Simulator Tape)) (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
    (source : SourcePathsFixed S drawn path)
    (x : Public) (h : History) (ow : (JointCall Tape) × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (parsed : (FinalObserver Tape))
    (decoder : DecoderPathsFixed H r.1 h ow.1 (path x h ow.1) (canonicalFinal h parsed))
    (fresh : ∀ root ∈ (parsed ow.1).roots, root ∉ (drawn x h ow.1).roots) :
    decoderFirstWeight AspisRows40.FinalStarts.decFinal AspisCharge40.charge40 h.table ow.1.log ≤
      if BinCombinedMerkleCollision.Coll iv Q r then
        (ow.1.log.length : ℚ) * AspisPerStep.RowStarts.capMax else 0 := by
  by_cases collision : BinCombinedMerkleCollision.Coll iv Q r
  · rw [if_pos collision]
    exact adversary_weight_cap _ _
  · rw [if_neg collision, ← ledger_eq _ _ 0 h.table ow.1.log,
      simulator_scan_empty iv Q S drawn path source x h ow supported positive
        H r consistent budget collision complete parsed decoder fresh]
    exact le_refl _

#check @simulator_scan_empty
#print axioms simulator_scan_empty
#check @adversary_weight_cap
#print axioms adversary_weight_cap
#check @simulator_weight_gate
#print axioms simulator_weight_gate
#print axioms finalTable_eq_applyTrace
end AspisRR.Repaired.KSCanonicalCap
end
