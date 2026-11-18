import AspisRR153Event
import AspisRR151Constant
import AspisRR133WindowBudget

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round153
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round151
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

/-- Any suffix origin is eligible. Inventories and visibility remain cut-indexed
execution data; the complete view retains the honest log and publication. -/
def LabelWindow {I A R O Z : Type} (candidates : I → List A)
    (honest shown : Round146.CompleteView I A R O Z → Nat → List A)
    (v : Round146.CompleteView I A R O Z) : Prop :=
  ∃ k i a label, v.2.2.1[k]? = some (i,a) ∧
    label ∈ honest v k ∧ label ∉ shown v k ∧ label ∈ candidates i

/-- Every eligible unshown honest answer must be an actually selected answer
coordinate, not merely an address derived from a selected salt. -/
theorem label_cover {I A K R O Z J₁ J₂ : Type}
    (candidates : I → List A)
    (honest shown : Round146.CompleteView I A R O Z → Nat → List A)
    (v : Round146.CompleteView I A R O Z)
    (u : (j : J₁ ⊕ J₂) → Alphabet A K J₁ J₂ j) (selected : Finset (J₁ ⊕ J₂))
    (ownership : ∀ k label, label ∈ honest v k → label ∉ shown v k →
      ∃ j : J₁, Sum.inl j ∈ selected ∧ u (.inl j) = label)
    (event : LabelWindow candidates honest shown v) :
    ∃ i a, (i,a) ∈ v.2.2.1 ∧ ∃ j ∈ selected,
      u j ∈ Round151.kindWindows candidates (fun _ => []) j i := by
  obtain ⟨k,i,a,label,read,owned,unseen,window⟩ := event
  obtain ⟨j,hj,eq⟩ := ownership k label owned unseen
  exact ⟨i,a,List.mem_of_getElem? read,.inl j,hj,by simpa [Round151.kindWindows,eq] using window⟩

/-- Partial inverse used only symbolically; no enumeration of the label space. -/
def decodeWindow (q : Bytes) : Option State :=
  if h : ∃ label : State, bytes label = q then some (Classical.choose h) else none

def byteCandidates (input : Bytes) : List State :=
  (Round125.windows input).filterMap decodeWindow

theorem decode_bytes (label : State) : decodeWindow (bytes label) = some label := by
  unfold decodeWindow
  have h : ∃ l : State, bytes l = bytes label := ⟨label,rfl⟩
  rw [dif_pos h]
  exact congrArg some (ReadScope.bytes_injective (Classical.choose_spec h))

theorem byteCandidates_iff (input : Bytes) (label : State) :
    label ∈ byteCandidates input ↔ Round56.SuppliedLabel input label := by
  rw [Round125.supplied_iff]
  constructor
  · intro h
    obtain ⟨q,hq,hd⟩ := List.mem_filterMap.mp h
    unfold decodeWindow at hd
    split at hd
    next h =>
      have eq : Classical.choose h = label := Option.some.inj hd
      have bytesEq : bytes label = q := by simpa only [eq] using Classical.choose_spec h
      rwa [bytesEq]
    next h => simp at hd
  · intro h
    exact List.mem_filterMap.mpr ⟨bytes label,h,decode_bytes label⟩

/-- Consumer-to-producer direction; origins are retained in the read data,
and verifier-origin reads are included without any restriction. This is a
pointwise event transport, independent of finite-oracle sampling. -/
theorem consumer_included {R O Z : Type}
    (v : Round146.CompleteView Bytes State R O Z)
    (reads : List (VisitTrace.Origin × Bytes)) (honest shown : Nat → List State)
    (inputs : reads.map Prod.snd = v.2.2.1.map Prod.fst)
    (event : Round133.HiddenLabelQuery reads honest shown) :
    LabelWindow byteCandidates (fun _ => honest) (fun _ => shown) v := by
  obtain ⟨k,o,input,label,read,_,owned,unseen,window⟩ := event
  have atInput : (v.2.2.1.map Prod.fst)[k]? = some input := by
    rw [← inputs]
    simp only [List.getElem?_map,read,Option.map_some]
  cases ha : v.2.2.1[k]? with
  | none => simp [List.getElem?_map,ha] at atInput
  | some ia =>
    have eq : ia.1 = input := by simpa [List.getElem?_map,ha] using atInput
    exact ⟨k,ia.1,ia.2,label,ha,owned,unseen,(byteCandidates_iff _ _).mpr (eq.symm ▸ window)⟩

/-- A label shown at its cut cannot be charged at that cut. -/
theorem shown_excluded {I A R O Z : Type} (candidates : I → List A)
    (honest shown : Round146.CompleteView I A R O Z → Nat → List A)
    (v : Round146.CompleteView I A R O Z)
    (allShown : ∀ k label, label ∈ honest v k → label ∈ shown v k) :
    ¬ LabelWindow candidates honest shown v := by
  rintro ⟨k,i,a,label,_,owned,unseen,_⟩
  exact unseen (allShown k label owned)

/-- All issued suffix inputs count, with every overlapping offset and every
repeated read. The expression is determined by the read count and lengths. -/
def suffixW {A : Type} (log : List (Bytes × A)) : Nat :=
  (log.map (fun r => r.1.length - 31)).sum

theorem suffix_budget {A : Type} (log : List (Bytes × A)) :
    (log.flatMap (fun r => byteCandidates r.1)).length ≤ suffixW log := by
  induction log with
  | nil => simp [suffixW]
  | cons r rs ih =>
    have head : (byteCandidates r.1).length ≤ r.1.length - 31 := by
      exact (List.length_filterMap_le _ _).trans (Round125.windows_length _).le
    simp only [List.flatMap_cons,List.length_append,suffixW,List.map_cons,List.sum_cons] at *
    omega

theorem suffixW_offsets {A : Type} (log : List (Bytes × A)) :
    suffixW log = (log.flatMap (fun r => Round125.windows r.1)).length := by
  induction log with
  | nil => simp [suffixW]
  | cons r rs ih => simp [suffixW,List.flatMap_cons,Round125.windows_length] at ih ⊢

/-- For an all-eligible suffix this is exactly round133's W. In particular
verifier reads cannot be omitted from this identity. -/
theorem suffixW_consumer {A : Type} (log : List (Bytes × A))
    (origin : VisitTrace.Origin) (eligible : Round133.QueryOrigin origin) :
    suffixW log = Round133.W (log.map (fun r => (origin,r.1))) := by
  simp [suffixW,Round133.W,List.filter_map,eligible,List.map_map,Function.comp_def]

/-- Explicit work comparison, reusing the model verifier's established cost. -/
theorem consumer_budget (reads : List (VisitTrace.Origin × Bytes)) (C_H k : Nat)
    (paid : Round132.C_H reads ≤ C_H)
    (verifier : Round133.verifierCompressions reads ≤ k * Round133.C_V) :
    Round133.W reads ≤ 64 * (C_H + k * 2276439) := by
  simpa only [Round133.C_V_value] using Round133.window_budget reads C_H k paid verifier

#print axioms label_cover
#print axioms decode_bytes
#print axioms byteCandidates_iff
#print axioms consumer_included
#print axioms shown_excluded
#print axioms suffix_budget
#print axioms suffixW_offsets
#print axioms suffixW_consumer
#print axioms consumer_budget
end AspisRR.Round153
