import AspisRR124LabelWindowDiagnostic

/-! Exact parser/window accounting and a fixed-submission mass kernel.
These results do not assert independence of adaptively submitted bytes from
historical labels, or a bound for the semantic MissingLabelSHA2 event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round125
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment FS FS2 AspisR1
attribute [local instance] Classical.propDecidable

def windows (stored : Bytes) : List Bytes :=
  (List.range (stored.length - 31)).map (fun i => (stored.drop i).take 32)

theorem windows_length (stored : Bytes) :
    (windows stored).length = stored.length - 31 := by
  simp [windows]

theorem window_width (stored q : Bytes) (mem : q ∈ windows stored) : q.length = 32 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have bound := List.mem_range.mp hi
  simp only [List.length_take,List.length_drop]
  apply Nat.min_eq_left
  omega

theorem supplied_iff (stored : Bytes) (label : State) :
    Round56.SuppliedLabel stored label ↔ bytes label ∈ windows stored := by
  constructor
  · rintro ⟨offset,bound,eq⟩
    exact List.mem_map.mpr ⟨offset,List.mem_range.mpr (by omega),eq⟩
  · intro mem
    obtain ⟨offset,bound,eq⟩ := List.mem_map.mp mem
    refine ⟨offset,?_,eq⟩
    have := List.mem_range.mp bound
    omega

/-- The model parser accepts exactly 55815 bytes: hence exactly 55784
possible offsets for an in-bounds 32-byte window (and at most L=55815). -/
theorem parsed_windows (stored : Bytes) (p : AspisR1.OraclePortCompactDraft.Parsed)
    (parsed : AspisOneTx.parseSummed stored = some p) :
    stored.length = 55815 ∧ (windows stored).length = 55784 ∧
      (windows stored).length ≤ 55815 := by
  have wire := (AspisOneTx.parseSummed_header stored p parsed).2
  have len := AspisOneTx.parsedSummed_length stored p parsed
  rw [wire] at len
  exact ⟨len,by rw [windows_length,len],by rw [windows_length,len]; omega⟩

theorem candidate_windows (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (p : AspisR1.OraclePortCompactDraft.Parsed) (q : Fin 22 → Fin 262144)
    (kind k : Nat) (v : AspisRR.VisitTrace.Invocation PVSim.Round23.Provenance.SRun)
    (candidate : Round56.Candidate D z p q kind k v) :
    (windows z.2.1.1.forgery.stored).length ≤ 55815 :=
  (parsed_windows _ p candidate.1).2.2

/-- Pure counting, including duplicate stored proofs and overlapping windows. -/
theorem campaign_windows (proofs : List Bytes)
    (parsed : ∀ stored ∈ proofs, ∃ p, AspisOneTx.parseSummed stored = some p) :
    (proofs.flatMap windows).length ≤ proofs.length * 55815 := by
  induction proofs with
  | nil => simp
  | cons stored rest ih =>
    obtain ⟨p,hp⟩ := parsed stored (by simp)
    have head := (parsed_windows stored p hp).2.2
    have tail := ih (fun s hs => parsed s (by simp [hs]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

/-- Fixed submitted bytes, independent of the explicit product-uniform label
vector. This is a kernel, not an adaptive semantic-event theorem. -/
theorem fixed_submissions (B k : Nat) (proofs : List Bytes)
    (count : proofs.length ≤ k)
    (parsed : ∀ stored ∈ proofs, ∃ p, AspisOneTx.parseSummed stored = some p) :
    mean (fun labels : Fin B → State =>
      if ∃ i stored, stored ∈ proofs ∧ Round56.SuppliedLabel stored (labels i)
      then (1:ℚ) else 0) ≤ (k:ℚ)*55815*B/(2:ℚ)^256 := by
  let qs := proofs.flatMap windows
  have equivalence : ∀ labels : Fin B → State,
      (∃ i stored, stored ∈ proofs ∧ Round56.SuppliedLabel stored (labels i)) ↔
      (∃ i q, q ∈ qs ∧ bytes (labels i) = Round123.seedSuffix q) := by
    intro labels
    constructor
    · rintro ⟨i,stored,hs,hit⟩
      have mem := (supplied_iff stored (labels i)).mp hit
      refine ⟨i,bytes (labels i),List.mem_flatMap.mpr ⟨stored,hs,mem⟩,?_⟩
      simp [Round123.seedSuffix,bytes_length]
    · rintro ⟨i,q,hq,eq⟩
      obtain ⟨stored,hs,hw⟩ := List.mem_flatMap.mp hq
      have len := window_width stored q hw
      have suffix : Round123.seedSuffix q = q := by simp [Round123.seedSuffix,len]
      rw [suffix] at eq
      refine ⟨i,stored,hs,(supplied_iff stored (labels i)).mpr ?_⟩
      rw [eq]
      exact hw
  have bound := Round123.campaign_seed_guess (a := B) qs
  have same : mean (fun labels : Fin B → State =>
      if ∃ i stored, stored ∈ proofs ∧ Round56.SuppliedLabel stored (labels i)
      then (1:ℚ) else 0) =
      mean (fun labels : Fin B → State =>
      if ∃ i q, q ∈ qs ∧ bytes (labels i) = Round123.seedSuffix q then (1:ℚ) else 0) := by
    apply mean_congr
    intro labels
    by_cases h : ∃ i stored, stored ∈ proofs ∧ Round56.SuppliedLabel stored (labels i)
    · simp only [if_pos h,if_pos ((equivalence labels).mp h)]
    · simp only [if_neg h,if_neg (fun hit => h ((equivalence labels).mpr hit))]
  rw [same]
  apply le_trans bound
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have size : qs.length ≤ k*55815 :=
    le_trans (campaign_windows proofs parsed) (Nat.mul_le_mul_right _ count)
  exact_mod_cast size

/-- Marginal uniformity alone cannot bound a window selected as a function
of the label. This exact MissingAt-body witness has mass one. It is NOT a
Candidate/Instance-bound or source-game counterexample. -/
theorem label_dependent_body (o : AspisRR.Outcome) (x : AspisRR.Public)
    (base : PVSim.Round23.Leaf) (salt : State) :
    mean (fun label : State =>
      if Round124.LabelWindowBody o x base label salt label then (1:ℚ) else 0) = 1 := by
  have all : ∀ label : State, Round124.LabelWindowBody o x base label salt label :=
    fun label => Round124.guessed_label_body o x base label salt
  simp only [if_pos (all _),mean_const]

#print axioms windows_length
#print axioms window_width
#print axioms supplied_iff
#print axioms parsed_windows
#print axioms candidate_windows
#print axioms campaign_windows
#print axioms fixed_submissions
#print axioms label_dependent_body
end AspisRR.Round125
end
