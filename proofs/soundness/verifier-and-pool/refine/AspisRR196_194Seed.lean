import AspisRR196_194Agree

/-! Round 194, item 3 (seed test (A), complete-oracle form only): for every fixed
oracle `H`, campaign `C`, call `m < a` and every budget `Qa` on the number of
adversary-origin entries in the view before call `m`: the mass, over the uniform
finite tape, of the event "an adversary-origin entry of the view before call `m`
is a derivation address of call `m`" is at most `Qa / 2^256`. This composes
`seed_fresh_given_view` (the seed of call `m` is uniform and independent of the
view) with the one-candidate-per-entry count `list_seed_guess`. It is a
statement about the tape average for each fixed complete oracle. It is NOT the
statement about `mass` (the lazily sampled oracle): the tree of the game depends
on the tape, so the tape mean and the lazy oracle mean are not interchanged here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- The addresses of the adversary-origin entries of a view. -/
def advEntries (v : List (Bytes × State) × List VisitTrace.Origin) : List Bytes :=
  ((v.1.zip v.2).filter (fun p => p.2 = VisitTrace.Origin.adversary)).map (fun p => p.1.1)

/-- The bytes of a derivation address that hold the call's seed. -/
def seedSlice (q : Bytes) : Bytes := (q.drop ((Round84.privateTag 6).length + 32)).take 32

theorem deriveN_slice (tape : Nat → State) (a i : Nat) :
    seedSlice (deriveN tape a i) = bytes (tape a) := by
  have e : deriveN tape a i =
      ((Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i)) ++
        (bytes (tape a) ++ (bytes Round168.Fixed.poolBinding ++
          List.replicate (138 - (Round84.privateTag 6).length - 96) 0))) := by
    simp only [deriveN, List.append_assoc]
  have l : (Round84.privateTag 6).length + 32 =
      (Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i)).length := by
    simp only [List.length_append, bytes_length]
  unfold seedSlice
  rw [e, l, List.drop_left]
  rw [List.take_append_of_le_length (by simp [bytes_length])]
  simp [bytes_length]

theorem seedSuffix_of_len (q : Bytes) (h : q.length = 32) :
    AspisRR.Round123.seedSuffix q = q := by
  simp [AspisRR.Round123.seedSuffix, h]

theorem seed_test_A {a : Nat} (H : Bytes → State) {n : Nat} (C : CampN n) (m : Fin a)
    (Qa : Nat)
    (budget : ∀ t : Fin a → State,
      (advEntries (viewN (extTape t) H C m.val)).length ≤ Qa) :
    mean (fun t : Fin a → State =>
      if ∃ q ∈ advEntries (viewN (extTape t) H C m.val),
          ∃ i : Nat, q = deriveN (extTape t) m.val i then (1 : ℚ) else 0) ≤
      (Qa : ℚ) / (2 : ℚ)^256 := by
  let G : (List (Bytes × State) × List VisitTrace.Origin) → State → ℚ :=
    fun v s => if ∃ q ∈ advEntries v, bytes s = seedSlice q then 1 else 0
  have step1 : ∀ t : Fin a → State,
      (if ∃ q ∈ advEntries (viewN (extTape t) H C m.val),
          ∃ i : Nat, q = deriveN (extTape t) m.val i then (1 : ℚ) else 0) ≤
        G (viewN (extTape t) H C m.val) (t m) := by
    intro t
    by_cases h : ∃ q ∈ advEntries (viewN (extTape t) H C m.val),
        ∃ i : Nat, q = deriveN (extTape t) m.val i
    · obtain ⟨q, mem, i, e⟩ := h
      have : ∃ q ∈ advEntries (viewN (extTape t) H C m.val), bytes (t m) = seedSlice q := by
        refine ⟨q, mem, ?_⟩
        rw [e, deriveN_slice, extTape_at]
      simp only [G, if_pos (show ∃ q ∈ advEntries (viewN (extTape t) H C m.val),
        ∃ i : Nat, q = deriveN (extTape t) m.val i from ⟨q, mem, i, e⟩), if_pos this]
      exact le_refl _
    · rw [if_neg h]
      simp only [G]
      split <;> norm_num
  have step3 : ∀ v : List (Bytes × State) × List VisitTrace.Origin,
      mean (fun s : State => G v s) ≤ ((advEntries v).length : ℚ) / (2 : ℚ)^256 := by
    intro v
    have pt : ∀ s : State, G v s ≤
        (if ∃ q' ∈ (advEntries v).map seedSlice,
          bytes s = AspisRR.Round123.seedSuffix q' then (1 : ℚ) else 0) := by
      intro s
      by_cases h : ∃ q ∈ advEntries v, bytes s = seedSlice q
      · obtain ⟨q, mem, e⟩ := h
        have : ∃ q' ∈ (advEntries v).map seedSlice,
            bytes s = AspisRR.Round123.seedSuffix q' := by
          refine ⟨seedSlice q, List.mem_map_of_mem mem, ?_⟩
          rw [seedSuffix_of_len _ (by rw [← e]; exact bytes_length s)]
          exact e
        simp only [G, if_pos (show ∃ q ∈ advEntries v, bytes s = seedSlice q from ⟨q, mem, e⟩),
          if_pos this]
        exact le_refl _
      · simp only [G, if_neg h]
        split <;> norm_num
    calc mean (fun s : State => G v s)
        ≤ mean (fun s : State => if ∃ q' ∈ (advEntries v).map seedSlice,
            bytes s = AspisRR.Round123.seedSuffix q' then (1 : ℚ) else 0) := FS.mean_mono pt
      _ ≤ (((advEntries v).map seedSlice).length : ℚ) / (2 : ℚ)^256 :=
          AspisRR.Round123.list_seed_guess _
      _ = _ := by rw [List.length_map]
  calc _ ≤ mean (fun t : Fin a → State => G (viewN (extTape t) H C m.val) (t m)) :=
        FS.mean_mono step1
    _ = mean (fun t : Fin a → State => mean (fun s : State => G (viewN (extTape t) H C m.val) s)) :=
        seed_fresh_given_view H C m G
    _ ≤ mean (fun _ : Fin a → State => (Qa : ℚ) / (2 : ℚ)^256) := by
        apply FS.mean_mono
        intro t
        refine le_trans (step3 _) ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast budget t
    _ = _ := mean_const _

#print axioms deriveN_slice
#print axioms seed_test_A
end AspisRR.Round196
end
