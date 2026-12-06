import AspisRR226Passes

/-! Round 227, item 2 (part): the corrected decoder lemma in its combinatorial form, and its
instance on the log of `genNK`.

An entry of a log is CHARGED when its address has not occurred earlier in the log (it is the first
read of that address); its charge is `w e`, which may depend on the entry and on the origin
carried with it.  `fscore seen L` is the total charge of `L` when the addresses in `seen` were
read before.

* `fscore_append`: the charge of a concatenation is the charge of the first part plus the charge of
  the second part with the first part's addresses already seen.
* `fscore_zero_of_seen`: an entry whose address was seen before is charged nothing, so a later pass
  that reads only addresses an earlier pass read costs nothing (`fscore_append_seen`).
* `fcount_le_one`: an address is charged at most once in any log.
* `fscore_anti`: for a nonnegative charge, more seen addresses never raise the charge.
* `fscore_join_le`: the charge of a campaign log made of segments is at most the sum of the charges
  of the segments, each taken with nothing seen before it.  Together with `fcount_le_one` this is
  the corrected form of the decoder lemma: a start first read by pass `j` is charged at pass `j`
  and nowhere else.
* `twice_charge`: on the campaign `twice inp` of round 226 (the same input submitted twice), the
  charge of the `genNK` log with its origins is the charge of one verifier pass.

This is a statement about first-occurrence charging of an arbitrary log with an arbitrary charge
function.  It is NOT the origin-weighted FreshKS score of `genNK`, the entry classification, or the
first-read argument of rounds 223 and 224 for `genNK`; those are not proved here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round227
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4

section Generic
variable {A E : Type} [DecidableEq A]

/-- Total first-read charge of `L`, with the addresses in `seen` already read. -/
def fscore (addr : E → A) (w : E → ℚ) : List A → List E → ℚ
  | _, [] => 0
  | seen, e :: es => (if addr e ∈ seen then 0 else w e) + fscore addr w (addr e :: seen) es

/-- How many times address `a` is charged. -/
def fcount (addr : E → A) (a : A) : List A → List E → Nat
  | _, [] => 0
  | seen, e :: es =>
      (if addr e = a ∧ addr e ∉ seen then 1 else 0) + fcount addr a (addr e :: seen) es

theorem fscore_append (addr : E → A) (w : E → ℚ) (L1 L2 : List E) :
    ∀ seen : List A, fscore addr w seen (L1 ++ L2) =
      fscore addr w seen L1 + fscore addr w (L1.reverse.map addr ++ seen) L2 := by
  induction L1 with
  | nil => intro seen; simp [fscore]
  | cons e es ih =>
    intro seen
    simp only [List.cons_append, fscore, ih, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.append_assoc, List.nil_append]
    ring

theorem fscore_congr (addr : E → A) (w : E → ℚ) (L : List E) :
    ∀ s s' : List A, (∀ a, a ∈ s ↔ a ∈ s') → fscore addr w s L = fscore addr w s' L := by
  induction L with
  | nil => intro s s' _; simp [fscore]
  | cons e es ih =>
    intro s s' h
    simp only [fscore]
    have h1 : addr e ∈ s ↔ addr e ∈ s' := h _
    rw [ih (addr e :: s) (addr e :: s') (by intro a; simp [h a])]
    by_cases hm : addr e ∈ s
    · rw [if_pos hm, if_pos (h1.1 hm)]
    · rw [if_neg hm, if_neg (fun h' => hm (h1.2 h'))]

theorem fscore_zero_of_seen (addr : E → A) (w : E → ℚ) (L : List E) :
    ∀ s : List A, (∀ e ∈ L, addr e ∈ s) → fscore addr w s L = 0 := by
  induction L with
  | nil => intro s _; simp [fscore]
  | cons e es ih =>
    intro s h
    simp only [fscore]
    rw [if_pos (h e (by simp)), ih (addr e :: s) (by
      intro e' he'; exact List.mem_cons_of_mem _ (h e' (List.mem_cons_of_mem _ he')))]
    simp

/-- A second part whose addresses were all read by the first part is charged nothing. -/
theorem fscore_append_seen (addr : E → A) (w : E → ℚ) (L1 L2 : List E) (s : List A)
    (h : ∀ e ∈ L2, addr e ∈ L1.map addr) :
    fscore addr w s (L1 ++ L2) = fscore addr w s L1 := by
  rw [fscore_append, fscore_zero_of_seen addr w L2 _ (by
    intro e he
    have := h e he
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at this ⊢
    exact Or.inl this), add_zero]

theorem fscore_nonneg (addr : E → A) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e) (L : List E) :
    ∀ s : List A, 0 ≤ fscore addr w s L := by
  induction L with
  | nil => intro s; simp [fscore]
  | cons e es ih =>
    intro s
    simp only [fscore]
    have := ih (addr e :: s)
    have := hw e
    split <;> linarith

/-- More seen addresses never raise the charge. -/
theorem fscore_anti (addr : E → A) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e) (L : List E) :
    ∀ s s' : List A, (∀ a, a ∈ s → a ∈ s') → fscore addr w s' L ≤ fscore addr w s L := by
  induction L with
  | nil => intro s s' _; simp [fscore]
  | cons e es ih =>
    intro s s' h
    simp only [fscore]
    have h1 := ih (addr e :: s) (addr e :: s') (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h a ha))
    have h2 := hw e
    by_cases hm : addr e ∈ s
    · rw [if_pos hm, if_pos (h _ hm)]; linarith
    · rw [if_neg hm]
      split <;> linarith

theorem fcount_zero_of_seen (addr : E → A) (a : A) (L : List E) :
    ∀ s : List A, a ∈ s → fcount addr a s L = 0 := by
  induction L with
  | nil => intro s _; simp [fcount]
  | cons e es ih =>
    intro s h
    simp only [fcount]
    rw [if_neg (fun h' => h'.2 (h'.1 ▸ h)), ih (addr e :: s) (List.mem_cons_of_mem _ h)]

/-- An address is charged at most once in any log, whatever was seen before. -/
theorem fcount_le_one (addr : E → A) (a : A) (L : List E) :
    ∀ s : List A, fcount addr a s L ≤ 1 := by
  induction L with
  | nil => intro s; simp [fcount]
  | cons e es ih =>
    intro s
    simp only [fcount]
    by_cases hc : addr e = a ∧ addr e ∉ s
    · rw [if_pos hc, fcount_zero_of_seen addr a es (addr e :: s) (hc.1 ▸ List.mem_cons_self)]
    · rw [if_neg hc]; simpa using ih (addr e :: s)

/-- The charge of a log made of segments is at most the sum of the segments' own charges. -/
theorem fscore_join_le (addr : E → A) (w : E → ℚ) (hw : ∀ e, 0 ≤ w e) (segs : List (List E)) :
    ∀ s : List A, fscore addr w s segs.flatten ≤ (segs.map (fscore addr w [])).sum := by
  induction segs with
  | nil => intro s; simp [fscore]
  | cons S R ih =>
    intro s
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    rw [fscore_append]
    have h1 := fscore_anti addr w hw S [] s (by simp)
    have h2 := fscore_anti addr w hw R.flatten [] (S.reverse.map addr ++ s) (by simp)
    have h3 := ih []
    have h4 := ih (S.reverse.map addr ++ s)
    linarith [fscore_anti addr w hw R.flatten [] (S.reverse.map addr ++ s) (by simp)]

end Generic

/-! ### The campaign `twice inp` of round 226 -/

/-- The first-read charge of a run's log, with the origins carried alongside. -/
def campCharge (w : (Bytes × State) × VisitTrace.Origin → ℚ)
    (r : List (Bytes × State) × List VisitTrace.Origin) : ℚ :=
  fscore (fun e : (Bytes × State) × VisitTrace.Origin => e.1.1) w [] (r.1.zip r.2)

/-- Submitting the same input twice costs, in first-read charge, exactly one verifier pass: the
second pass reads only addresses the first pass read, each of them already charged to pass one. -/
theorem twice_charge (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (inp : Input)
    (H : Bytes → State) (w : (Bytes × State) × VisitTrace.Origin → ℚ) :
    let L := (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp)).1
    campCharge w ((run H (Round226.genNK tape (Round226.twice inp) D)).1,
        (run H (Round226.genNK tape (Round226.twice inp) D)).2.2.1) =
      campCharge w (L, List.replicate L.length VisitTrace.Origin.verifier) := by
  intro L
  obtain ⟨h1, h2⟩ := Round226.repeat_submission_log tape D inp H
  have hz : (L.zip (List.replicate L.length VisitTrace.Origin.verifier)).length = L.length := by
    simp
  unfold campCharge
  simp only
  rw [h1, h2, List.zip_append (by simp)]
  apply fscore_append_seen
  intro e he
  simp only [List.mem_map] at *
  exact ⟨e, he, rfl⟩

#print axioms fscore_append
#print axioms fscore_congr
#print axioms fscore_zero_of_seen
#print axioms fscore_append_seen
#print axioms fscore_nonneg
#print axioms fscore_anti
#print axioms fcount_zero_of_seen
#print axioms fcount_le_one
#print axioms fscore_join_le
#print axioms twice_charge
end AspisRR.Round227
end
