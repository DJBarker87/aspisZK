import AspisRRBlitzLevelCost

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevel
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealKSBridge AspisRR.RealSimSplit
open AspisRR.RealKSBridge2 (simLive)
open AspisRR.RealNativeDead (DeadAddr)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8PairedCommitment
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1.DecodedFirstReadUnionBound
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RoundKSW4 (NodeDec)
open AspisCharge40 AspisRowStarts40
open AspisPerStep.RowStarts (capMax capMax_nonneg)
attribute [local instance] Classical.propDecidable

private theorem sim_head (T : Table Bytes State) (a : Bytes) :
    (if T a = none ∧ NodeDec a T ≠ none then charge40 a T else 0) ≤
      ((if ¬ DeadAddr NodeDec a then 1 else 0 : Nat):ℚ) * capMax := by
  by_cases hd : DeadAddr NodeDec a
  · have hn := hd T
    simp [hd, hn]
  · simp only [hd, not_false_eq_true, if_true, Nat.cast_one, one_mul]
    split_ifs
    · exact charge40_le_capMax _ _
    · exact capMax_nonneg

private theorem nonver_head (o : Origin) (ho : isVer o = false)
    (T : Table Bytes State) (a : Bytes) :
    (if ((segOf o).toSeg = .sim ∨ (segOf o).toSeg = .iv) ∧ T a = none ∧ NodeDec a T ≠ none
      then charge40 a T else 0) ≤
      ((if (segOf o).toSeg = .sim ∧ ¬ DeadAddr NodeDec a then 1 else 0 : Nat):ℚ) * capMax := by
  cases o <;> simp only [isVer, Bool.true_eq_false] at ho
  all_goals first
  | simpa [segOf, CASeg.toSeg] using (sim_head T a)
  | simp [segOf, CASeg.toSeg]

private theorem trMark_nonSub {Public Request Ctx : Type} (e : Event Public Request Input Ctx) (he : isSub e = false)
    (p : CProg Input Bytes State) (h : List Nat) : trMark e p h = p := by
  cases e <;> simp_all [trMark, isSub]

variable {Secrets Public Witness Request Ctx Store SimStore Seed Sample SimSample R : Type}

private theorem external_cost
    (P : Provider Secrets Public Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (D : Decoder) (H : Bytes → State) (pub : Input) (j : Nat) (st : Store) (ss : SimStore)
    (s : OracleState Bytes State) (h : List Nat) (T : Table Bytes State) :
    ownCost T (CProg.run (verifyI D) H
      (coupleT stopK (embed (external P (.verifier j) (verifyI D pub) st ss)) s h)) ≤ verifierCharge40 := by
  rw [couple_external_trace, ownCost_iv]
  unfold verifyI
  rw [progRun_toHC]
  exact partial_pass_route (fun q => decide (findPatch s.patches q = none)) D pub (effective s.patches H) T

attribute [local irreducible] verifyI

/-- Whole scheduled execution: each genuine internal pass pays one verifier
charge. The submission count is that of the source journal, including passes
whose submission is suppressed by the coupling. -/
theorem shaped_cost
    (P : Provider Secrets Public Witness Request Input Bytes State Ctx Store SimStore Seed Sample SimSample)
    (D : Decoder) (H : Bytes → State)
    (trace : PTrace Public Request Input Bytes State Ctx R)
    (hs : PassShape P (verifyI D) trace) :
    ∀ (s : OracleState Bytes State) (h : List Nat) (T : Table Bytes State),
      ownCost T (CProg.run (verifyI D) H (coupleT stopK trace s h)) ≤
        (simLive (CProg.run (verifyI D) H (coupleT stopK trace s h)) : ℚ) * capMax +
          (subEvents (entries (trace.runFrom H s).journal) : ℚ) * verifierCharge40 := by
  induction hs with
  | done r => intro s h T; simp [coupleT, stopK, CProg.run, ownCost, simLive, PTrace.runFrom, entries, subEvents]
  | read o a next ho hn ih =>
    intro s h T
    rw [runFrom_read_eq]
    simp only [entries_inl, entries_append, entries_hitList, List.nil_append, subEvents]
    cases hp : findPatch s.patches a with
    | none =>
      simp only [coupleT, hp, effective, CProg.run, ownCost, simLive, Nat.cast_add, add_mul]
      have h1 := nonver_head o ho T a
      have h2 := ih (H a) {s with reads := (a,o)::s.reads} h (put T a (H a))
      linarith
    | some patch =>
      simp only [coupleT, hp, effective]
      exact ih patch.1 {s with reads := (a,o)::s.reads} (addHit o h) T
  | mark e next he hn ih =>
    intro s h T
    simp only [coupleT, trMark_nonSub e he, PTrace.runFrom, entries_inl, subEvents,
      he, Bool.false_eq_true, if_false, zero_add]
    exact ih s h T
  | program owner patch next hn ih =>
    intro s h T
    simp only [coupleT, PTrace.runFrom, entries_append, entries_map_inr, List.nil_append]
    exact ih _ h T
  | pass pub j st ss next hn ih =>
    intro s h T
    let ext := embed (external P (.verifier j) (verifyI D pub) st ss)
    let r := ext.runFrom H s
    let pre := CProg.run (verifyI D) H (coupleT stopK ext s h)
    have hp : ownCost T pre ≤ verifierCharge40 := external_cost P D H pub j st ss s h T
    have hl : simLive pre = 0 := by
      dsimp only [pre, ext]
      rw [couple_external_trace, simLive_iv]
    have hz : subEvents (entries r.journal) = 0 :=
      NSub_events_zero H ext (NSub_ext P (.verifier j) (verifyI D pub) st ss) s
    have hc : subEvents (entries ((ext.bind (fun v => .mark (.submitted j pub v.1) (next v))).runFrom H s).journal) =
        1 + subEvents (entries ((next r.result).runFrom H r.final).journal) := by
      rw [runFrom_bind]
      simp only [entries_append, subEvents_append, PTrace.runFrom, entries_inl, subEvents, isSub, if_true]
      change subEvents (entries r.journal) + (1 + _) = _
      rw [hz, zero_add]
    obtain ⟨h', hr⟩ := coupled_bind_run (verifyI D) H ext
      (fun v => .mark (.submitted j pub v.1) (next v)) s h
    change ownCost T (CProg.run (verifyI D) H (coupleT stopK (ext.bind _) s h)) ≤ _
    rw [hr, ownCost_append, simLive_append, hl, Nat.zero_add, hc]
    simp only [coupleT, trMark]
    split_ifs with hj
    · have hb := ih r.result r.final h' (applyTrace T (ctable pre))
      change ownCost T pre + ownCost _ _ ≤ _
      push_cast
      linarith
    · simp only [CProg.run, ownCost_append, ownCost_ver, ownCost, simLive_append,
        simLive_ver, simLive, Nat.zero_add, zero_add]
      have hb := ih r.result r.final h'
        (applyTrace (applyTrace T (ctable pre))
          (ctable ((progRun H (verifyI D pub)).2.map
            (fun x => (CEntry.read .verifier x.1 x.2 : CEntry Input Bytes State)))))
      change ownCost T pre + ownCost _ _ ≤ _
      push_cast
      linarith

end AspisRR.BlitzLevel
#check @AspisRR.BlitzLevel.shaped_cost
#print axioms AspisRR.BlitzLevel.shaped_cost
end
