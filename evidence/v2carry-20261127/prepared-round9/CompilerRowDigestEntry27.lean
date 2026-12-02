import CompilerRowOccTwo27
import ArrayEquality12
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem late_append_root27 records snapshot output_pair val
    (h : late_append records snapshot output_pair = ok (.Ok val)) :
    ∃ ar, CopyRecords.append_root records = ok ar ∧ val.next_root = ar := by
  unfold late_append at h
  by_cases hc : (snapshot.sequence != snapshot.next_pair_index) = true
  · simp only [hc, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [hc, ↓reduceIte] at h
  obtain ⟨empty,he,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf,hcf,h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with r1u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  obtain ⟨r2,hr2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3,hr3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1,hcf1,h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with val1 | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases Result.ok_injective hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
  cases Result.ok_injective hcf1
  rcases val1 with ⟨next, w⟩
  obtain ⟨a,ha,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  cases b
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have fin := Result.ok_injective h
  cases fin
  exact ⟨a, ha, (m31_array_ne_false12 _ _ hb).symm⟩

/-- A successful compile checks the records' digests against the public values it was given: nullifier, change,
recipient (if any), global anchor, and the append root against the tree's next root; the afterstate it returns is the
one `late_append` produced. -/
theorem compile_digests27 input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    ∃ records, CopyRecords.new input out rec chg snapshot pub.asset = ok records ∧
      (∃ nul, CopyRecords.nullifier records = ok nul ∧ nul = pub.nullifier) ∧
      (∃ cc, CopyRecords.change records = ok cc ∧ cc = pub.change_commitment) ∧
      (∀ ex, pub.recipient_commitment = some ex → ∃ rcp, CopyRecords.recipient records = ok rcp ∧ rcp = ex) ∧
      (∃ an, CopyRecords.path_digest records 24#usize = ok an ∧ an = pub.anchor) ∧
      (∃ ar, CopyRecords.append_root records = ok ar ∧ c.public_statement.candidate_afterstate.next_root = ar) ∧
      c.public_statement.live_snapshot = snapshot := by
  unfold compile_forest_from_copies at h
  obtain ⟨records,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨selected,hs,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨leaf,hl,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨bad,hbad,h⟩ := I1.bind_returns _ _ _ h
  cases bad
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨a2,ha2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r,hrd,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf,hcf,h⟩ := I1.bind_returns _ _ _ h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  | Ok v =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  simp only [] at h
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  cases b1
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨a3,ha3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,hb2,h⟩ := I1.bind_returns _ _ _ h
  cases b2
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨nul,hnul,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,hb3,h⟩ := I1.bind_returns _ _ _ h
  cases b3
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨a4,ha4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4,hb4,h⟩ := I1.bind_returns _ _ _ h
  cases b4
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨cc,hcc,h⟩ := I1.bind_returns _ _ _ h
  cases hrc : pub.recipient_commitment with
  | some ex =>
    rw [hrc] at h
    simp only [] at h
    obtain ⟨rcp,hrcp,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨b5,hb5,h⟩ := I1.bind_returns _ _ _ h
    cases b5
    swap
    · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b7,hb7,h⟩ := I1.bind_returns _ _ _ h
    cases b7
    swap
    · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r2,hr2,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r3,hr3,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1,hcf1,h⟩ := I1.bind_returns _ _ _ h
    rcases r3 with r3u | e
    swap
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      cases Result.ok_injective hcf1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases Result.ok_injective hcf1
    obtain ⟨op,hop,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r4,hr4,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf2,hcf2,h⟩ := I1.bind_returns _ _ _ h
    rcases r4 with val1 | e
    swap
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
      cases Result.ok_injective hcf2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
    cases Result.ok_injective hcf2
    simp only [] at h
    obtain ⟨nc,hnc,h⟩ := I1.bind_returns _ _ _ h
    cases nc
    swap
    · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨an,han,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨b6,hb6,h⟩ := I1.bind_returns _ _ _ h
    cases b6
    swap
    · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o,ho,h⟩ := I1.bind_returns _ _ _ h
    cases o with
    | none => simp at h
    | some banks =>
    simp only [] at h
    obtain ⟨r5,hr5,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf3,hcf3,h⟩ := I1.bind_returns _ _ _ h
    rcases r5 with r5u | e
    swap
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
      cases Result.ok_injective hcf3
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
    cases Result.ok_injective hcf3
    simp only [] at h
    obtain ⟨pd,hpd,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a5,ha5,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a6,ha6,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a7,ha7,h⟩ := I1.bind_returns _ _ _ h
    -- The relayer pin records the three value-bit decompositions after the semantic bank.
    obtain ⟨vb1,hvb1,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨vb2,hvb2,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨vb3,hvb3,h⟩ := I1.bind_returns _ _ _ h
    have fin := Result.ok_injective h
    cases fin
    obtain ⟨ar,har,hnr⟩ := late_append_root27 _ _ _ _ hr4
    refine ⟨records, hr, ⟨nul,hnul,m31_array_ne_false12 _ _ hb3⟩, ⟨cc,hcc,m31_array_ne_false12 _ _ hb7⟩, fun ex' h' => ?_,
      ⟨an,han,m31_array_ne_false12 _ _ hb6⟩, ⟨ar,har,hnr⟩, rfl⟩
    · cases h'
      exact ⟨rcp, hrcp, m31_array_ne_false12 _ _ hb5⟩
  | none =>
    rw [hrc] at h
    simp only [] at h
    obtain ⟨b5,hb5,h⟩ := I1.bind_returns _ _ _ h
    cases b5
    swap
    · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r2,hr2,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r3,hr3,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1,hcf1,h⟩ := I1.bind_returns _ _ _ h
    rcases r3 with r3u | e
    swap
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      cases Result.ok_injective hcf1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases Result.ok_injective hcf1
    obtain ⟨op,hop,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r4,hr4,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf2,hcf2,h⟩ := I1.bind_returns _ _ _ h
    rcases r4 with val1 | e
    swap
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
      cases Result.ok_injective hcf2
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
    cases Result.ok_injective hcf2
    simp only [] at h
    obtain ⟨nc,hnc,h⟩ := I1.bind_returns _ _ _ h
    cases nc
    swap
    · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨an,han,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨b6,hb6,h⟩ := I1.bind_returns _ _ _ h
    cases b6
    swap
    · simp at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o,ho,h⟩ := I1.bind_returns _ _ _ h
    cases o with
    | none => simp at h
    | some banks =>
    simp only [] at h
    obtain ⟨r5,hr5,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf3,hcf3,h⟩ := I1.bind_returns _ _ _ h
    rcases r5 with r5u | e
    swap
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
      cases Result.ok_injective hcf3
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
    cases Result.ok_injective hcf3
    simp only [] at h
    obtain ⟨pd,hpd,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a5,ha5,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a6,ha6,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a7,ha7,h⟩ := I1.bind_returns _ _ _ h
    -- The relayer pin records the three value-bit decompositions after the semantic bank.
    obtain ⟨vb1,hvb1,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨vb2,hvb2,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨vb3,hvb3,h⟩ := I1.bind_returns _ _ _ h
    have fin := Result.ok_injective h
    cases fin
    obtain ⟨ar,har,hnr⟩ := late_append_root27 _ _ _ _ hr4
    refine ⟨records, hr, ⟨nul,hnul,m31_array_ne_false12 _ _ hb3⟩, ⟨cc,hcc,m31_array_ne_false12 _ _ hb5⟩, fun ex' h' => ?_,
      ⟨an,han,m31_array_ne_false12 _ _ hb6⟩, ⟨ar,har,hnr⟩, rfl⟩
    · cases h'

#print axioms late_append_root27
#print axioms compile_digests27
end I2
