import AspisRR311Boundary

/-! A successful counted block boundary identifies its selected block. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round311
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228

theorem blockBoundary_sound (bs : List KBlk) (i : Nat) (log : List (Bytes × State))
    (inp : Input) (ok : Bool)
    (h : blockBoundary bs i = some (log, (inp, ok))) :
    ∃ pre post L V, bs = pre ++ KBlk.sub L inp ok V :: post ∧
      (pre.filter KBlk.isSub).length = i ∧ pre.flatMap KBlk.log ++ L ++ V = log := by
  induction bs generalizing i log with
  | nil => simp [blockBoundary] at h
  | cons b bs ih =>
    cases b with
    | adv A =>
      simp only [blockBoundary, Option.map_eq_some_iff] at h
      obtain ⟨⟨l, r⟩, he, hr⟩ := h
      simp only [Prod.mk.injEq] at hr
      obtain ⟨hl, hr⟩ := hr
      cases hr
      obtain ⟨pre, post, L, V, hb, hi, hp⟩ := ih i l he
      refine ⟨KBlk.adv A :: pre, post, L, V, by simp [hb], by simpa using hi, ?_⟩
      simp only [List.flatMap_cons, KBlk.log, List.append_assoc, hp]
      simpa only [List.append_assoc] using hl
    | call S A v =>
      simp only [blockBoundary, Option.map_eq_some_iff] at h
      obtain ⟨⟨l, r⟩, he, hr⟩ := h
      simp only [Prod.mk.injEq] at hr
      obtain ⟨hl, hr⟩ := hr
      cases hr
      obtain ⟨pre, post, L, V, hb, hi, hp⟩ := ih i l he
      refine ⟨KBlk.call S A v :: pre, post, L, V, by simp [hb], by simpa using hi, ?_⟩
      simp only [List.flatMap_cons, KBlk.log, List.append_assoc, hp]
      simpa only [List.append_assoc] using hl
    | sub A inp' ok' B =>
      cases i with
      | zero =>
        simp only [blockBoundary, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hl, hi, ho⟩ := h
        subst inp'; subst ok'
        exact ⟨[], bs, A, B, rfl, rfl, by simpa using hl⟩
      | succ i =>
        simp only [blockBoundary, Option.map_eq_some_iff] at h
        obtain ⟨⟨l, r⟩, he, hr⟩ := h
        simp only [Prod.mk.injEq] at hr
        obtain ⟨hl, hr⟩ := hr
        cases hr
        obtain ⟨pre, post, L, V, hb, hi, hp⟩ := ih i l he
        refine ⟨KBlk.sub A inp' ok' B :: pre, post, L, V, by simp [hb], by simp [hi], ?_⟩
        simp only [List.flatMap_cons, KBlk.log, List.append_assoc, hp]
        simpa only [List.append_assoc] using hl

#print axioms blockBoundary_sound
end AspisRR.Round311
end
