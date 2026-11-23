import AspisRR194Seed

/-! Round 195, item 1 (view part): the view before call `m` under two oracles. If
two oracles agree on every address read in the view before call `m` of the first
(and the tapes agree below `m`), the two views are equal. This is the lifting of
round 194's prefix invariance from a change of the tape to a change of the
oracle; it is what lets the oracle be pre-sampled at the derivation addresses of
call `m` without changing the view before call `m`, unless some entry of that
view is itself one of those addresses. Nothing restricts what the adversary
submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round193 AspisRR.Round194
attribute [local instance] Classical.propDecidable

/-- Two oracles that agree on every address of the first's log give the same
evaluation. -/
theorem eval_congr_log {I A O : Type} (K K' : I → A) (p : Program I A O)
    (agree : ∀ e ∈ (eval K p).1, K' e.1 = e.2) : eval K' p = eval K p := by
  induction p with
  | done o => rfl
  | ask i next ih =>
    have h0 : K' i = K i := agree (i, K i) (by simp [eval])
    simp only [eval, h0]
    have := ih (K i) (fun e he => agree e (by simp only [eval, List.mem_cons]; exact Or.inr he))
    rw [this]

theorem canon_prefix_oracle (tape tape' : Nat → State) (K K' : Bytes → State) (m : Nat)
    (agreeT : ∀ j, j < m → tape j = tape' j) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k → k ≤ m →
      (∀ e ∈ (before (m - k) (canonBlocks tape K k C h)).flatMap Blk.log, K' e.1 = e.2) →
      List.Forall₂ BlkEq (before (m - k) (canonBlocks tape K k C h))
        (before (m - k) (canonBlocks tape' K' k C h)) := by
  intro n C
  induction C with
  | submit P =>
    intro k h hk km ag
    simp only [canonBlocks, before, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Blk.log] at ag ⊢
    have e : eval K' P = eval K P := eval_congr_log K K' P ag
    rw [e]
    exact List.Forall₂.cons (blkEq_refl_adv _) List.Forall₂.nil
  | ask a f ih =>
    intro k h hk km ag
    simp only [canonBlocks, before, List.flatMap_cons, Blk.log, List.mem_append,
      List.mem_singleton] at ag ⊢
    have hKa : K' a = K a := ag (a, K a) (Or.inl rfl)
    rw [hKa]
    exact List.Forall₂.cons (blkEq_refl_adv _)
      (ih (K a) k _ hk km (fun e he => ag e (Or.inr he)))
  | call f ih =>
    intro k h hk km ag
    by_cases lt : k < m
    · have idx : m - k = (m - (k + 1)) + 1 := by omega
      rw [idx] at ag ⊢
      simp only [canonBlocks, before, List.flatMap_cons, Blk.log, List.mem_append] at ag
      have agP : ∀ e ∈ (stepP tape K k).1, K' e.1 = e.2 := fun e he =>
        ag e (Or.inl (Or.inl he))
      have eP : stepP tape' K' k = stepP tape K k :=
        (sampleN_congr tape' tape k (agreeT k lt).symm K' 0).trans
          (eval_congr_log K K' (sampleN tape k 0) agP)
      have hxr : (stepHx (stepP tape K k) h).replies.length = k := by
        rw [stepHx_replies]; exact hk
      have agC : ∀ e ∈ (stepC tape K (stepHx (stepP tape K k) h)).1, K' e.1 = e.2 :=
        fun e he => ag e (Or.inl (Or.inr he))
      have eC : stepC tape' K' (stepHx (stepP tape K k) h) =
          stepC tape K (stepHx (stepP tape K k) h) := by
        have c1 := callCodeN_congr tape' tape K' 0 (stepHx (stepP tape K k) h)
          (by rw [hxr]; exact (agreeT k lt).symm)
        exact c1.trans (eval_congr_log K K' _ agC)
      have hr : (stepH' (stepHx (stepP tape K k) h)
          (stepC tape K (stepHx (stepP tape K k) h))).replies.length = k + 1 := by
        rw [stepH'_replies, hxr]
      simp only [canonBlocks, before, eP, eC]
      exact List.Forall₂.cons (call_blk_agree _ _ _ _ _ _ _)
        (ih (stepC tape K (stepHx (stepP tape K k) h)).2.reply (k+1) _ hr (by omega)
          (fun e he => ag e (Or.inr he)))
    · have kk : m - k = 0 := by omega
      rw [kk]
      simp only [canonBlocks, before]
      exact List.Forall₂.nil

/-- Tapes agreeing below `m` and oracles agreeing on the view before call `m` give
equal views. -/
theorem viewN_oracle (tape tape' : Nat → State) (K K' : Bytes → State) {n : Nat} (C : CampN n)
    (m : Nat) (agreeT : ∀ j, j < m → tape j = tape' j)
    (ag : ∀ e ∈ (viewN tape K C m).1, K' e.1 = e.2) :
    viewN tape K C m = viewN tape' K' C m := by
  have a := canon_prefix_oracle tape tape' K K' m agreeT C 0 Round168.Fixed.initial rfl
    (Nat.zero_le _) (by rw [Nat.sub_zero]; exact ag)
  rw [Nat.sub_zero] at a
  obtain ⟨f1, f2⟩ := forall2_flat a
  unfold viewN
  rw [f1, f2]

#print axioms eval_congr_log
#print axioms canon_prefix_oracle
#print axioms viewN_oracle
end AspisRR.Round195
end
