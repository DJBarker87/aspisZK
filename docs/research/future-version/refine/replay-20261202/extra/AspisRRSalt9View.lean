import AspisRRSalt8Touch
import AspisRR196_195Congr

/-! RR-SALT round 9, item 2 (first link): the view before call `m` under two oracles, for ANY
shape (round 195's `viewN_oracle` for any sampler and code family), and the consistency of every
log entry of a view with its oracle (round 195's `view_consistent`).

* `canonS_prefix_oracle`, `viewS_oracle`: if two oracles agree on every entry of the view before
  call `m` of the first, the two views are equal (same sampler and code family).
* `viewS_consistent`: every log entry of the view before call `m` of a shape's experiment is
  consistent with the oracle.
* `viewS_ref`: the two combined. If `R` is an oracle and `K` another one that agrees with `R` on
  every address that `R`'s view before call `m` reads, then the two views are equal.

Nothing restricts what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt9
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt6
attribute [local instance] Classical.propDecidable

theorem canonS_prefix_oracle (smp : SampFam) (cd : CodeS) (K K' : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k → k ≤ m →
      (∀ e ∈ (before (m - k) (canonS smp cd K k C h)).flatMap Blk.log, K' e.1 = e.2) →
      List.Forall₂ BlkEq (before (m - k) (canonS smp cd K k C h))
        (before (m - k) (canonS smp cd K' k C h)) := by
  intro n C
  induction C with
  | submit P =>
    intro k h hk km ag
    simp only [canonS, before, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Blk.log] at ag ⊢
    have e : eval K' P = eval K P := eval_congr_log K K' P ag
    rw [e]
    exact List.Forall₂.cons (blkEq_refl_adv _) List.Forall₂.nil
  | ask a f ih =>
    intro k h hk km ag
    simp only [canonS, before, List.flatMap_cons, Blk.log, List.mem_append,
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
      rw [canonS_call_eq] at ag ⊢
      rw [canonS_call_eq]
      simp only [before, List.flatMap_cons, Blk.log, List.mem_append] at ag
      have agP : ∀ e ∈ (eval K (smp k 0)).1, K' e.1 = e.2 := fun e he =>
        ag e (Or.inl (Or.inl he))
      have agC : ∀ e ∈ (cS smp cd K k h).1, K' e.1 = e.2 := fun e he =>
        ag e (Or.inl (Or.inr he))
      have eP : eval K' (smp k 0) = eval K (smp k 0) := eval_congr_log K K' _ agP
      have hx : hxS smp K' k h = hxS smp K k h := by unfold hxS; rw [eP]
      have eC : cS smp cd K' k h = cS smp cd K k h := by
        unfold cS at agC ⊢
        rw [hx]
        exact eval_congr_log K K' _ agC
      have hn : hnS smp cd K' k h = hnS smp cd K k h := by unfold hnS; rw [hx, eC]
      have hr := hnS_replies smp cd K k h hk
      simp only [before, eP, hx, eC, hn]
      exact List.Forall₂.cons (call_blk_agree _ _ _ _ _ _ _)
        (ih (cS smp cd K k h).2.reply (k+1) _ hr (by omega)
          (fun e he => ag e (Or.inr he)))
    · have kk : m - k = 0 := by omega
      rw [kk]
      simp only [canonS, before]
      exact List.Forall₂.nil

/-- If two oracles agree on every entry of the view before call `m` of the first, the views are
equal. -/
theorem viewS_oracle (smp : SampFam) (cd : CodeS) (K K' : Bytes → State) {n : Nat} (C : CampN n)
    (m : Nat) (ag : ∀ e ∈ (viewS smp cd K C m).1, K' e.1 = e.2) :
    viewS smp cd K C m = viewS smp cd K' C m := by
  have a := canonS_prefix_oracle smp cd K K' m C 0 Round168.Fixed.initial rfl (Nat.zero_le _)
    (by rw [Nat.sub_zero]; exact ag)
  rw [Nat.sub_zero] at a
  obtain ⟨f1, f2⟩ := forall2_flat a
  unfold viewS
  rw [f1, f2]

/-- Every log entry of the view before call `m` of a shape's experiment is consistent with the
oracle. -/
theorem viewS_consistent {n : Nat} (S : CampaignShape n) (t : S.Tape) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (m : Nat) :
    ∀ e ∈ (viewS (S.smp t) (S.cd t) H C m).1, e.2 = H e.1 := by
  intro e he
  have lg := (shape_blocks S t C D H).1
  obtain ⟨r, hr⟩ := before_prefix m (canonS (S.smp t) (S.cd t) H 0 C Round168.Fixed.initial)
  have mem : e ∈ (run H (S.gen t C D)).1 := by
    rw [lg]
    apply List.mem_append_left
    rw [hr, List.flatMap_append]
    exact List.mem_append_left _ he
  have eq : (run H (S.gen t C D)).1 = (eval H (erase (S.gen t C D))).1 :=
    congrArg Prod.fst (run_projection H (S.gen t C D))
  rw [eq] at mem
  exact FS.eval_consistent H _ e mem

/-- If `K` agrees with `R` on every address that `R`'s view before call `m` reads, the view
under `K` is the view under `R`. -/
theorem viewS_ref {n : Nat} (S : CampaignShape n) (t : S.Tape) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (R K : Bytes → State) (m : Nat)
    (ag : ∀ e ∈ (viewS (S.smp t) (S.cd t) R C m).1, K e.1 = R e.1) :
    viewS (S.smp t) (S.cd t) K C m = viewS (S.smp t) (S.cd t) R C m := by
  have h := viewS_oracle (S.smp t) (S.cd t) R K C m (fun e he => by
    rw [ag e he]
    exact (viewS_consistent S t C D R m e he).symm)
  exact h.symm

#print axioms canonS_prefix_oracle
#print axioms viewS_oracle
#print axioms viewS_consistent
#print axioms viewS_ref
end AspisRR.RoundSalt9
end
