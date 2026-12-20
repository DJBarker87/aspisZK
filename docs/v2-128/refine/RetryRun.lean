import RetryCalls
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe.f5w24_verify
noncomputable section

theorem retry_run (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (k c : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : Ready buf d k) (hk : k.val < 3) (hc : c.val ≤ 16) :
    let plan := Observed.sample_ood_f_simul_loop0_loop0 s buf old pts ct k c
    ∃ v b, Ready v d k ∧
      ((Miss H d k c.val 16 ∧ Returns H plan (v,b,pts,ct,false) (trialKeys d k c.val 16)) ∨
       ∃ u j, First H d k c.val j u ∧
        Returns H plan (v,b,set3 pts k u,set3 ct k j,true) (trialKeys d k c.val (j.val+1))) := by
  dsimp only
  generalize hf : 16-c.val = fuel
  induction fuel generalizing c buf old with
  | zero =>
    have e : c.val = 16 := by omega
    have stop : ¬ c < OOD_MAX_ATTEMPTS := by rw [OOD_MAX_ATTEMPTS]; exact Nat.not_lt.mpr e.ge
    refine ⟨buf,old,ready,Or.inl ⟨fun n a b => by omega,?_⟩⟩
    unfold Observed.sample_ood_f_simul_loop0_loop0
    apply returns_done h
    simp only [Observed.sample_ood_f_simul_loop0_loop0_body,stop,↓reduceIte,returns_pure,
      trialKeys,e,Nat.sub_self,List.range'_zero,List.map_nil,and_self]
  | succ fuel ih =>
    have lt : c.val < 16 := by omega
    have keys := retry_calls H h s d k c buf old pts ct ready hk lt
    obtain ⟨v,t,⟨bad,step⟩ | ⟨good,u,pt,step⟩⟩ :=
      attempt_body H h option_laws s d k c buf old pts ct ready hk lt
    · have inc' : (bump c).val = c.val+1 := by
        rw [bump,U8.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq]
        exact Nat.mod_eq_of_lt (show c.val+1 < 256 by omega)
      obtain ⟨w,b,r,tail⟩ := ih (bump c) v (H (attemptKey d k c.val)) t (by omega) (by omega)
      have extend (l : ℕ) (m : Miss H d k (bump c).val l) : Miss H d k c.val l := by
        intro n le bound
        by_cases e : n = c.val
        · exact e.symm ▸ bad
        exact m n (by omega) bound
      refine ⟨w,b,r,?_⟩
      rw [← Observed.back_sample_ood_f_simul_loop0_loop0_body] at step
      unfold Observed.sample_ood_f_simul_loop0_loop0 at tail ⊢
      rcases tail with ⟨miss,run⟩ | ⟨u,j,⟨jl,jh,miss,ok,pt⟩,run⟩
      · refine Or.inl ⟨extend _ miss,?_⟩
        rw [trial_step _ _ _ _ lt,← inc']
        exact returns_cont h _ _ ⟨step,keys⟩ run
      · refine Or.inr ⟨u,j,⟨by omega,jh,extend _ miss,ok,pt⟩,?_⟩
        rw [trial_step _ _ _ _ (by omega),← inc']
        exact returns_cont h _ _ ⟨step,keys⟩ run
    · refine ⟨v,H (attemptKey d k c.val),t,Or.inr ⟨u,c,⟨le_rfl,lt,fun n a b => by omega,good,pt⟩,?_⟩⟩
      rw [← Observed.back_sample_ood_f_simul_loop0_loop0_body] at step
      unfold Observed.sample_ood_f_simul_loop0_loop0
      rw [trialKeys,Nat.add_sub_cancel_left,List.range'_succ,List.range'_zero,List.map_cons,List.map_nil]
      exact returns_done h _ _ ⟨step,keys⟩

#print axioms retry_run
end
end V2.Refine
