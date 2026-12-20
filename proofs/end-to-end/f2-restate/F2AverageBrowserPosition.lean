import F2AverageBrowserReuse

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation

theorem next (p : Policy) (n : Nat) (s : Session) :
    runCampaign p (n+1) s =
      let u := runCampaign p n s
      match p u.past u.cache with
      | none => u
      | some cmd => advance u cmd := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : p s.past s.cache with
    | none => simp only [runCampaign,h]
    | some cmd =>
      rw [runCampaign,h]
      have he : runCampaign p (n+1) s = runCampaign p n (advance s cmd) := by
        rw [runCampaign,h]
      rw [he]
      exact ih _

theorem position (n : Nat) (x : Sample) :
    (after n x).past.length ≤ n ∧ ∀ r ∈ (after n x).past, ∃ t : Fin n,
      let s := after t.val x
      ∃ cmd, x.policy s.past s.cache = some cmd ∧
        r = (step cmd.task cmd.resolve s.cache s.raw).report := by
  induction n with
  | zero => simp [after,runCampaign]
  | succ n ih =>
    obtain ⟨hl,he⟩ := ih
    have old : ∀ r ∈ (after n x).past, ∃ t : Fin (n+1),
        let s := after t.val x
        ∃ cmd, x.policy s.past s.cache = some cmd ∧
          r = (step cmd.task cmd.resolve s.cache s.raw).report := by
      intro r hr
      obtain ⟨t,ht⟩ := he r hr
      exact ⟨t.castSucc,ht⟩
    have hnext : after (n+1) x =
        match x.policy (after n x).past (after n x).cache with
        | none => after n x
        | some cmd => advance (after n x) cmd := next x.policy n _
    rw [hnext]
    split
    · exact ⟨hl.trans (Nat.le_succ _),old⟩
    · rename_i cmd hc
      refine ⟨Nat.succ_le_succ hl,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hm
      · exact ⟨⟨n,Nat.lt_succ_self _⟩,cmd,hc,rfl⟩
      · exact old r hm

theorem reached (n : Nat) (x : Sample) (e : Checked.Event)
    (h : e ∈ (after n x).past.reverse.filterMap Report.event) :
    ∃ t : Fin n,
      let s := after t.val x
      ∃ cmd, x.policy s.past s.cache = some cmd ∧
        let p := prepare s.cache ⟨[],s.raw⟩ cmd.task
        ∃ y b, p.result = .ok y ∧ cmd.resolve y = some b ∧ assemble y b = some e.job ∧
          e.result = (Checked.cursor e.job (Checked.snapshot e.job) p.state.raw).1 := by
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp h
  obtain ⟨t,cmd,hc,hz⟩ := (position n x).2 r (List.mem_reverse.mp hr)
  rw [hz] at he
  let s := after t.val x
  obtain ⟨y,b,hy,hb,hj,hr,_⟩ := reaches cmd.resolve (prepare s.cache ⟨[],s.raw⟩ cmd.task) e he
  exact ⟨t,cmd,hc,y,b,hy,hb,hj,hr⟩

#print axioms next
#print axioms position
#print axioms reached
end AspisE2E.F2Average.Browser
