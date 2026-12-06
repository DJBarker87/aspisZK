import RplInstHiddenWCleanCore

/-! Standalone `runCleanCap_callKInfo_props'` over `RplInstHiddenWCleanCore` so
`RplInstHiddenWFinalCore` does not need to import `RplHiddenWPrefixAux` / `RplHiddenWLockstep`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.RplHiddenW
open Classical PVSim.Causal AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open HonestCall HonestCall.Rev2

theorem runCleanCap_callKInfo_props' (cap : Nat) (H : Bytes → State)
    (t : CleanTrace) (s : OracleState Bytes State) (prevPatched : List Bytes)
    (hprev : ∀ e ∈ s.patches, e.1 ∈ prevPatched)
    {x : AspisRR.Public} {ss_k : WalletStore} {s_k : OracleState Bytes State} {dig_k : State}
    (hinfo : (runCleanCap cap H t s).callKInfo = some (x, ss_k, s_k, dig_k)) :
    (∀ e ∈ s_k.patches, e.1 ∈ prevPatched ∨ e.1 ∈ (runCleanCap cap H t s).patched) ∧
    x.pubBytes ∈ (runCleanCap cap H t s).reads ∧
    dig_k = effective s_k.patches H x.pubBytes := by
  induction t generalizing cap s prevPatched with
  | done => cases cap <;> simp [runCleanCap] at hinfo
  | read o q next ih =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap] at hinfo ⊢
      obtain ⟨hp, hr, hd⟩ := ih (effective s.patches H q) cap { s with reads := (q, o) :: s.reads } prevPatched hprev hinfo
      exact ⟨hp, List.mem_cons_of_mem q hr, hd⟩
  | program owner p next ih =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap] at hinfo ⊢
      have hprev' : ∀ e ∈ (install owner p s).1.patches, e.1 ∈ p.map Prod.fst ++ prevPatched := by
        intro e he
        rcases install_patches_subset owner p s e he with h1 | h2
        · exact List.mem_append_right _ (hprev e h1)
        · exact List.mem_append_left _ h2
      obtain ⟨hp, hr, hd⟩ := ih (cap + 1) (install owner p s).1 (p.map Prod.fst ++ prevPatched) hprev' hinfo
      refine ⟨fun e he => ?_, hr, hd⟩
      rcases hp e he with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · exact Or.inr (List.mem_append_left _ h1a)
        · exact Or.inl h1b
      · exact Or.inr (List.mem_append_right _ h2)
  | withheldCall x0 ss0 next _ =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap, Option.some.injEq, Prod.mk.injEq] at hinfo ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hinfo
      exact ⟨fun e he => Or.inl (hprev e he), List.mem_cons_self, rfl⟩

end ManySpend.RplHiddenW
end
