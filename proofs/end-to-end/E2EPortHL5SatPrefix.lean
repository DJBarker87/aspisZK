import E2EPortHL5SatBatch
/-! Exact funded prefix states and conservation for the shared signed interpretation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5.Sat

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.F16Audit
attribute [local instance] Classical.propDecidable

namespace Batch
variable (b : Batch)

structure Ready (st : PhysicalAccountState) (fs : List Fixture) : Prop where
  sub : ∀ f ∈ fs, f ∈ b.jobs
  distinct : (fs.map Fixture.key).Nodup
  funds : cost fs ≤ (st b.payer).copied_lamports.val
  sys : (st b.payer).copied_owner = b.sys
  free : ∀ f ∈ fs, st f.key = empty b.sys

structure Paid (st : PhysicalAccountState) (fs : List Fixture) : Prop where
  owner : (b.run st fs b.payer).copied_owner = b.sys
  balance : (b.run st fs b.payer).copied_lamports.val + cost fs = (st b.payer).copied_lamports.val
  fresh : ∀ f ∈ fs, b.run st fs f.key = f.fresh
  frame : ∀ k, k ≠ b.payer → k ∉ fs.map Fixture.key → b.run st fs k = st k

variable {b}

theorem Ready.head {st : PhysicalAccountState} {f : Fixture} {fs : List Fixture}
    (h : b.Ready st (f :: fs)) : ready f st := by
  obtain ⟨hs, _, hp⟩ := b.same f (h.sub _ (List.mem_cons_self ..))
  unfold ready
  rw [hp, hs]
  exact ⟨h.sys, h.free _ (List.mem_cons_self ..), le_trans (Nat.le_add_right _ _) h.funds⟩

theorem Ready.debited {st : PhysicalAccountState} {f : Fixture} {fs : List Fixture}
    (h : b.Ready st (f :: fs)) :
    (applyPaid f st b.payer).copied_owner = b.sys ∧
    (applyPaid f st b.payer).copied_lamports.val + f.funding.val = (st b.payer).copied_lamports.val := by
  have hp := (b.same f (h.sub _ (List.mem_cons_self ..))).2.2
  have hne : b.payer ≠ f.key := hp ▸ f.apart
  simp only [applyPaid, hne, hp, ↓reduceIte, debit_val]
  exact ⟨h.sys, Nat.sub_add_cancel (le_trans (Nat.le_add_right _ _) h.funds)⟩

theorem Ready.tail {st : PhysicalAccountState} {f : Fixture} {fs : List Fixture}
    (h : b.Ready st (f :: fs)) : b.Ready (applyPaid f st) fs := by
  obtain ⟨hn, hdist⟩ := List.nodup_cons.mp h.distinct
  have hsub : ∀ g ∈ fs, g ∈ b.jobs := fun g hg => h.sub _ (List.mem_cons_of_mem _ hg)
  refine ⟨hsub, hdist, ?_, h.debited.1, ?_⟩
  · have he := h.debited.2
    have hf : f.funding.val + cost fs ≤ (st b.payer).copied_lamports.val := h.funds
    omega
  · intro g hg
    have hne : g.key ≠ f.key := fun he => hn (List.mem_map.mpr ⟨g, hg, he⟩)
    have hp : g.key ≠ f.payer := by
      rw [(b.same f (h.sub _ (List.mem_cons_self ..))).2.2, ← (b.same g (hsub g hg)).2.2]
      exact g.apart.symm
    simp only [applyPaid, hne, hp, ↓reduceIte]
    exact h.free g (List.mem_cons_of_mem _ hg)

theorem Ready.paid {st : PhysicalAccountState} {fs : List Fixture} (h : b.Ready st fs) :
    b.Paid st fs := by
  induction fs generalizing st with
  | nil => exact ⟨h.sys, rfl, by simp, fun _ _ _ => rfl⟩
  | cons f fs ih =>
    have hf := h.sub f (List.mem_cons_self ..)
    have hp := (b.same f hf).2.2
    have ht := ih h.tail
    have hs := b.step hf h.head fs
    constructor
    · rw [hs]; exact ht.owner
    · rw [hs, cost]
      have he := h.debited.2
      have he' := ht.balance
      omega
    · intro g hg
      rw [hs]
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [ht.frame _ (by rw [← hp]; exact Fixture.apart _ |>.symm) (List.nodup_cons.mp h.distinct).1]
        simp [applyPaid]
      · exact ht.fresh g hg
    · intro k hk hn
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      rw [hs, ht.frame k hk hn.2]
      simp [applyPaid, hn.1, hp, hk]

variable (b)

theorem funded_prefix (a z : List Fixture) (hs : b.jobs = a ++ z) :
    b.Paid b.start a ∧ b.Ready (b.run b.start a) z ∧
    (b.run b.start a b.payer).copied_lamports.val + cost a = b.budget.val := by
  have hd := b.distinct
  rw [hs, List.map_append] at hd
  obtain ⟨da, dz, dis⟩ := List.nodup_append.mp hd
  have hf := b.enough
  rw [hs, cost_append] at hf
  have hstart : (b.start b.payer).copied_lamports = b.budget := by simp [start]
  have hfree : ∀ f ∈ b.jobs, b.start f.key = empty b.sys := by
    intro f hm
    have hp := (b.same f hm).2.2
    simp [start, ← hp, f.apart.symm]
  have ha : ∀ f ∈ a, f ∈ b.jobs := fun f hm => by rw [hs]; exact List.mem_append_left _ hm
  have hz : ∀ f ∈ z, f ∈ b.jobs := fun f hm => by rw [hs]; exact List.mem_append_right _ hm
  have h : b.Ready b.start a :=
    ⟨ha, da, by rw [hstart]; omega, by simp [start], fun f hm => hfree _ (ha f hm)⟩
  have hp := h.paid
  have he := hp.balance
  rw [hstart] at he
  refine ⟨hp, ⟨hz, dz, by omega, hp.owner, ?_⟩, he⟩
  intro g hg
  have hne : g.key ≠ b.payer := by rw [← (b.same g (hz g hg)).2.2]; exact g.apart.symm
  have hn : g.key ∉ a.map Fixture.key :=
    fun hm => dis g.key hm g.key (List.mem_map.mpr ⟨g, hg, rfl⟩) rfl
  rw [hp.frame g.key hne hn]
  exact hfree g (hz g hg)

theorem paid : b.Paid b.start b.jobs := (b.funded_prefix b.jobs [] (List.append_nil _).symm).1

#print axioms funded_prefix
#print axioms paid
#print axioms copy_frame
#print axioms owner
end Batch
end AspisE2E.PortH.L5.Sat
