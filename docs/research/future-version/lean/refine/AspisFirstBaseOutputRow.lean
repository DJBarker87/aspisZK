import AspisFirstBaseOutputStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstBaseStored (acc : Array U64 416#usize)
    (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize)) (a : Fin 26) (b : Fin 4) : Prop :=
  CanonQM31 (firstBaseOutputAt out a b) ∧ absQM31 (firstBaseOutputAt out a b) = firstBaseValue acc a b

/-- Internal output-row invariant; every stored coordinate is normalized by
actual k_of, and the other lanes retain their original values. -/
theorem first_base_output_row_loop (acc : Array U64 416#usize) (raw : alloc.vec.Vec U64)
    (orig out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize)) (lane k : Usize)
    (hr : raw.val = acc.val) (hl : lane.val < 26) (hk : k.val ≤ 4) (hlen : out.val.length = 26)
    (pre : ∀ b : Fin 4, b.val < k.val → FirstBaseStored acc out ⟨lane.val,hl⟩ b)
    (other : ∀ a : Fin 26, ∀ b : Fin 4, a.val ≠ lane.val →
      firstBaseOutputAt out a b = firstBaseOutputAt orig a b) :
    ∃ result, aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0_loop0
      ⟨k,4#usize⟩ raw out lane = Result.ok result ∧ result.val.length = 26 ∧
      (∀ b : Fin 4, FirstBaseStored acc result ⟨lane.val,hl⟩ b) ∧
      ∀ a : Fin 26, ∀ b : Fin 4, a.val ≠ lane.val →
        firstBaseOutputAt result a b = firstBaseOutputAt orig a b := by
  generalize he : 4-k.val = n
  induction n generalizing k out with
  | zero =>
    have ek : k.val = 4 := by omega
    refine ⟨out,?_,hlen,?_,other⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0_loop0
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0_loop0.body,
        usize_range_next_ge k 4#usize (by change 4 ≤ k.val; omega),bind_ok]
    · intro b
      exact pre b (by rw [ek]; exact b.isLt)
  | succ n ih =>
    have hkl : k.val < 4 := by omega
    obtain ⟨next,mid,en,hstep,hmid,cmid,emid,unchanged⟩ := first_base_output_step acc raw out lane k 4#usize
      hr hl hkl (by decide) hlen
    have pre1 : ∀ b : Fin 4, b.val < next.val → FirstBaseStored acc mid ⟨lane.val,hl⟩ b := by
      intro b hb
      by_cases h : b.val = k.val
      · have eb : b = ⟨k.val,hkl⟩ := Fin.ext h
        subst b
        exact ⟨cmid,emid⟩
      · unfold FirstBaseStored
        rw [unchanged ⟨lane.val,hl⟩ b (Or.inr h)]
        exact pre b (by omega)
    have other1 : ∀ a : Fin 26, ∀ b : Fin 4, a.val ≠ lane.val →
        firstBaseOutputAt mid a b = firstBaseOutputAt orig a b := by
      intro a b ha
      rw [unchanged a b (Or.inl ha),other a b ha]
    obtain ⟨result,ho,hlenr,stored,others⟩ := ih mid next (by omega) hmid pre1 other1 (by omega)
    refine ⟨result,?_,hlenr,stored,others⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0_loop0 at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- All four output cells of one lane, starting with an arbitrary row. -/
theorem first_base_output_row (acc : Array U64 416#usize) (raw : alloc.vec.Vec U64)
    (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize)) (lane : Usize)
    (hr : raw.val = acc.val) (hl : lane.val < 26) (hlen : out.val.length = 26) :
    ∃ result, aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0_loop0
      ⟨0#usize,4#usize⟩ raw out lane = Result.ok result ∧ result.val.length = 26 ∧
      (∀ b : Fin 4, FirstBaseStored acc result ⟨lane.val,hl⟩ b) ∧
      ∀ a : Fin 26, ∀ b : Fin 4, a.val ≠ lane.val →
        firstBaseOutputAt result a b = firstBaseOutputAt out a b := by
  exact first_base_output_row_loop acc raw out out lane 0#usize hr hl (by decide) hlen
    (by intro b hb; change b.val < 0 at hb; omega) (by intros; rfl)

#print axioms first_base_output_row_loop
#print axioms first_base_output_row
end AspisRefine
