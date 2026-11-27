import CompilerRowValueEntry22
import RegistryBankRead6
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_r0_writer_copies
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- The emitted `merge_copy` loop reads late cells in rows 544..863 and stable cells elsewhere. -/
theorem merge_copy_read23 (platform : I1.PlatformWord64) (st lt m : Array U32 16384#usize)
    (h : merge_copy st lt = ok m) :
    ∀ k, k<16384 → m[k]! = (if 544 ≤ k % 1024 ∧ k % 1024 < 864 then lt else st)[k]! := by
  unfold merge_copy at h
  dsimp only at h
  apply I1.loop_return_invariant
    (fun p => merge_copy_loop.body st lt p.1 p.2)
    (fun p => p.2.val ≤ 16384 ∧ ∀ j, j<p.2.val →
      p.1[j]! = (if 544 ≤ j % 1024 ∧ j % 1024 < 864 then lt else st)[j]!)
    (fun out => ∀ k, k<16384 →
      out[k]! = (if 544 ≤ k % 1024 ∧ k % 1024 < 864 then lt else st)[k]!)
    ?_ (Array.repeat 16384#usize 0#u32,0#usize) ⟨by simp,by intro j hj; simp at hj⟩ m h
  rintro ⟨out,i⟩ ⟨hi,hinv⟩ res hh
  dsimp only at hi hinv
  unfold merge_copy_loop.body at hh
  obtain ⟨limit,hlimit,hh⟩ := I1.bind_returns _ _ _ hh
  have ev := trace_cells_value platform limit hlimit
  subst limit
  split at hh
  · rename_i hlt
    have hlt' : i.val<16384 := hlt
    obtain ⟨r,hr,hh⟩ := I1.bind_returns _ _ _ hh
    have vr := UScalar.rem_spec i (y := 1024#usize) (by simp)
    rw [hr] at vr
    have vr := (Aeneas.Std.WP.spec_ok _).mp vr
    change r.val = i.val % 1024 at vr
    obtain ⟨v,hv,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    simp only [lift,bind_ok] at hh
    cases Result.ok_injective hh
    change (i.wrapping_add 1#usize).val ≤ 16384 ∧ _
    have next := I1.usize_small_succ i (by omega)
    refine ⟨by rw [next]; omega,?_⟩
    intro j hj
    rw [next] at hj
    have hjl : j<16384 := by omega
    rw [update_read_if12 out a i v j (by simpa [Array.length] using hjl) ha]
    by_cases hij : i.val=j
    · rw [if_pos hij]
      have hrow : (544 ≤ r.val ∧ r.val<864) ↔ (544 ≤ j % 1024 ∧ j % 1024 < 864) := by
        rw [vr,hij]
      split at hv
      · rename_i hge
        have hge' : 544 ≤ r.val := hge
        split at hv
        · rename_i hl2
          have hl2' : r.val<864 := hl2
          have hin := hrow.mp ⟨hge',hl2'⟩
          rw [if_pos hin,← hij,index_read _ _ _ hv]
        · rename_i hl2
          have hl2' : ¬ r.val<864 := hl2
          have hin : ¬ (544 ≤ j % 1024 ∧ j % 1024 < 864) := fun hh => hl2' (hrow.mpr hh).2
          rw [if_neg hin,← hij,index_read _ _ _ hv]
      · rename_i hge
        have hge' : ¬ 544 ≤ r.val := hge
        have hin : ¬ (544 ≤ j % 1024 ∧ j % 1024 < 864) := fun hh => hge' (hrow.mpr hh).1
        rw [if_neg hin,← hij,index_read _ _ _ hv]
    · rw [if_neg hij]
      exact hinv j (by omega)
  · rename_i hlt
    cases Result.ok_injective hh
    intro k hk
    exact hinv k (by have : ¬ i.val<16384 := hlt; omega)

#print axioms merge_copy_read23
end I2
