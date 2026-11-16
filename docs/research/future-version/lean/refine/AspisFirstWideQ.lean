import AspisFirstCanonicalPush
import AspisWideLimbsRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

theorem first_q_source_canonical (q : aspis_r1_cost_probe.fast_pairing.canonical.Q) (hq : FirstCanonQ q) :
    CanonQM31 (firstQSource q) :=
  ⟨⟨hq ⟨0,by decide⟩,hq ⟨1,by decide⟩⟩,⟨hq ⟨2,by decide⟩,hq ⟨3,by decide⟩⟩⟩

/-- Exact private splitting into the two actual tower coordinates, even on
raw noncanonical inputs. This helper assumes no arithmetic fact. -/
theorem first_q_from_wide (x : aspis_core.field.wide_exact.WideExact) :
    aspis_r1_cost_probe.fast_pairing.canonical.Q.from_wide x =
      Result.ok (Array.make 2#usize [firstQArray x.c0,firstQArray x.c1]) := by
  simp only [aspis_r1_cost_probe.fast_pairing.canonical.Q.from_wide,wide_to_limbs_exact,bind_ok]
  simp [Array.index_usize,firstQArray]

/-- Reconstruct the emitted wide value from any two canonical private Qs. -/
theorem first_wide_from_q (a b : aspis_r1_cost_probe.fast_pairing.canonical.Q)
    (ha : FirstCanonQ a) (hb : FirstCanonQ b) :
    ∃ z, aspis_core.field.wide_exact.WideExact.from_limbs
      (Array.make 8#usize [a.val[0]'(by simp),a.val[1]'(by simp),a.val[2]'(by simp),a.val[3]'(by simp),
        b.val[0]'(by simp),b.val[1]'(by simp),b.val[2]'(by simp),b.val[3]'(by simp)]) = Result.ok (some z) ∧
      CanonE z ∧ absE z = (⟨absQM31 (firstQSource a),absQM31 (firstQSource b)⟩ : AspisWideTower.WideExact) := by
  simpa only [firstQSource] using wide_from_limbs_refines
    (⟨firstQSource a,firstQSource b⟩ : aspis_core.field.wide_exact.WideExact)
    ⟨first_q_source_canonical a ha,first_q_source_canonical b hb⟩

#print axioms first_q_source_canonical
#print axioms first_q_from_wide
#print axioms first_wide_from_q
end AspisRefine
