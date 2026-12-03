import R2LCompileCanonicalEntry
import R2LCompileSerializeSuffix

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Read the pure digest suffix invariant as a list-membership word property. -/
theorem digest_tail_words (d : Array aspis_core.field.M31 8#usize)
    (canonical : DigestTail d 0) : ∀ v ∈ d.val, v < aspis_core.field.P := by
  intro v hv
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
  have hlen : d.val.length = 8 := d.property
  have hc := canonical i (Nat.zero_le _) (by omega)
  rw [Array.getElem!_Nat_eq] at hc
  rw [getElem!_pos d.val i hi, he] at hc
  exact hc

theorem frontier_tail_words (a : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (canonical : DigestsTail a 0) :
    ∀ row ∈ frontierWords a, ∀ v ∈ row, v < aspis_core.field.P := by
  intro row hr
  simp only [frontierWords,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst row
    exact digest_tail_words _ (canonical 0 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 1 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 2 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 3 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 4 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 5 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 6 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 7 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 8 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 9 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 10 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 11 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 12 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 13 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 14 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 15 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 16 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 17 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 18 (by omega) (by decide))
  · subst row
    exact digest_tail_words _ (canonical 19 (by omega) (by decide))

#print axioms digest_tail_words
#print axioms frontier_tail_words
end PTOP.R2L.Compile
