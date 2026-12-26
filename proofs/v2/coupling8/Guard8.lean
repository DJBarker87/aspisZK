import Rank8
import Live7

noncomputable section
namespace V2.Coupling.R3.Lower7
open Sound Sound.IOP Payment Sound.RO ZK3 ZK3.Concrete ZK3.Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 340000
attribute [local irreducible] baseEntry freeMap Concrete.blocks Concrete.full Trial.pointsOf
variable (p : Points)

theorem rawMembership (h : ¬indicator p) (j : Fin 1024) : raw p j.val ∈ span p := by
  have last : raw p 1023 ∈ span p := not_not.mp (mt (criterion p).mp h)
  have aux : (if inactive j.val then raw p 1023 else 0) ∈ span p := by
    split
    · exact last
    · exact Submodule.zero_mem _
  simpa only [adjust,sub_add_cancel] using (span p).add_mem (every p j) aux

theorem rawImage (a : IOP.Witness M) (c : Fin 27) (h : ¬indicator p) :
    Concrete.full p a c ∈ span p := by
  have eq : Concrete.full p a c =
      ∑ j : Fin 1024, a c (number.symm j) • raw p j.val := by
    funext i
    simp only [Concrete.full,Concrete.observe,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.proj_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,raw,mul_comm]
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (rawMembership p h j)

theorem allTraces (ok : passes p) (h : ¬indicator p) :
    observations p = LinearMap.range (Concrete.full p) := by
  apply le_antisymm (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨a,rfl⟩
  change Concrete.full p a ∈ observations p
  have each (c : Fin 27) : Pi.single c (Concrete.full p a c) ∈ observations p := by
    have le : allowed p c ≤ span p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,b,_,rfl⟩
      exact Submodule.subset_span ⟨_,b,rfl⟩
    have eq := Submodule.eq_of_le_of_finrank_eq le (ok c)
    have inc : allowed p c ≤ (observations p).comap (LinearMap.single M _ c) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,b,hr,rfl⟩
      exact generator p c r b hr
    rw [eq] at inc
    exact inc (rawImage p a c h)
  have total := (observations p).sum_mem (t := Finset.univ) fun c _ => each c
  simpa only [Finset.univ_sum_single] using total

variable (e : Fin orderF ≃ F) (z : Trial.Pool)
local notation "P" => (Trial.pointsOf e Trial.Domain.node (Trial.remaining z))
local notation "m" => (Trial.model e Trial.Domain.node z)

theorem accept (circle : (m).circle ≠ none) (scan : (m).scan ≠ none) (basis : StrictRank.basis e z)
    (four : StrictRank.four (blocks P)) (cols : passes P) (h : ¬indicator P) :
    StrictRank.check e Trial.Domain.node z = .inr (some z) := by
  have same : LinearMap.range ((m).pub.trace) = LinearMap.range (m).full := allTraces P cols h
  unfold StrictRank.check
  dsimp only
  rw [ite_eq_right circle,ite_eq_right scan,
    ite_eq_left (show StrictRank.basis e z ∧ StrictRank.four (m).joint from ⟨basis,four⟩),
    same,ite_eq_left rfl]

theorem remaining (circle : (m).circle ≠ none) (scan : (m).scan ≠ none) (basis : StrictRank.basis e z)
    (four : StrictRank.four (blocks P)) (cols : passes P)
    (stop : StrictRank.check e Trial.Domain.node z ≠ .inr (some z)) :
    indicator P ∧ Module.finrank M (span P) < dim P := by
  have flag := not_not.mp (mt (accept e z circle scan basis four cols) stop)
  exact ⟨flag,lt_of_not_ge fun h => (criterion P).mpr flag (compressed P h).2⟩

#print axioms rawMembership
#print axioms rawImage
#print axioms allTraces
#print axioms accept
#print axioms remaining
end V2.Coupling.R3.Lower7
