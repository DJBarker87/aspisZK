import Priv.P9.Projection
import Priv.P8.Publication

noncomputable section
namespace V2.ZK.Concrete.Dependence
open Sound LinearMap Module
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

variable (p : Points)

theorem injective : Function.Injective (project p) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro y h
  apply Subtype.ext
  funext i
  change y.val i = 0
  suffices zero : read i.val y.val = 0 by
    simpa only [read,proj_apply,Nat.mod_eq_of_lt i.isLt,Fin.eta] using zero
  by_cases a : i.val < 8 ∨ 92 ≤ i.val ∧ i.val < 156
  · exact fixed h _ a
  by_cases b : i.val < 92
  · let q : Fin 21 := ⟨(i.val-8)/4,by omega⟩
    have eq : i.val = orig q ((i.val-8)%4) := by unfold orig q; simp; omega
    rw [eq]
    exact (channels h q _ (by omega)).1
  by_cases c : i.val < 240
  · let q : Fin 21 := ⟨(i.val-156)/4,by omega⟩
    have eq : i.val = chan q ((i.val-156)%4) := by unfold chan q; simp; omega
    rw [eq]
    exact (channels h q _ (by omega)).2
  let d := (i.val-240)/2
  have hd : d < 7 := by unfold d; omega
  rcases (show i.val = C d ∨ i.val = E d by unfold C E d; omega) with he|he
  · rw [he]; exact firstZero h d hd
  · rw [he]; exact secondZero h d hd

theorem unrestrictedUpper : (unrestricted p).rank ≤ 209 := by
  have dim := Submodule.finrank_le (LinearMap.range (project p))
  rw [finrank_range_of_inj (injective p),Module.finrank_pi,Fintype.card_fin] at dim
  exact dim

theorem interval (onto : Function.Surjective (basisPair p))
    (h : 209 ≤ (helperMatrix p).rank) (d : 91 ≤ (maskW p).rank) :
    509 ≤ finrank F (LinearMap.range (blocks p).spare) ∧ (jointMatrix p).rank ≤ 510 ∧
    (blocks p).Pass :=
  rankInterval p onto h d (unrestrictedUpper p)

theorem certified (t : (traceMatrix p).rank = 119)
    (h : 209 ≤ (helperMatrix p).rank) (d : 91 ≤ (maskW p).rank) :
    Honest.Trial.ranks p :=
  ⟨t,h,d,unrestrictedUpper p⟩

#print axioms injective
#print axioms unrestrictedUpper
#print axioms interval
#print axioms certified
end V2.ZK.Concrete.Dependence
