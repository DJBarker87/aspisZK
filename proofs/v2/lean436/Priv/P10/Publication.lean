import Priv.P10.Clearing

noncomputable section
namespace V2.ZK.Honest.Trial
open Sound Sound.RO PMF Concrete.Fibre MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

def fixedNodes : Nodes := fun i => 101 + (i.val : M)
variable (e : Fin orderF ≃ F)
local notation "μ" => uniformOfFintype Pool
local notation "d" => model e Domain.node
def circleOK (i : Pool) := (d i).circle ≠ none
def fixedPoints (i : Pool) := atNodes (pointsOf e Domain.node (remaining i)) fixedNodes

abbrev TraceData := Cleared (circleOK e) (Sampling.coords e) (Concrete.traceMatrix ∘ fixedPoints e) 119 15870
abbrev HelperData := Cleared (circleOK e) (Sampling.draw e) (Concrete.helperMatrix ∘ fixedPoints e) 209 47770
abbrev MaskData := Cleared (circleOK e) (Sampling.draw e) (Concrete.maskW ∘ fixedPoints e) 91 70386

attribute [local irreducible] Concrete.traceMatrix Concrete.helperMatrix Concrete.maskW

variable (T : TraceData e) (H : HelperData e) (B : MaskData e)
include T H B
theorem certificates :
    ∃ (t : MvPolynomial (Fin 65) M) (g b : MvPolynomial (Fin 18) F),
      t ≠ 0 ∧ t.totalDegree ≤ 15870 ∧ g ≠ 0 ∧ g.totalDegree ≤ 47770 ∧
      b ≠ 0 ∧ b.totalDegree ≤ 70386 ∧ specialisation e t g b := by
  obtain ⟨t,ht,dt,st⟩ := screen T
  obtain ⟨g,hg,dg,sg⟩ := screen H
  obtain ⟨b,hb,db,sb⟩ := screen B
  exact ⟨t,g,b,ht,dt,hg,dg,hb,db,fun i c a h z =>
    ⟨fixedNodes,st i c a,sg i c h,sb i c z⟩⟩

theorem fromRows :
    9387089/10000000 < chance μ (fun i => guard d i = .inr (some i)) ∧
    yes (retry μ (guard d) noPublication 8 []) < 1992/10^13 := by
  obtain ⟨t,g,b,ht,dt,hg,dg,hb,db,sp⟩ := certificates e T H B
  exact fromSpecialisation e t g b ht dt hg dg hb db sp

#print axioms certificates
#print axioms fromRows
end V2.ZK.Honest.Trial
