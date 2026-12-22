import Priv3.RunningPrivacy
noncomputable section
namespace V2.Coupling.Game12
open ZK3 ZK3.Hybrid.Lazy
set_option autoImplicit false

variable {K V : Type} [Fintype K]

def retain (law : PMF K) (view : K → PMF V) :=
  law.bind fun x => (view x).map fun y => (x,y)

-- Equivalence needs quantification over all key laws in the reverse direction.
theorem fixedIff (left right : K → PMF V) (d : ℝ) :
    (∀ k, Close (left k) (right k) d) ↔
    (∀ μ, Close (retain μ left) (retain μ right) d) := by
  constructor
  · intro h μ
    apply PrivateDraws.constant
    intro k t
    simp only [PMF.bind_map]
    exact h k (fun y => t (k,y))
  · intro h k t
    have z := h (PMF.pure k) (fun y => t y.2)
    simpa only [retain,PMF.pure_bind,PMF.bind_map,Function.comp_def] using z

theorem forget (law : PMF K) (view : K → PMF V) :
    (retain law view).map Prod.snd = law.bind view := by
  simp only [retain,PMF.map_bind,PMF.map_comp,Function.comp_def,show (fun y : V => y) = id from rfl,PMF.map_id]

#print axioms fixedIff
#print axioms forget
end V2.Coupling.Game12
