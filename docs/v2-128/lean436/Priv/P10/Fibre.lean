import Priv.P10.Permutation

noncomputable section
namespace V2.ZK.Honest.Trial
open Sound Sound.RO PMF MvPolynomial Concrete.Fibre
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

/-- A single simultaneous specialisation suffices. The nodes need not
belong to the domain sampled by the prover. -/
theorem polynomial (p : Concrete.Points) (u : Nodes) (h : minors (atNodes p u)) :
    ∃ f : Poly, f ≠ 0 ∧ f.totalDegree ≤ 106845 ∧
      ∀ x, eval x f ≠ 0 → minors (atNodes p x) := by
  obtain ⟨t,ht,dt,et⟩ := witness (fun x => Concrete.traceMatrix (atNodes p x)) (trace p) u h.1
  obtain ⟨g,hg,dg,eg⟩ := witness (fun x => Concrete.helperMatrix (atNodes p x)) (Concrete.Fibre.helper p) u h.2.1
  obtain ⟨d,hd,dd,ed⟩ := witness (fun x => Concrete.maskW (atNodes p x)) (mask p) u h.2.2
  refine ⟨t*g*d,mul_ne_zero (mul_ne_zero ht hg) hd,?_,?_⟩
  · have a := totalDegree_mul t g
    have b := totalDegree_mul (t*g) d
    omega
  · intro x hx
    rw [map_mul,map_mul] at hx
    obtain ⟨ab,c⟩ := mul_ne_zero_iff.mp hx
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp ab
    exact ⟨et _ a,eg _ b,ed _ c⟩

variable (e : Fin orderF ≃ F)
local notation "node" => Domain.node
local notation "p" => (fun i => pointsOf e node (remaining i))
local notation "d" => model e node
local notation "μ" => uniformOfFintype Pool

theorem replaceScan (y : Lines.Other) (v w : ScanWords) :
    atNodes (p (Lines.apart.symm (v,y))) = atNodes (p (Lines.apart.symm (w,y))) := by
  funext x
  simp only [atNodes,pointsOf,pairAt,component,remaining,Lines.apart,Equiv.symm_trans_apply,
    Equiv.prodAssoc_symm_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,
    Equiv.prodComm_symm,Equiv.refl_symm]
  rfl

variable (t : MvPolynomial (Fin 65) M) (g b : MvPolynomial (Fin 18) F)
def specialisation :=
  ∀ i : Pool, (d i).circle ≠ none → eval (Sampling.coords e i) t ≠ 0 →
    eval (Sampling.draw e i) g ≠ 0 → eval (Sampling.draw e i) b ≠ 0 →
    ∃ u, minors (atNodes (p i) u)

theorem fibre (h : specialisation e t g b) (y : Lines.Other) :
    ∃ f : Poly, f ≠ 0 ∧ f.totalDegree ≤ 106845 ∧ ∀ v,
      residual e t g b (Lines.apart.symm (v,y)) → eval (Lines.values v) f = 0 := by
  by_cases ex : ∃ v, residual e t g b (Lines.apart.symm (v,y))
  · obtain ⟨v,hv⟩ := ex
    obtain ⟨u,good⟩ := h _ hv.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1
    obtain ⟨f,nz,deg,test⟩ := polynomial _ u good
    refine ⟨f,nz,deg,?_⟩
    intro w hw
    by_contra ne
    let i := Lines.apart.symm (w,y)
    have someSet : chooseSet i.1.2 ≠ none := hw.2.1
    obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp someSet
    obtain ⟨π,hπ⟩ := Lines.reorder e i q hq
    have alive := test (Lines.values w) ne
    rw [replaceScan e y v w] at alive
    have eq : Lines.values w = (p i).node ∘ π := funext hπ
    rw [eq] at alive
    exact hw.2.2.2.2.2 (transfer π (p i) alive)
  · exact ⟨1,one_ne_zero,by rw [totalDegree_one]; decide,
      fun w hw => (ex ⟨w,hw⟩).elim⟩

theorem fromSpecialisation
    (ht : t ≠ 0) (dt : t.totalDegree ≤ 15870)
    (hg : g ≠ 0) (dg : g.totalDegree ≤ 47770)
    (hb : b ≠ 0) (db : b.totalDegree ≤ 70386)
    (h : specialisation e t g b) :
    9387089/10000000 < chance μ (fun i => guard d i = .inr (some i)) ∧
    yes (retry μ (guard d) noPublication 8 []) < 1992/10^13 := by
  apply fromPolynomials e t g b ht dt hg dg hb db
  intro y
  obtain ⟨f,z,a,c⟩ := fibre e t g b h y
  exact ⟨f,z,a.trans (by decide),c⟩

#print axioms polynomial
#print axioms replaceScan
#print axioms fibre
#print axioms fromSpecialisation
end V2.ZK.Honest.Trial
