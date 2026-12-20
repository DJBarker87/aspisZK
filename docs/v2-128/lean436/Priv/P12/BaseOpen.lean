import Priv.P12.Public
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.IOP.Payment Sound.RO Hybrid Hybrid.Lazy Forest Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

def coeffs (t : IOP.Witness M) (c : Fin 27) : Column :=
  fun j => t c (Payment.number.symm j)

def position (i : Fin 21) (s : Fin 4) : Fin 119 := ⟨35+4*i.val+s.val,by omega⟩

theorem leafEntry (p : Concrete.Points) (i : Fin 21) (s k : Fin 4) (j : Fin 256) :
    Concrete.baseEntry p (position i s) (finProdFinEquiv (j,k)).val =
      if k = s then Concrete.line (p.node i) j.val 8 else 0 := by
  have val : (finProdFinEquiv (j,k)).val = 4*j.val+k.val := by simp [finProdFinEquiv]; omega
  simp only [Concrete.baseEntry,position,if_neg (by omega : ¬35+4*i.val+s.val < 35),
    Concrete.leaf,val,show (4*j.val+k.val)%4 = k.val by omega,
    show (35+4*i.val+s.val-35)%4 = s.val by omega,
    show (35+4*i.val+s.val-35)/4%21 = i.val by omega,
    show (4*j.val+k.val)/4 = j.val by omega,Fin.eta,Fin.val_inj]

theorem channels (p : Concrete.Points) (t : IOP.Witness M) (c : Fin 27) (u : Leaf)
    (i : Fin 21) (h : p.node i = 2*(Trial.Domain.factored u.val).1^2-1) (s : Fin 4) :
    Concrete.full p t c (position i s) = channel u (coeffs t c) s := by
  simp only [Concrete.full,Concrete.observe,LinearMap.pi_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 256) (n := 4)),Fintype.sum_prod_type]
  simp only [leafEntry,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,h]
  unfold channel
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  have eq : finProdFinEquiv (j,s) = (⟨4*j.val+s.val,by omega⟩ : Fin 1024) := by
    apply Fin.ext; simp [finProdFinEquiv]; omega
  rw [eq]; rfl

variable (e : Fin orderF ≃ F) (z : Trial.Pool) (u : Leaf)
local notation "pt" => Trial.pointsOf e Trial.Domain.node (Trial.remaining z)

def matchNode (i : Fin 21) := (pt).node i = 2*(Trial.Domain.factored u.val).1^2-1
def lookup := if h : ∃ i, matchNode e z u i then h.choose else (0 : Fin 21)

def opened (b : Base M) (c : Fin 27) (s : ℕ) :=
  let (x,y) := Trial.Domain.factored u.val
  let a := fun k => b c (position (lookup e z u) k)
  let v := y*a 1
  let w := x*a 2
  let r := x*y*a 3
  if s = 0 then a 0+v+w+r else if s = 1 then a 0-v+w-r
  else if s = 2 then a 0-v-w+r else a 0+v-w-r

theorem opens (q : Sound.Sample) (hq : chooseSet z.1.2 = some q)
    (j : Line₁) (hj : j ∈ q.val) (t : IOP.Witness M) (c : Fin 27) (s : ℕ) :
    opened e z (Exchange.line j) (Concrete.full (pt) t) c s =
    valueAt (Exchange.line j) (coeffs t c) s := by
  let a := Exchange.line j
  have ok : ∃ i, matchNode e z a i := by
    obtain ⟨i,hi⟩ := (IOP.order q).surjective ⟨j,hj⟩
    refine ⟨i,?_⟩
    simp only [matchNode,Trial.pointsOf,Trial.remaining,hq,Option.map_some,Option.getD_some,hi]
    rfl
  have m : matchNode e z a (lookup e z a) := by unfold lookup; rw [dif_pos ok]; exact ok.choose_spec
  have g := channels (pt) t c a (lookup e z a) m
  unfold a at g
  simp only [opened,valueAt,g]

#print axioms leafEntry
#print axioms channels
#print axioms opens
end V2.ZK.Campaign.Seeded.Online.Wire
