import P6.Guard
import P5.Basis

noncomputable section
namespace V2.ZK.Honest.Trial
open V2.Sound V2.Sound.RO PMF
open scoped Classical V2.Sound.Concrete

abbrev Pool := Words (Draws 22)
abbrev Side := Triple × ScanWords
abbrev Rest := Side × ({i : Fin 22 // i ≠ 21} → Digest)

def remaining (w : Pool) : Rest := (w.1,other 21 w.2)

def helperIndex : Fin 4 ↪ Fin 22 :=
  ⟨fun i => ⟨15+i.val,by omega⟩,fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

local notation "μ" => uniformOfFintype Pool

theorem sections {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (P : X × Y → Prop) {b : ℝ}
    (h : ∀ x, chance (uniformOfFintype Y) (fun y => P (x,y)) ≤ b) :
    chance (uniformOfFintype (X × Y)) P ≤ b := by
  have sum : ∑ x, ((uniformOfFintype X) x).toReal * b = b := by
    rw [← Finset.sum_mul,mass,one_mul]
  refine le_trans ?_ sum.le
  unfold chance avg
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  apply le_trans _ (mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg)
  unfold chance avg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  simp only [uniformOfFintype_apply,Fintype.card_prod,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,Nat.cast_mul,ENNReal.toReal_mul,mul_inv, mul_assoc,le_refl]

variable (e : Fin orderF ≃ F)
def helpers : Helpers μ F (V2.Sound.atom : ℝ) where
  x w := value e (helperIndex 0) w.2
  y w := value e (helperIndex 1) w.2
  z w := value e (helperIndex 2) w.2
  w a := value e (helperIndex 3) a.2
  first := sections _ fun _ => (pairDraws e helperIndex).first
  last g := sections _ fun _ => (pairDraws e helperIndex).last g

theorem eta (g : Rest → F) :
    chance μ (fun i => g (remaining i) = value e 21 i.2) ≤ atom radix orderF :=
  sections _ fun x => fresh e 21 (fun y => g (x,y))

def component (r : Rest) (j : Fin 21) :=
  reduce e (r.2 ⟨j.castSucc,by change j.castSucc ≠ Fin.last 21; exact Fin.castSucc_ne_last j⟩)

def pairAt (r : Rest) (j : Fin 10) : G :=
  let k := 2*j.val+1
  algebraMap F G (component e r ⟨k,by unfold k; omega⟩) +
    AdjoinRoot.root (quadratic F) * algebraMap F G (component e r ⟨k+1,by unfold k; omega⟩)

variable (node : Line₁ → M)

/-- Ignore the point fields on either abort. The order of the chosen
subset only permutes the four-row groups in the query observations. -/
def pointsOf (r : Rest) : V2.ZK.Concrete.Points where
  x i := component e r ⟨i.val,by omega⟩
  t i := ((circles e r.1.1).map (fun t => (t i).val)).getD 0
  node i := ((chooseSet r.1.2).map (fun q => node (IOP.order q i).val)).getD 0
  kappa := component e r 10
  alpha := pairAt e r 5
  beta := pairAt e r 6
  g i := pairAt e r ⟨7+i.val,by omega⟩

def model (w : Pool) := V2.ZK.Concrete.attempt (pointsOf e node (remaining w))
  (circles e w.1.1) (chooseSet w.1.2)

theorem etaHidden (a b : Pool) (same : remaining a = remaining b) :
    model e node a = model e node b := by
  have h : a.1 = b.1 := congrArg (fun x : Rest => x.1) same
  rw [model,model,h,same]

theorem helperPair (w : Pool) :
    (pointsOf e node (remaining w)).g 0 =
      algebraMap F G ((helpers e).x w) + AdjoinRoot.root (quadratic F) * algebraMap F G ((helpers e).y w) ∧
    (pointsOf e node (remaining w)).g 1 =
      algebraMap F G ((helpers e).z w) + AdjoinRoot.root (quadratic F) * algebraMap F G ((helpers e).w w) :=
  ⟨rfl,rfl⟩

#print axioms sections
#print axioms helpers
#print axioms eta
#print axioms etaHidden
#print axioms helperPair
end V2.ZK.Honest.Trial
