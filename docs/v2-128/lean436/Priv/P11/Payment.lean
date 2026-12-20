import Priv.P11.Guard
import Priv.P8.Computation

noncomputable section
namespace V2.ZK.StrictRank
open PMF LinearMap Module Honest Sound Sound.RO Sound.IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable (s : Payment.Statement) (p : Concrete.Points)
attribute [local irreducible] Concrete.blocks Trial.pointsOf Trial.remaining

theorem noPadding (y : (Concrete.blocks p).balanced Concrete.balance)
    (h : keep (Concrete.blocks p) Concrete.balance y = 0) :
    Trial.variationAt p y = 0 := by
  have pad (x : Payment.Point) (b : Fin 2) : Trial.padding p x b y = 0 := by
    simp only [Trial.padding,LinearMap.sum_apply,LinearMap.smul_apply,
      comp_apply,proj_apply,fst_apply,Submodule.subtype_apply]
    apply Finset.sum_eq_zero
    intro j _
    have z := congrFun h (⟨817*b.val+j.val,by omega⟩ : Fin 1634)
    change y.val.1 ⟨817*b.val+j.val,by omega⟩ = 0 at z
    rw [z,smul_zero]
  funext x
  simp only [Trial.variationAt,pi_apply,LinearMap.prod_apply,Function.prod,pad,Pi.zero_apply,Prod.mk_zero_zero]

theorem fullResponse (a : Trial.Fixed) (η : F) (test : four (Concrete.blocks p)) :
    let O := Concrete.blocks p
    let L := maskPart O Concrete.balance + η • Trial.slope p s a
    ∃ D : V F 270 →ₗ[F] O.balanced Concrete.balance,
      (∀ u, O.openings Concrete.balance (D u) = 0) ∧ finrank F (range (L.comp D)) = 270 := by
  have two : (2 : F) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using Payment.characteristic 2 (by decide) (by decide)
  obtain ⟨D,clear,fixed,unit⟩ := sectionD _ Concrete.balance Concrete.terminal two test
    (Concrete.spare_zero p) (Concrete.constant_unit p)
  refine ⟨D,clear,?_⟩
  rw [add_comp,smul_comp,unit]
  have z : (Trial.slope p s a).comp D = 0 := by
    apply LinearMap.ext
    intro u
    rw [comp_apply,Trial.slope,comp_apply,noPadding p _ (fixed u),map_zero,LinearMap.zero_apply]
  rw [z,smul_zero,add_zero]
  rw [LinearMap.range_id]
  simp [V]

variable (e : Fin orderF ≃ F) (node : Line₁ → M) (D : Geometry M F G)
  (f : Trial.Family s D) (v : ValidTrace (Payment.relation s D))
local notation "d" => Trial.model e node
local notation "priv" => data d (Payment.relation s D) (Trial.payment s e node D f) v

theorem good (i : Trial.Pool) (ok : basis e i) (test : four (d i).joint) (x : V M 8250) :
    Good (publicData d i) (priv i) x := by
  let a := f v x (Trial.remaining i)
  let u := Trial.pointsOf e node (Trial.remaining i)
  obtain ⟨rep,bal⟩ := Concrete.offsetLaw u (Concrete.helperPairOnto e node i ok) a.batch a.active
  simp only [Good,publicData,Honest.data,Trial.payment,Trial.model,Concrete.attempt,Tape.pub]
  exact ⟨rep,bal,fullResponse s (Trial.pointsOf e node (Trial.remaining i))
    (f v x (Trial.remaining i)) (value e 21 i.2) test⟩

theorem zeroLoss (i : Trial.Pool) :
    publicationLoss (publicData d) priv (check e node) i = 0 := by
  unfold publicationLoss
  cases h : check e node i with
  | inl => rfl
  | inr opt =>
    cases opt with
    | none => rfl
    | some j =>
      obtain ⟨_,ok,test,rfl⟩ := (publishes e node i j).mp h
      simp only [loss,avg,good s e node D f v i ok test,if_true,mul_zero,Finset.sum_const_zero]

#print axioms noPadding
#print axioms fullResponse
#print axioms good
#print axioms zeroLoss
end V2.ZK.StrictRank
