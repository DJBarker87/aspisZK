import Basis8
import Dual8
import Builder8
noncomputable section
namespace V2.Coupling.R3.Cert
open Aeneas Aeneas.Std AspisV2Prover aspis_core.field.quintic aspis_core.field.decic
open Sound Sound.RO Sound.RO.Exchange ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 270000

def reprF (x : F) : Quintic :=
  Builder.arr 5#usize (fun i => Builder.word (Payload.quinticBasis x i))

theorem atLimb (x : F) (i : Fin 5) :
    ProverRefine2.limb (reprF x) i.val = Builder.word (Payload.quinticBasis x i) := by
  rw [ProverRefine2.limb,reprF,Builder.valArr,List.getElem?_eq_getElem (by
    rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  rfl

theorem liftF (x : F) : CanonF (reprF x) ∧ absF (reprF x) = x := by
  have can (i : Fin 5) : CanonM31 (ProverRefine2.limb (reprF x) i.val) := by
    rw [atLimb]
    exact (Payload.quinticBasis x i).val_lt
  have eq (i : Fin 5) :
      absM31 (ProverRefine2.limb (reprF x) i.val) = Payload.quinticBasis x i := by
    rw [atLimb]
    exact ZMod.natCast_zmod_val (Payload.quinticBasis x i)
  refine ⟨⟨can 0,can 1,can 2,can 3,can 4⟩,?_⟩
  let c := Payload.quinticBasis x
  have h : (Payload.quinticBasis.symm c) = x := Equiv.symm_apply_apply _ _
  rw [Payload.quinticBasis,basis_value8] at h
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,Nat.reduceAdd,
    pow_one,Finset.univ_eq_empty,Finset.sum_empty,add_zero,← add_assoc] at h
  unfold absF
  change eval5 (absM31 (ProverRefine2.limb (reprF x) (0 : Fin 5).val))
    (absM31 (ProverRefine2.limb (reprF x) (1 : Fin 5).val))
    (absM31 (ProverRefine2.limb (reprF x) (2 : Fin 5).val))
    (absM31 (ProverRefine2.limb (reprF x) (3 : Fin 5).val))
    (absM31 (ProverRefine2.limb (reprF x) (4 : Fin 5).val)) = x
  rw [eq 0,eq 1,eq 2,eq 3,eq 4]
  exact h

def reprG (x : G) : Decic := ⟨reprF (decicBasis x).1,reprF (decicBasis x).2⟩

theorem liftG (x : G) : CanonG (reprG x) ∧ absG (reprG x) = x := by
  let c := decicBasis x
  refine ⟨⟨(liftF c.1).1,(liftF c.2).1⟩,?_⟩
  have h : decicBasis.symm c = x := Equiv.symm_apply_apply _ _
  rw [decicBasis,Equiv.symm_trans_apply,basis_value8] at h
  simp only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,mul_one,pow_one,
    Equiv.coe_fn_symm_mk,↓reduceIte,show (1 : Fin 2) ≠ 0 by decide] at h
  change algebraMap F G (absF (reprF c.1)) + AdjoinRoot.root (quadratic F) *
    algebraMap F G (absF (reprF c.2)) = x
  rw [(liftF _).2,(liftF _).2,mul_comm]
  exact h

def array64 (f : Series) := alloc.vec.Vec.from (List.ofFn (fun i : Fin 64 => reprG (f i.val)))
  (by rw [List.length_ofFn]; exact usize_max_ge_big _ (by decide))

theorem arraySpec (f g : Series) (eq : ∀ j < 64, f j = g j) : vector (array64 f) g := by
  unfold vector array64
  rw [alloc.vec.Vec.from_val]
  refine ⟨List.length_ofFn,fun j hj => ?_⟩
  rw [List.getElem_ofFn]
  rw [List.length_ofFn] at hj
  rw [← eq j hj]
  exact liftG _

def queries (s : Prefix) := Builder.arr 21#usize (fun i =>
  UScalar.ofNatCore (ty := .U32) (Exchange.line (lineAt s i)).val
    (lt_trans (Exchange.line (lineAt s i)).isLt (by decide)))

theorem order (s : Prefix) (i : Fin 21) :
    (Exchange.line (lineAt s i)).val =
      ((queries s).val[i.val]'(by rw [(queries s).property]; exact i.isLt)).val := by
  simp only [queries,Builder.valArr,List.getElem_ofFn]
  rfl

#print axioms liftF
#print axioms liftG
#print axioms arraySpec
#print axioms order
end V2.Coupling.R3.Cert
