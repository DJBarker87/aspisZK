import Loop8
import Replay7
import Witness7

noncomputable section
namespace V2.Coupling.R3.Cert
open Sound Sound.RO Sound.RO.Exchange ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def pack (x : G) : Bytes :=
  (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).1 i).val)).flatten ++
  (List.ofFn (fun i : Fin 5 => le32 (Payload.quinticBasis (decicBasis x).2 i).val)).flatten

private theorem component (x : G) (i : Fin 2) :
    Fibre.Four.component i.val x = (if i = 0 then (decicBasis x).1 else (decicBasis x).2) := by
  have lt : i.val < (AdjoinRoot.powerBasis field_tower.1.ne_zero).dim := by
    rw [AdjoinRoot.powerBasis_dim,Sound.quadratic,Polynomial.natDegree_sub_C,Polynomial.natDegree_X_pow]
    exact i.isLt
  rw [Fibre.Four.componentValue,coord,dite_eq_left lt]
  fin_cases i <;> rfl

theorem pair (f : ℕ → G) :
    (List.ofFn fun k : Fin 20 => le32 (Wire.limb k.val (f (k.val/10))).val).flatten =
      pack (f 0) ++ pack (f 1) := by
  have lo (x : G) : Fibre.Four.component 0 x = (decicBasis x).1 := component x 0
  have hi (x : G) : Fibre.Four.component 1 x = (decicBasis x).2 := component x 1
  simp only [pack,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
    Fin.val_succ,Fin.val_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Wire.limb,LinearMap.comp_apply,LinearMap.restrictScalars_apply,lo,hi,Fibre.Base.component,
    List.append_assoc,List.append_nil]
  rfl

abbrev Series := ℕ → G
def msg (k : ℕ) (f g : Series) :=
  pack (∑ j ∈ Finset.range (32/2^k), f (2*j) * g (2*j)) ++
  pack (∑ j ∈ Finset.range (32/2^k), (f (2*j+1)-f (2*j)) * (g (2*j+1)-g (2*j)))

local notation "e₀" => Cost2.v2EquivF_comp
def mix (x : Prefix) (v : Concrete.Dependence.Y) (k : ℕ) :=
  let z := challenges x
  let p := points e₀ z
  msg k (reducePairs e₀ x (foldedMessage v) k) (reducePairs e₀ x (dualVector p z e₀ x) k)

theorem frames (x : Prefix) (v : Concrete.Dependence.Y) (k : ℕ) :
    (List.ofFn fun i : Fin 20 => le32 (Wire.limb i.val
      (wide (points e₀ (challenges x)) (challenges x) e₀ x v (50+k) (i.val/10))).val).flatten =
    mix x v k := by
  rw [pair (fun j => wide _ _ _ _ _ _ j)]
  simp only [wide,show 50+k ≠ 32 by omega,show 50+k ≠ 33 by omega,show 50+k ≠ 34 by omega,
    show 50+k ≠ 49 by omega,ite_false,Nat.add_sub_cancel_left,certificateAt,ite_true,
    one_ne_zero]
  rfl

private theorem changeSize {m n : ℕ} [NeZero m] [NeZero n] (a : Fin n ≃ F)
    (eq : m = n) (d : Digest) : RO.reduce a d = RO.reduce ((finCongr eq).trans a) d := by
  subst m
  rfl

theorem draw (d : Digest) : RO.reduce sampleBasis d = RO.reduce e₀ d := by
  rw [FieldOrder.digitsEq]
  exact changeSize _ Cost2.orderF_eq_p5 d

#print axioms pair
#print axioms frames
#print axioms draw
end V2.Coupling.R3.Cert
