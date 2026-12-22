import Codec8
import Suffix8
noncomputable section
namespace V2.Coupling.R3.Cert
open Aeneas Aeneas.Std AspisV2Prover aspis_core.field.decic
open Sound Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine4
open Publication7 ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000
attribute [local irreducible] Wire.points Wire.foldedMessage MultiRho3.logOf
  Online.next time realArith Online.replies root stops
local notation "e₀" => Cost2.v2EquivF_comp

private theorem single (z : G) :
    (List.ofFn fun k : Fin 10 => le32 (Wire.limb k.val z).val).flatten = pack z := by
  have comp (i : Fin 2) : Fibre.Four.component i.val z =
      if i = 0 then (decicBasis z).1 else (decicBasis z).2 := by
    have lt : i.val < (AdjoinRoot.powerBasis field_tower.1.ne_zero).dim := by
      rw [AdjoinRoot.powerBasis_dim,Sound.quadratic,Polynomial.natDegree_sub_C,Polynomial.natDegree_X_pow]
      exact i.isLt
    rw [Fibre.Four.componentValue,coord,dite_eq_left lt]
    fin_cases i <;> rfl
  have lo : Fibre.Four.component 0 z = (decicBasis z).1 := comp 0
  have hi : Fibre.Four.component 1 z = (decicBasis z).2 := comp 1
  simp only [pack,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
    Fin.val_succ,Fin.val_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Wire.limb,LinearMap.comp_apply,LinearMap.restrictScalars_apply,lo,hi,Fibre.Base.component,
    List.append_assoc,List.append_nil]
  rfl

theorem group (f : Series) :
    (List.ofFn fun k : Fin (64*10) => le32 (Wire.limb k.val (f (k.val/10))).val).flatten =
      ((array64 f).val.map decicBytes).flatten := by
  rw [List.ofFn_mul,List.flatten_flatten,List.map_ofFn,array64,alloc.vec.Vec.from_val,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply]
  rw [pairBytes,← single]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have e : (i.val*10+j.val)/10 = i.val := by omega
  have l : Wire.limb (i.val*10+j.val) = Wire.limb j.val := by
    unfold Wire.limb
    simp only [show (i.val*10+j.val)%5 = j.val%5 by omega,
      show (i.val*10+j.val)/5%2 = j.val/5%2 by omega]
  rw [l,e]

variable (a : Online.Input) (t : IOP.Witness M) (act : ActiveFn)
  (w : Coins) (H : MultiRho3.Hash) (l : Log) (i : Fin 8)
local notation "C" => (req a t act)
local notation "x" => (replies l i)
local notation "v₀" => (observation t act (w.expansion i) x)
variable (ok : ValidPayment a t act)
  (hist : ∀ j, ∃ u : Log, (∀ b, time b < time j → u b = l b) ∧
    l j = (Online.next e₀ (req a t act) w u j).map (fun b => (b,H b)))
  (hl : live e₀ w l i) (win : verdict e₀ l i = .inr (some (challenges (replies l i))))

include hist hl win ok in
theorem frame204 :
    Wire.frame l i 204 38 = ((array64 (foldedMessage v₀)).val.map decicBytes).flatten := by
  let m : Fin 245 := Fin.ofNat 245 204
  have op : ∀ s, operation s m.val = .absorb 34 := fun _ => rfl
  have sh : Exchange.shape 34 = some ([],2560) := rfl
  obtain ⟨u,hp,h⟩ := earlier a t act w H l i hist hl win m (fun s => by rw [op]; nofun)
  have ready := needed_of_won e₀ w l i hl win 224
  have eq : Online.words C w u i 34 640 = Online.words C w l i 34 640 := by
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext k
    have loc : m.val = locateRow 34 ∧ 34 ≤ 55 := by unfold m; decide
    exact congrArg (fun z : M => le32 z.val) (realArith_body_causal e₀ a t act ok
      (w.expansion i) sh loc (by decide) (fun j hj _ => hp j hj)
      (fun _ => ready.2.2.1 (by decide)) (fun _ => ready.2.2.2.1 (by decide)) k.val k.isLt)
  unfold readAt at h
  rw [Wire.frame,Wire.keyAt,h]
  unfold Online.transcript
  dsimp only
  rw [op]
  dsimp only
  rw [sh]
  have len (d : Digest) : (octets d ++ [(0 : UInt8),(160+34).toUInt8] ++ ([] : Bytes) ++ le32 2560).length = 38 := by
    simp only [List.length_append,octets,List.length_ofFn,le32,List.length_cons,List.length_nil]
  have drop (d : Digest) (b : Bytes) :
      (octets d ++ [(0 : UInt8),(160+34).toUInt8] ++ ([] : Bytes) ++ le32 2560 ++ b).drop 38 = b := by
    rw [← len d,List.drop_left]
  simp only [Option.map_some,Option.getD_some,drop,Online.body,show 34 ≠ 4 by decide,
    show 34 ≠ 31 by decide,show 34 ≠ 33 by decide,ite_false,show 2560/4 = 640 from rfl,eq]
  rw [← group]
  simp only [Online.words,req,realArith,show ¬34 ≤ 30 by decide,ite_false,wide,
    show 34 ≠ 32 by decide,show 34 ≠ 33 by decide,ite_true,observation]

#print axioms group
#print axioms frame204
end V2.Coupling.R3.Cert
