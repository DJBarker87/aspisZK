import FieldOrder
import Cost2.Decode
import MaskSampler
noncomputable section
namespace V2.Coupling.R3.FieldOrder
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ZK3.Hybrid.Lazy MultiRho3
open Forest.Derivation.Extended.Schedule ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

theorem digitsEq : sampleBasis = Cost2.f5EquivFin.trans Cost2.f5EquivF := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro x
  apply Fin.ext
  change (finFunctionFinEquiv (n := 5) (m := p)
    (fun i => (ZMod.finEquiv p).symm (Payload.quinticBasis x i))).val =
      Cost2.f5ToBaseP (Cost.F5.fromF x)
  rw [finFunctionFinEquiv_apply]
  let d := fun i : Fin 5 => (Payload.quinticBasis x i).val
  change (∑ i : Fin 5, d i * p ^ i.val) =
    d 0 + p * (d 1 + p * (d 2 + p * (d 3 + p * d 4)))
  rw [Fin.sum_univ_five]
  change d 0 * p^0 + d 1 * p^1 + d 2 * p^2 + d 3 * p^3 + d 4 * p^4 = _
  ring

private theorem changeSize {m n : ℕ} [NeZero m] [NeZero n] (a : Fin n ≃ F)
    (eq : m = n) (x y : Digest) :
    ZK.Hybrid.Lazy.samplePair a (x,y) =
      ZK3.Hybrid.Lazy.samplePair ((finCongr eq).trans a) (x,y) := by
  subst m
  rfl

theorem pairValue (x y : Digest) :
    ZK.Hybrid.Lazy.samplePair sampleBasis (x,y) =
      ZK3.Hybrid.Lazy.samplePair Cost2.v2EquivF_comp (x,y) := by
  rw [digitsEq]
  exact changeSize _ Cost2.orderF_eq_p5 x y

open ZK3.Concrete Wire.Joint

variable (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
local notation "D" => (H (List.ofFn p.bytes))
local notation "raw" => (fun j => expansionWord H p D s (i,j))
local notation "mapped" => (layout raw)
local notation "e₀" => Cost2.v2EquivF_comp

def drawAt (j : Fin 3072) : Option F :=
  colRowDraw (block ∘ H) (block (expandSeed H p D s (i,Forest.Derivation.Extended.Schedule.col j)))
    ⟨j.val%1024,by omega⟩

theorem rowValue (j : Fin 3072) :
    drawAt H p s i j = PrivateDraws.pairRead e₀ ((Forest.tapes raw).2.2 j) := by
  change _ = PrivateDraws.pairRead e₀ (fun t => expansionWord H p D s (i,.inr (.inr (j,t))))
  simp only [drawAt,colRowDraw,Function.comp_apply,roundtrip,fRowKey0,fRowKey1,
    ← octets_value,pairValue,expansionWord,blockPrefix,suffix,List.nil_append,List.append_assoc]
  rfl

theorem allRows (ok : usable e₀ mapped) (j : Fin 3072) :
    (drawAt H p s i j).isSome := by
  rw [rowValue]
  have hit := ((sameTest e₀ raw).mp ok).2.2 j
  simp only [aligned,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply] at hit
  exact hit

theorem orderedValue (ok : usable e₀ mapped) (j : Fin 3072) (small : j.val < 2646) :
    drawAt H p s i (fieldSite j) = some (Ydraw e₀ mapped j) := by
  have hit := allRows H p s i ok (fieldSite j)
  rw [rowValue] at hit ⊢
  rw [Ydraw,fields raw j small]
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hit
  rw [hv]; rfl

theorem spare (ok : usable e₀ mapped) (k : Fin 2366) :
    drawAt H p s i (logical (spareCol k)) =
      some ((PrivateDraws.take (Ydraw e₀ mapped)).1 k) := by
  change _ = some (Ydraw e₀ mapped ⟨k.val,by omega⟩)
  have h := orderedValue H p s i ok ⟨k.val,by omega⟩ (by dsimp; omega)
  simpa only [fieldSite,dite_eq_left k.isLt,Fin.eta,PrivateDraws.take,LinearMap.prod_apply,
    LinearMap.pi_apply,LinearMap.proj_apply] using h

theorem selectedValue (ok : usable e₀ mapped) (k : Fin 280) :
    drawAt H p s i (logical (maskCol k)) =
      some ((PrivateDraws.take (Ydraw e₀ mapped)).2 k) := by
  change _ = some (Ydraw e₀ mapped ⟨2366+k.val,by omega⟩)
  have h := orderedValue H p s i ok ⟨2366+k.val,by omega⟩ (by dsimp; omega)
  simpa only [fieldSite,dite_eq_right (show ¬2366+k.val < 2366 by omega),
    dite_eq_left (show 2366+k.val < 2646 by omega),Nat.add_sub_cancel_left,
    Fin.eta,PrivateDraws.take,LinearMap.prod_apply,LinearMap.pi_apply,LinearMap.proj_apply] using h

theorem firstConstant : (logical (maskCol 270)).val = 2048 + 1 ∧
    (2366 + 270 : ℕ) = 2048 + 588 := ⟨rfl,rfl⟩

#print axioms allRows
#print axioms spare
#print axioms selectedValue
#print axioms firstConstant
end V2.Coupling.R3.FieldOrder
