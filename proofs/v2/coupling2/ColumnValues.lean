import Columns
noncomputable section
namespace V2.Coupling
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

variable (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
local notation "D" => (H (List.ofFn p.bytes))

theorem columnValue (fp : p.fingerprints = pinnedFingerprints)
    (d : Slice U8) (c : Fin 3)
    (domain : ProverRefine2.bytes d.val = seedDomain ⟨2+c.val,by omega⟩)
    (j : Fin 1024) :
    let r : Fin 3072 := ⟨c.val*1024+j.val,by omega⟩
    colRowDraw (block ∘ H) (columnSeed H p s i d) j =
      PrivateDraws.pairRead Cost2.v2EquivF_comp
        (fun t => expansionWord H p D s (i,.inr (.inr (r,t)))) := by
  intro r
  let k : Fin 5 := ⟨2+c.val,by omega⟩
  have cEq : col r = k := by apply Fin.ext; dsimp [col,r,k]; omega
  have rowEq : r.val%1024 = j.val := by dsimp [r]; omega
  rw [source H p s i fp k (by dsimp [k]; omega) d domain]
  simp only [colRowDraw,Function.comp_apply,roundtrip,fRowKey0,fRowKey1,
    ← octets_value,pairValue,expansionWord,blockPrefix,suffix,cEq,rowEq,
    List.nil_append,List.append_assoc]
  rfl

#print axioms digitsEq
#print axioms pairValue
#print axioms columnValue
end V2.Coupling
