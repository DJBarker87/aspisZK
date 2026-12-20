import MixBounds
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

namespace Mixing

def mixW (p q r s : Quintic) (j : ℕ) : W :=
  let a := liftW p
  let b := liftW q
  let c := liftW r
  let d := liftW s
  let u := addW a b
  let v := addW c d
  let h := addW u v
  match j with
  | 0 => addW (addW h b) u
  | 1 => addW (addW h b) (twice c)
  | 2 => addW (addW h d) v
  | _ => addW (addW h d) (twice a)

def mixF (z : Vector24) (i : ℕ) :=
  let j := 4*(i/4)
  let a := z j
  let b := z (j+1)
  let c := z (j+2)
  let d := z (j+3)
  match i%4 with
  | 0 => 2*a+3*b+c+d
  | 1 => a+2*b+3*c+d
  | 2 => a+b+2*c+3*d
  | _ => 3*a+b+c+2*d

theorem mix_good {p q r s : Quintic} {z : Vector24} {g : ℕ}
    (hp : CanonF p) (hq : CanonF q) (hr : CanonF r) (hs : CanonF s)
    (ep : absF p = z (4*g)) (eq : absF q = z (4*g+1))
    (er : absF r = z (4*g+2)) (es : absF s = z (4*g+3))
    (j : ℕ) (hj : j < 4) : Good (mixW p q r s j) 7 (mixF z (4*g+j)) := by
  have a := lifted hp
  have b := lifted hq
  have c := lifted hr
  have d := lifted hs
  have u := added a b (by decide)
  have v := added c d (by decide)
  have h := added u v (by decide)
  have l := added h b (by decide)
  have t := added h d (by decide)
  unfold mixF
  rw [show (4*g+j)/4 = g by omega,show (4*g+j)%4 = j by omega]
  interval_cases j
  · have e := added l u (by decide)
    rw [ep,eq,er,es] at e
    refine ⟨e.1,e.2.trans ?_⟩
    change _ = 2*z (4*g)+3*z (4*g+1)+z (4*g+2)+z (4*g+3)
    ring
  · have e := added l (doubled c) (by decide)
    rw [ep,eq,er,es] at e
    refine ⟨e.1,e.2.trans ?_⟩
    change _ = z (4*g)+2*z (4*g+1)+3*z (4*g+2)+z (4*g+3)
    ring
  · have e := added t v (by decide)
    rw [ep,eq,er,es] at e
    refine ⟨e.1,e.2.trans ?_⟩
    change _ = z (4*g)+z (4*g+1)+2*z (4*g+2)+3*z (4*g+3)
    ring
  · have e := added t (doubled a) (by decide)
    rw [ep,eq,er,es] at e
    refine ⟨e.1,e.2.trans ?_⟩
    change _ = 3*z (4*g)+z (4*g+1)+z (4*g+2)+2*z (4*g+3)
    ring

#print axioms mix_good
end Mixing
end
end V2.Refine
