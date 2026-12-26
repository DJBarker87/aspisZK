import DenseFinish
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

abbrev LineHalf := Array Quintic 5#usize

def HalfOK (q : LineHalf) := CanonF (limb q 0) ∧ CanonF (limb q 1) ∧
  CanonF (limb q 2) ∧ CanonF (limb q 3) ∧ CanonF (limb q 4)

theorem five_writes (a b c d e : Quintic) (s t u v z : LineHalf)
    (ea : Array.update (Array.repeat 5#usize Quintic.ZERO) 0#usize a = Result.ok s)
    (eb : Array.update s 1#usize b = Result.ok t)
    (ec : Array.update t 2#usize c = Result.ok u)
    (ed : Array.update u 3#usize d = Result.ok v)
    (ee : Array.update v 4#usize e = Result.ok z) :
    z = five a b c d e := by
  change Result.ok (five a Quintic.ZERO Quintic.ZERO Quintic.ZERO Quintic.ZERO) = _ at ea
  rw [Result.ok.injEq] at ea
  subst s
  change Result.ok (five a b Quintic.ZERO Quintic.ZERO Quintic.ZERO) = _ at eb
  rw [Result.ok.injEq] at eb
  subst t
  change Result.ok (five a b c Quintic.ZERO Quintic.ZERO) = _ at ec
  rw [Result.ok.injEq] at ec
  subst u
  change Result.ok (five a b c d Quintic.ZERO) = _ at ed
  rw [Result.ok.injEq] at ed
  subst v
  change Result.ok (five a b c d e) = _ at ee
  exact Result.ok.injEq.mp ee |>.symm

theorem half_canonical {openings queries geo w line i out}
    (e : line_sums_half_g openings queries geo w line i = Result.ok out) : HalfOK out := by
  unfold line_sums_half_g at e
  obtain ⟨_,_,e⟩ := bind_result e
  obtain ⟨_,_,e⟩ := bind_result e
  obtain ⟨_,_,e⟩ := bind_result e
  obtain ⟨q0,f0,e⟩ := bind_result e
  obtain ⟨_,u0,e⟩ := bind_result e
  obtain ⟨_,_,e⟩ := bind_result e
  obtain ⟨q1,f1,e⟩ := bind_result e
  obtain ⟨_,u1,e⟩ := bind_result e
  obtain ⟨_,_,e⟩ := bind_result e
  obtain ⟨q2,f2,e⟩ := bind_result e
  obtain ⟨_,u2,e⟩ := bind_result e
  obtain ⟨_,_,e⟩ := bind_result e
  obtain ⟨q3,f3,e⟩ := bind_result e
  obtain ⟨_,u3,e⟩ := bind_result e
  obtain ⟨_,_,e⟩ := bind_result e
  obtain ⟨q4,f4,e⟩ := bind_result e
  rw [five_writes _ _ _ _ _ _ _ _ _ _ u0 u1 u2 u3 e]
  exact ⟨dense_canonical f0,dense_canonical f1,dense_canonical f2,dense_canonical f3,dense_canonical f4⟩

#print axioms five_writes
#print axioms half_canonical
end
end V2.Refine
