import Scalars14
import Digest14_82
import Digest14_83
import AttemptFacts6

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover11.Arith V2.Prover12 V2.Prover14.Frames
open aspis_core.field.quintic f5w24_verify
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def atZ (i : Fin 3) := recorded.z.val[i.val]'(by rw [recorded.z.property]; exact i.isLt)

def onPoint (x : Quintic) (u : QuinticCirclePoint) :=
  let t := raw x
  let s := fMul t t
  fMul (raw u.x) (fAdd s fOne) = fSub fOne s ∧
  fMul (raw u.y) (fAdd s fOne) = fAdd t t

theorem point_condition {x : Quintic} {u : QuinticCirclePoint}
    (cx : CanonF u.x) (cy : CanonF u.y) (h : onPoint x u) : OnCircleF (absF x) u := by
  have one : evalF fOne = 1 := by simp [evalF,fOne,eval5]
  have eval (a : Quintic) : evalF (raw a) = absF a := rfl
  have ex := congrArg evalF h.1
  have ey := congrArg evalF h.2
  simp only [evalF_fMul,evalF_fAdd,evalF_fSub,one,eval,← sq] at ex ey
  exact ⟨cx,cy,(eq_div_iff (f_sq_add_one_ne_zero _)).mpr ex,
    (eq_div_iff (f_sq_add_one_ne_zero _)).mpr ey⟩

def param0 := Array.make 5#usize [383338625#u32,525796037#u32,1797402456#u32,1409157333#u32,527803495#u32]
def param1 := Array.make 5#usize [2069470668#u32,295749441#u32,2009351193#u32,663954367#u32,1050753888#u32]
def param2 := Array.make 5#usize [302673777#u32,1796578525#u32,1041874577#u32,73553712#u32,179348725#u32]

theorem at_zero (k : U8) (b : Block) (x : Quintic) (i : Fin 3)
    (hb : sha256Real (oodAttemptKey d82 k 0) = b) (hx : asF b = raw x)
    (cx : CanonF x) (nx : ¬ UpperZero x) (h : onPoint x (atZ i)) :
    oodParam sha256Real d82 k 0 ∉ Record.excluded ∧
      OnCircleF (oodParam sha256Real d82 k 0) (atZ i) := by
  rw [oodParam,hb,scalar_eq hx]
  exact ⟨mt (upperZero_iff_excluded x cx).mpr nx,point_condition (can.z i).1 (can.z i).2 h⟩

theorem unique_first (k : U8) (i : Fin 3)
    (h : oodParam sha256Real d82 k 0 ∉ Record.excluded ∧
      OnCircleF (oodParam sha256Real d82 k 0) (atZ i)) :
    ¬ oodMiss sha256Real d82 k 0 16 ∧
      ∀ u a, oodFirst sha256Real d82 k 0 a u → a = 0#u8 ∧ u = atZ i := by
  refine ⟨fun m => h.1 (m 0 le_rfl (by decide)),?_⟩
  intro u a first
  have e : a.val = 0 := Nat.eq_zero_of_not_pos (fun lt => h.1 (first.2.2.1 0 le_rfl lt))
  refine ⟨UScalar.val_eq_imp _ _ e,?_⟩
  have p := first.2.2.2.2
  rw [e] at p
  have ex := absF_injective p.1 h.2.1 (p.2.2.1.trans h.2.2.2.1.symm)
  have ey := absF_injective p.2.1 h.2.2.1 (p.2.2.2.trans h.2.2.2.2.symm)
  exact congrArg₂ QuinticCirclePoint.mk ex ey

theorem distinct : distinctCirclePts (atZ 0) (atZ 1) (atZ 2) := by
  unfold distinctCirclePts sameCirclePt
  decide +kernel

theorem sample (s : Slice U8) (h : bytes s.val = sumcheckPart27) :
    sample_ood_f_simul realHash d81 s () = Result.ok (some (recorded.z,d86)) := by
  have p := sample_ood_f_simul_refines realHash () sha256Real (pureDigest32_spec _) optionTry_ok d81 s
  dsimp only at p
  rw [oodRow27Key,h,hash82] at p
  have a0 := unique_first 0#u8 0 (at_zero _ d83 param0 _ hash83
    (by decide +kernel) (by unfold CanonF CanonM31; decide +kernel)
    (by unfold UpperZero; decide +kernel) (by unfold onPoint; decide +kernel))
  obtain ⟨u0,c0,hu0,p⟩ := p.resolve_left (fun e => a0.1 e.1)
  obtain ⟨rfl,rfl⟩ := a0.2 _ _ hu0
  have a1 := unique_first 1#u8 1 (at_zero _ d84 param1 _ hash84
    (by decide +kernel) (by unfold CanonF CanonM31; decide +kernel)
    (by unfold UpperZero; decide +kernel) (by unfold onPoint; decide +kernel))
  obtain ⟨u1,c1,hu1,p⟩ := p.resolve_left (fun e => a1.1 e.1)
  obtain ⟨rfl,rfl⟩ := a1.2 _ _ hu1
  have a2 := unique_first 2#u8 2 (at_zero _ d85 param2 _ hash85
    (by decide +kernel) (by unfold CanonF CanonM31; decide +kernel)
    (by unfold UpperZero; decide +kernel) (by unfold onPoint; decide +kernel))
  obtain ⟨u2,c2,hu2,p⟩ := p.resolve_left (fun e => a2.1 e.1)
  obtain ⟨rfl,rfl⟩ := a2.2 _ _ hu2
  have es : sha256Real (oodStateKey d82 0#u8 0#u8 0#u8) = d86 := hash86
  rw [if_pos distinct,es] at p
  exact p

#print axioms point_condition
#print axioms sample
end
end V2.Prover14.Opening
