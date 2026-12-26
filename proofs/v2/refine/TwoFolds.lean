import FoldWindows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

open Polynomial
local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩
open scoped Classical

def foldedClaim (x : Bytes) (b u v : G) : G :=
  let a := (foldRound (slice x 9880 240) b).val.eval u
  (foldRound ((slice x 10120 272).drop 32) a).val.eval v

theorem two_folds {b : Slice U8} {p : PreparedF5W24} {g : BatchValues} {msg : Slice U8}
    {claim rhs : Decic} {geo : QueryGeometryF5} {cert : Slice U8} {w : Weights} {root : Block}
    (valid : wireChecks (bytes b.val)) (rel : Relations b p g msg claim rhs geo cert w root)
    (cb : CanonG p.claim) (ca : ∀ t ∈ p.alpha.val, CanonG t) :
    ∃ u v, p.alpha.val = [u,v] ∧ CanonG claim ∧
      absG claim = foldedClaim (bytes b.val) (absG p.claim) (absG u) (absG v) := by
  obtain ⟨_,_,_,_,_,a,u,first,c,v,_,_,_,_,_,_,_,_,_,e,eu,r,f,ev,s,_⟩ := rel
  have al : p.alpha.val.length = 2 := p.alpha.property
  have arr : p.alpha.val = [u,v] := by
    have two : ∃ j k, p.alpha = Array.make 2#usize [j,k] := by
      suffices ∃ j k, p.alpha.val = [j,k] by
        obtain ⟨j,k,r⟩ := this
        exact ⟨j,k,by apply Aeneas.Std.Array.ext; exact r⟩
      generalize p.alpha.val = xs at al ⊢
      match xs with
      | [j,k] => exact ⟨j,k,rfl⟩
      | [] | [_] | _::_::_::_ => simp at al
    obtain ⟨j,k,ar⟩ := two
    rw [ar] at eu ev ⊢
    · change Result.ok j = _ at eu
      change Result.ok k = _ at ev
      rw [Result.ok.injEq] at eu ev
      subst j k
      rfl
  obtain ⟨ua,vc,wa,wc⟩ := fold_windows b a c valid e f
  obtain ⟨z,ez,cz,vz⟩ := finish_fold _ wa u _ (ca _ (by simp [arr])) cb
  rw [r,Result.ok.injEq,core.result.Result.Ok.injEq] at ez
  subst z
  obtain ⟨y,ey,cy,vy⟩ := finish_fold _ wc v _ (ca _ (by simp [arr])) cz
  rw [s,Result.ok.injEq,core.result.Result.Ok.injEq] at ey
  subst y
  exact ⟨u,v,arr,cy,by rw [vy,vz,ua,vc]; rfl⟩

#print axioms two_folds
end
end V2.Refine
