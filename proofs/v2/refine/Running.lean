import Polynomial
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic
open IOP.Sequential
open scoped Classical
local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩

def finalPolys (cert : Bytes) (j : Fin 6) := quad (slice cert (80*j.val) 80)

def runningG (cert : Bytes) (coins : Fin 6 → F) (v : G) :=
  running (d := 1) (finalPolys cert) (fun j => algebraMap F G (coins j)) v

theorem running_eq (H : Bytes → Block) (cert : Bytes) (coins : Fin 6 → F) (v : G)
    (t : State) (n i : ℕ) (hi : i+n = 6) :
    let m := readFinal H cert n i t (runningG cert coins v i)
    (∀ j : Fin 6, i ≤ j.val → m.coins[j.val-i]? = some (coins j)) →
    m.result = some (runningG cert coins v 6) := by
  induction n generalizing i t with
  | zero => simp only [Nat.add_zero] at hi; subst i; intro _ _; rfl
  | succ n ih =>
    have lt : i < 6 := by omega
    let x := slice cert (80*i) 80
    let d := H (roundKey t i x)
    intro m h
    have head := h ⟨i,lt⟩ le_rfl
    by_cases good : WellFormed x
    · have eq : ordinaryCoin H d = coins ⟨i,lt⟩ := by
        unfold x at good
        simpa only [m,readFinal,good,↓reduceIte,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq]
          using head
      have next : runningG cert coins v (i+1) =
          evaluate x (runningG cert coins v i) (ordinaryCoin H d) := by
        rw [eq,evaluate_quad,runningG,running,dite_eq_left lt]
        rfl
      have rec' := ih {t with state := H (suffix d 2)} (i+1) (by omega)
      rw [next] at rec'
      unfold x at good
      simp only [m,readFinal,good,↓reduceIte] at h ⊢
      apply rec'
      intro j hj
      have r := h j (by omega)
      rw [show j.val-i = (j.val-(i+1))+1 by omega,List.getElem?_cons_succ] at r
      exact r
    · unfold x at good
      simp [m,readFinal,good] at head

def atCoin (qs : DrawArray) (j : Fin 6) := absF (qs.val[j.val]'(by rw [qs.property]; exact j.isLt))

theorem emitted_running (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (cert : Slice U8)
    (len : cert.val.length = 480) (t : State) (v w : Decic) (hv : CanonG v)
    (qs : DrawArray) (last : State)
    (run : final_rounds_g sha t cert v = Result.ok (.Ok (w,qs),last)) :
    CanonG w ∧ absG w = runningG (bytes cert.val) (atCoin qs) (absG v) 6 := by
  obtain ⟨out,e,post⟩ := final_rounds H h law cert len t v hv
  rw [run] at e
  simp at e
  obtain ⟨rfl,_⟩ := e
  obtain ⟨cw,res,coins,_⟩ := post
  refine ⟨cw,Option.some.inj (res.symm.trans ?_)⟩
  apply running_eq H (bytes cert.val) (atCoin qs) (absG v) t 6 0 rfl
  intro j _
  change (readFinal H (bytes cert.val) 6 0 t (absG v)).coins[j.val]? = _
  rw [← coins,List.getElem?_map,List.getElem?_eq_getElem (by rw [qs.property]; exact j.isLt)]
  rfl

#print axioms running_eq
#print axioms emitted_running
end
end V2.Refine
