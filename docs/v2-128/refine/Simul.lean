import Absorb27
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic


open scoped Classical in
theorem simultaneous (H : Bytes → Block) (h : SHA H) (law : OptionLaws)
    (s : SolanaDigest) (state : Block) (data : Slice U8) :
    let d := H (row27 state data)
    let r := sample_ood_f_simul sha state data s
    (Miss H d 0#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ u a, First H d 0#u8 0 a u ∧ ((Miss H d 1#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ v b, First H d 1#u8 0 b v ∧ ((Miss H d 2#u8 0 16 ∧ r = Result.ok none) ∨
    ∃ w c, First H d 2#u8 0 c w ∧
      r = Result.ok (if Different u v w then some (triple u v w,H (stateKey d a b c)) else none))) := by
  intro d
  dsimp only
  obtain ⟨buf,old,pts,ct,ready,e⟩ := absorb27 H h s state data
  rw [e]
  rcases draw_loop H h law s d 0#u8 buf old pts ct ready (by simp) with fail|⟨u,a,i,j,f,r,step⟩
  · exact Or.inl fail
  refine Or.inr ⟨u,a,f,?_⟩
  rw [step,show bump 0#u8 = 1#u8 by decide]
  rcases draw_loop H h law s d 1#u8 i j (set3 pts 0#u8 u) (set3 ct 0#u8 a) r (by simp)
    with fail|⟨v,b,k,l,g,t,step'⟩
  · exact Or.inl fail
  refine Or.inr ⟨v,b,g,?_⟩
  rw [step',show bump 1#u8 = 2#u8 by decide]
  rcases draw_loop H h law s d 2#u8 k l (set3 (set3 pts 0#u8 u) 1#u8 v)
    (set3 (set3 ct 0#u8 a) 1#u8 b) t (by simp) with fail|⟨w,c,m,n,o,p,step''⟩
  · exact Or.inl fail
  refine Or.inr ⟨w,c,o,?_⟩
  rw [step'',show bump 2#u8 = 3#u8 by decide,set_three,set_three,draw_finish H h s d m n p]

#print axioms simultaneous
end
end V2.Refine
