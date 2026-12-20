import Retry
import P10.Prefix

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

def Miss (H : Bytes → Block) (d : Block) (k : U8) (start stop : ℕ) :=
  ∀ n, start ≤ n → n < stop → parameter H d k n ∈ Record.excluded

def First (H : Bytes → Block) (d : Block) (k : U8) (start : ℕ) (c : U8)
    (u : QuinticCirclePoint) :=
  start ≤ c.val ∧ c.val < 16 ∧ Miss H d k start c.val ∧
    parameter H d k c.val ∉ Record.excluded ∧ onCircle (parameter H d k c.val) u

theorem retry_loop (H : Bytes → Block) (h : SHA H) (law : OptionLaws) (s : SolanaDigest)
    (d : Block) (k c : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : Ready buf d k) (hk : k.val < 3) (hc : c.val ≤ 16) :
    ∃ v b, Ready v d k ∧
      ((Miss H d k c.val 16 ∧ sample_ood_f_simul_loop0_loop0 sha s buf old pts ct k c =
        Result.ok (v,b,pts,ct,false)) ∨
       ∃ u j, First H d k c.val j u ∧
        sample_ood_f_simul_loop0_loop0 sha s buf old pts ct k c =
          Result.ok (v,b,Aeneas.Std.Array.set pts (drawIx k) u,Aeneas.Std.Array.set ct (drawIx k) j,true)) := by
  generalize hf : 16-c.val = fuel
  induction fuel generalizing c buf old with
  | zero =>
    have e : c.val = 16 := by omega
    have stop : ¬ c < OOD_MAX_ATTEMPTS := by rw [OOD_MAX_ATTEMPTS]; exact Nat.not_lt.mpr e.ge
    refine ⟨buf,old,ready,Or.inl ⟨fun n a b => by omega,?_⟩⟩
    unfold sample_ood_f_simul_loop0_loop0
    rw [loop]
    simp only [sample_ood_f_simul_loop0_loop0.body,stop,↓reduceIte,bind_ok]
  | succ fuel ih =>
    have lt : c.val < 16 := by omega
    obtain ⟨v,t,⟨bad,step⟩ | ⟨good,u,pt,step⟩⟩ := attempt_body H h law s d k c buf old pts ct ready hk lt
    · have inc' : (bump c).val = c.val+1 := by
        rw [bump,U8.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq]
        exact Nat.mod_eq_of_lt (show c.val+1 < 256 by omega)
      obtain ⟨w,b,r,tail⟩ := ih (bump c) v (H (attemptKey d k c.val)) t (by omega) (by omega)
      have extend (l : ℕ) (m : Miss H d k (bump c).val l) : Miss H d k c.val l := by
        intro n le bound
        by_cases e : n = c.val
        · exact e.symm ▸ bad
        exact m n (by omega) bound
      refine ⟨w,b,r,?_⟩
      unfold sample_ood_f_simul_loop0_loop0 at tail ⊢
      rw [loop]
      simp only [step,bind_ok]
      rcases tail with ⟨miss,run⟩ | ⟨u,j,⟨jl,jh,miss,ok,pt⟩,run⟩
      · exact Or.inl ⟨extend _ miss,run⟩
      · exact Or.inr ⟨u,j,⟨by omega,jh,extend _ miss,ok,pt⟩,run⟩
    · refine ⟨v,H (attemptKey d k c.val),t,Or.inr ⟨u,c,⟨le_rfl,lt,fun n a b => by omega,good,pt⟩,?_⟩⟩
      unfold sample_ood_f_simul_loop0_loop0
      rw [loop]
      simp only [step,bind_ok]

theorem outside_prefix {X Y : Type} (s : Finset Y) (f : X → Y) (x : ℕ → X)
    (stop : ℕ) (good : f (x stop) ∉ s) (start m : ℕ)
    (lo : start ≤ stop) (lt : stop < start+m)
    (miss : ∀ n, start ≤ n → n < stop → f (x n) ∈ s)
    (probe : Fin m → Option X) (seen : ∀ i : Fin m, start+i.val ≤ stop → probe i = some (x (start+i.val))) :
    Partial.outside s f m probe = some ⟨f (x stop),good⟩ := by
  induction m generalizing start with
  | zero => omega
  | succ m ih =>
    have head : probe 0 = some (x start) := seen 0 lo
    rw [Partial.outside,head]
    simp only [Option.bind_eq_bind,Option.bind_some]
    by_cases e : start = stop
    · subst start
      rw [dite_eq_right good]
    rw [dite_eq_left (miss start le_rfl (by omega))]
    apply ih (start+1) (by omega) (by omega) (fun n a b => miss n (by omega) b)
    intro i bound
    have r := seen i.succ (by rw [Fin.val_succ]; omega)
    rw [Fin.val_succ,show start+(i.val+1) = start+1+i.val by omega] at r
    exact r

#print axioms retry_loop
#print axioms outside_prefix
end
end V2.Refine
