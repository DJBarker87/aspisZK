import ResidualStep
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


variable {nextState : State24} {next z flipped l : Vector24}
    {lead fullOut quadOut dbl : Six} {a b c d : Quintic} {blk : Multiplier}
    (hn : Represents24 nextState next)
    (hl : Represents6 lead (firstRoundPair z flipped))
    (hf : Represents6 fullOut (fullRoundPair l z))
    (hq : Represents6 quadOut (fourRounds (quadRC l) z).1)
    (hd : Represents6 dbl (twoRounds (doubleRC l) z))
    (hw : Weighted l a b c d) (hb : built blk)

local notation "res" => evaluatePoseidon24Quad l (absF blk.value) z next flipped
local notation "weights4" => (Array.make 4#usize [a,b,c,d])
include hn hl hf hq hd hw hb

theorem residual_loop (out : Seven) (g : Usize) (le : g.val ≤ 6)
    (prior : SevenPrefix out res g.val) :
    ∃ u, evaluate_poseidon24_quad_f_loop nextState lead fullOut quadOut dbl weights4 blk out g =
      Result.ok u ∧ SevenPrefix u res 6 := by
  generalize bound : 6-g.val = n
  induction n generalizing out g with
  | zero =>
    have stop : ¬g < 6#usize := by change ¬g.val < 6; omega
    refine ⟨out,?_,by rw [show g.val = 6 by omega] at prior; exact prior⟩
    unfold evaluate_poseidon24_quad_f_loop
    rw [loop]
    simp only [evaluate_poseidon24_quad_f_loop.body,stop,↓reduceIte,bind_ok]
  | succ n ih =>
    have lt : g.val < 6 := by omega
    have next : (inc g).val = g.val + 1 := next_val g 6#usize lt
    obtain ⟨u,one,ok⟩ := residual_step hn hl hf hq hd hw hb lt prior
    obtain ⟨t,rest,fin⟩ := ih u (inc g) (by omega) ok (by omega)
    refine ⟨t,?_,fin⟩
    unfold evaluate_poseidon24_quad_f_loop at rest ⊢
    rw [loop]
    simp only [one,bind_ok]
    exact rest

theorem seven_residuals {aux : Quintic} (ca : CanonF aux)
    (ra : absF aux = IOP.Payment.pack (fourRounds (quadRC l) z).2 0) :
    ∃ out q p u,
      evaluate_poseidon24_quad_f_loop nextState lead fullOut quadOut dbl weights4 blk
        (Array.repeat 7#usize Quintic.ZERO) 0#usize = Result.ok out ∧
      Quintic.mul c aux = Result.ok q ∧ aspis_core.field.quintic.Prepared.mul blk q = Result.ok p ∧
      Array.update out 6#usize p = Result.ok u ∧ SevenPrefix u res 7 := by
  obtain ⟨out,run,pre⟩ := residual_loop hn hl hf hq hd hw hb (Array.repeat 7#usize Quintic.ZERO)
    0#usize (by decide) (by intro i hi; exact False.elim (Nat.not_lt_zero i hi))
  obtain ⟨q,eq,cq,rq⟩ := f_mul _ _ hw.cc ca
  obtain ⟨p,ep,cp,rp⟩ := prepared_mul _ _ hb cq
  have last : absF p = res 6 := by
    rw [rp,rq,hw.vc,ra,mul_comm]
    rfl
  obtain ⟨u,eu,ok⟩ := seven_extend (g := 6#usize) (by decide) pre cp last
  exact ⟨out,q,p,u,run,eq,ep,eu,ok⟩

#print axioms residual_loop
#print axioms seven_residuals
end
end V2.Refine
