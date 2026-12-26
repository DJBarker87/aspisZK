import ResidualModel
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

theorem residual_step {out : Seven} {g : Usize} (lt : g.val < 6)
    (prior : SevenPrefix out res g.val) :
    ∃ u, evaluate_poseidon24_quad_f_loop.body nextState lead fullOut quadOut dbl weights4 blk out g =
      Result.ok (.cont (u,inc g)) ∧ SevenPrefix u res (inc g).val := by
  obtain ⟨target,read,ct,rt⟩ := packed_group _ _ hn g lt
  simp only [external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic.call_mut,
    bind_lift] at read
  obtain ⟨slice,es,read⟩ := bind_result read
  obtain ⟨q,eq,read⟩ := bind_result read
  simp only [Result.ok.injEq,Prod.mk.injEq] at read
  rw [read.1] at eq
  obtain ⟨_,_,i0,e0,c0,v0⟩ := residual_at hl ct lt
  obtain ⟨_,_,i1,e1,c1,v1⟩ := residual_at hf ct lt
  obtain ⟨_,_,i2,e2,c2,v2⟩ := residual_at hq ct lt
  obtain ⟨_,_,i3,e3,c3,v3⟩ := residual_at hd ct lt
  obtain ⟨_,ep,cp,rp⟩ := dense_four hw.ca hw.cb hw.cc hw.cd c0 c1 c2 c3
  obtain ⟨u,eu,cu,ru⟩ := prepared_mul _ _ hb cp
  have value : absF u = res g.val := by
    rw [ru,rp,mul_comm,hw.va,hw.vb,hw.vc,hw.vd,v0,v1,v2,v3,rt,evaluatePoseidon24Quad,ite_eq_left lt]
    rfl
  obtain ⟨out',wr,after⟩ := seven_extend (g := g) (by omega) prior cu value
  refine ⟨out',?_,by rw [next_val g 6#usize lt]; exact after⟩
  simp only [evaluate_poseidon24_quad_f_loop.body,show g < 6#usize from lt,↓reduceIte,
    bind_lift,bind_ok,es,eq,i0,i1,i2,i3,e0,e1,e2,e3,ep,eu,wr]

#print axioms residual_step
end
end V2.Refine
