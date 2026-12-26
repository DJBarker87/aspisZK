import UniversalStop
import HidingRankRefine

noncomputable section
namespace V2.Coupling.Guard
open Aeneas Aeneas.Std AspisV2Prover Sound Sound.RO Sound.RO.Exchange
open ProverRefine2 ProverRefine3 ProverRefine4 ZK3 ZK3.Honest ZK3.Concrete
open aspis_core.field.quintic aspis_core.field.decic ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable (e : Fin orderF ≃ F) (c : Trial.Pool)
def points := Trial.pointsOf e Trial.Domain.node (Trial.remaining c)
local notation "P" => (points e c)
def early := (Trial.model e Trial.Domain.node c).circle ≠ none ∧
  (Trial.model e Trial.Domain.node c).scan ≠ none

def columns (p : Points) := ∀ j, freeColTraceRank p j = fullBalancedTraceRank p

def accepts := StrictRank.basis e c ∧ StrictRank.four (blocks P) ∧ columns P

def equalRanks (p : Points) := fullBalancedTraceRank p = fullRawTraceRank p

theorem fromFull (p : Points) (h : fullBalancedTraceRank p = 119) : equalRanks p := by
  obtain ⟨_,_,_,le,hi⟩ := trace_rank_decomposition p
  exact le.antisymm (hi.trans h.ge)

attribute [local irreducible] Concrete.full Concrete.freeMap Concrete.blocks Trial.pointsOf

theorem model (i : Fin 8) (l : Log) (hc : c = challenges (replies l i)) :
    Universal.Pass i e l ↔ early e c ∧ accepts e c ∧ equalRanks P := by
  unfold Universal.Pass
  rw [← hc]
  have j : StrictRank.four (blocks P) → (blocks P).Pass :=
    fun ok => StrictRank.joint _ ok (joint_strict P)
  simp only [early,accepts,points,Tape.ready,Tape.pub,Trial.model,Concrete.attempt]
  erw [trace_guard_iff_strict_trace (Trial.pointsOf e Trial.Domain.node (Trial.remaining c))]
  exact ⟨fun ⟨⟨a,b,⟨h,k⟩,_⟩,d,f⟩ => ⟨⟨a,b⟩,⟨d,f,h⟩,k⟩,
    fun ⟨⟨a,b⟩,⟨d,f,h⟩,k⟩ => ⟨⟨a,b,⟨h,k⟩,j f⟩,d,f⟩⟩

private theorem parts (v : Decic) (x y : F)
    (h : absG v = algebraMap F G x + AdjoinRoot.root (quadratic F) * algebraMap F G y) :
    absF v.lo = x ∧ absF v.hi = y := by
  apply Prod.mk.inj
  apply unpackInj
  change absF v.lo • (1:G) + absF v.hi • AdjoinRoot.root (quadratic F) =
    x • (1:G) + y • AdjoinRoot.root (quadratic F)
  simp only [Algebra.smul_def,mul_one]
  rw [mul_comm _ (AdjoinRoot.root _),mul_comm (algebraMap F G y)]
  exact h

structure Data where
  w : f5w24_weights.PointWeightsF5W24
  zs : Fin 3 → F × F
  hw : PointWeightsInv (P).x zs w
  hz : ∀ q : Fin 3, zs q = ((1 - (P).t q ^ 2) / (1 + (P).t q ^ 2), 2 * (P).t q / (1 + (P).t q ^ 2))
  rwts : Slice Quintic
  len : rwts.val.length = 1024
  canon : ∀ j (hj : j < rwts.val.length), CanonF (rwts.val[j]'hj)
  dual : ∀ j : Fin 1024, algebraMap F G (absF (rwts.val[j.val]'(by omega))) = dualWeight P j.val
  g : Array Decic 3#usize
  cg : ∀ k : Fin 3, CanonG (g.val[k.val]'(by rw [g.property]; exact k.isLt))
  vg : ∀ k : Fin 3, absG (g.val[k.val]'(by rw [g.property]; exact k.isLt)) = (P).g k
  a : Array Decic 2#usize
  ca : ∀ k : Fin 2, CanonG (a.val[k.val]'(by rw [a.property]; exact k.isLt))
  a0 : absG (a.val[0]'(by rw [a.property]; decide)) = (P).alpha
  a1 : absG (a.val[1]'(by rw [a.property]; decide)) = (P).beta
  queries : Slice U32
  count : queries.val.length = 21
  small : ∀ j : Fin 21, (queries.val[j.val]'(by omega)).val < 2097152
  nodes : ∀ j : Fin 21, 2 * (Trial.Domain.factored (queries.val[j.val]'(by omega)).val).1 ^ 2 - 1 = (P).node j

variable (d : Data e c)
def test :=
  ∃ r, f5w24_rank.ranks_joint_g d.w d.rwts d.g d.a d.queries = Result.ok r ∧
    f5w24_rank.hiding_rank_f5 r (d.g.val[0]'(by rw [d.g.property]; decide))
        (d.g.val[1]'(by rw [d.g.property]; decide)) = Result.ok true ∧
    ∃ t, f5w24_rank.trace_guard_w24 d.w d.queries 3#usize = Result.ok (.Ok t)

theorem translated (lib : Prover11.Pinned11) : test e c d ↔ accepts e c := by
  obtain ⟨r,eq,h0,h1,h2,h3⟩ := ranks_joint_g_refines lib.clear_eq lib.contains_eq lib.rev32_eq P
    d.w d.zs d.hw d.hz d.rwts d.len d.canon d.dual d.g d.cg d.vg d.a d.ca d.a0 d.a1
    d.queries d.count d.small d.nodes
  have hide := hiding_rank_f5_refines P r h0 h1 h2 h3 _ _ (d.cg 0) (d.cg 1)
  have tr := trace_guard_w24_refines lib.rev32_eq P d.zs d.hz d.w d.hw d.queries d.count d.small d.nodes
  unfold test accepts
  have xy := parts _ _ _ ((d.vg 0).trans (Trial.helperPair e Trial.Domain.node c).1)
  have zw := parts _ _ _ ((d.vg 1).trans (Trial.helperPair e Trial.Domain.node c).2)
  rw [xy.1,xy.2,zw.1,zw.2] at hide
  have basis : (Trial.helpers e).x c * (Trial.helpers e).w c ≠
      (Trial.helpers e).y c * (Trial.helpers e).z c ↔ StrictRank.basis e c := Iff.rfl
  simp only [basis] at hide
  rcases tr with ⟨ok,cr,fr,hit,_⟩ | ⟨⟨col,lt⟩,fail⟩
  · simp only [eq,Result.ok.injEq,exists_eq_left',hit,
      core.result.Result.Ok.injEq,exists_eq',and_true,show columns P from ok]
    simp only [Fin.val_zero,Fin.val_one] at hide
    rw [hide,Result.ok.injEq,decide_eq_true_eq]
  · have ne : ¬columns P := fun h => lt.ne (h col)
    simp [ne,fail,Result.ok.injEq]

#print axioms model
#print axioms translated
end V2.Coupling.Guard
