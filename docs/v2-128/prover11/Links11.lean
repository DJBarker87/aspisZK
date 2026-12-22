import Copy11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange V2.Prover7 V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.Prover7.Withdrawal (recovered statement)
open aspis_statement.pool_v1.f5w24_trace
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

open Payment Payment.Pin3
open V2.Prover7.Withdrawal (data)
attribute [local irreducible] clean witness

def readNat (e : Endpoint) (k : ℕ) :=
  ((data[e.start+k]?.getD [])[e.r / 32]?.getD [])[e.r % 32]?.getD 0

def fixedCell (e : Endpoint) (k : ℕ) :=
  decide (e.r < 1023 ∧ e.start+k < 27) && !isFreeCell e.r (e.start+k)

theorem read_cell (e : Endpoint) (k : ℕ) (h : fixedCell e k = true) :
    Payment.cell unmasked e.r (e.start+k) = algebraMap M F (readNat e k : M) := by
  simp only [fixedCell,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨hr,hc⟩,hf⟩ := h
  let c : Fin 27 := ⟨e.start+k,hc⟩
  let r : Fin 1024 := ⟨e.r,by omega⟩
  have lookup : witness (clean recovered) c (rowOrder r) = (readNat e k : M) := by
    rw [witness,rowOrder.symm_apply_apply,clean]
    simp only [c,r,hr,hf,Bool.false_eq_true,ite_true,ite_false]
    rfl
  have loc : Payment.cell unmasked e.r (e.start+k) = unmasked c (rowOrder r) := by
    simp only [Payment.cell,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt (show e.r < 1024 by omega)]
    rfl
  rw [loc]
  unfold unmasked Payment.base realTrace input
  rw [dite_eq_left (show (baseCol c).val < 27 from c.isLt)]
  simp only [map_zero,zero_add,baseCol,Fin.eta,lookup]

def sameEdge (e : Edge) :=
  decide (e.src.width = e.dst.width) && (List.range e.src.width).all fun k =>
    fixedCell e.src k && fixedCell e.dst k && readNat e.src k == readNat e.dst k

/-- Disabled edges impose no polynomial equality in Pin3.difference. -/
def checkLink (i : Link3) := !enabled statement i || sameEdge (edge i)

theorem match_all : ∀ i : Link3, checkLink i = true := by
  decide +kernel

theorem linked : Links := by
  intro i
  unfold Payment.Pin3.difference
  split
  · rename_i hi
    have en : enabled statement i = true := (Finset.mem_filter.mp hi).2
    have ok := match_all i
    simp only [checkLink,en,Bool.not_true,Bool.false_or,sameEdge,Bool.and_eq_true,
      decide_eq_true_eq,List.all_eq_true,List.mem_range,beq_iff_eq] at ok
    apply sub_eq_zero.mpr
    change Pin3.pattern unmasked i (Pin3.edge i).src = Pin3.pattern unmasked i (Pin3.edge i).dst
    unfold Pin3.pattern
    rw [← ok.1]
    congr 2
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨⟨a,b⟩,e⟩ := ok.2 k (Finset.mem_range.mp hk)
    rw [read_cell _ _ a,read_cell _ _ b,e]
  · rfl

#print axioms read_cell
#print axioms match_all
#print axioms linked
end
end V2.Prover11
