import Withdrawal9
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO
open V2.Sound.RO.Exchange V2.Prover7 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.Prover7.Withdrawal (recovered statement)
open aspis_statement.pool_v1.f5w24_trace
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

open aspis_core.field.quintic V2.Helper3
open V2.ProverRefine2 (CanonF absF)
open Payment

abbrev Pad := Array Quintic 1024#usize
def valAt (p : Pad) (j : Fin 1024) := absF (p.val[j.val]'(by rw [p.property]; exact j.isLt))

def PadSum (p : Pad) :=
  (∑ k ∈ (Finset.range 1024).filter (fun k => !isActiveMask24 k),
    if hk : k < 1024 then valAt p ⟨k,hk⟩ else 0) = 0

theorem mask (j : Fin 1024) :
    Pin3.inactive (number (rowOrder j)).val = !isActiveMask24 j.val := by
  rw [rowOrder,Equiv.trans_apply,Payment.index,Equiv.apply_symm_apply]
  exact (show ∀ j : Fin 1024, Pin3.inactive (V2.ZK.Concrete.row j.val) =
    !isActiveMask24 j.val by decide +kernel) j

def Cancels (p : Pad) :=
  (∑ j : Fin 1024, if Pin3.inactive (number (rowOrder j)).val then valAt p j else 0) = 0

theorem cancels_of_pad {p : Pad} (hp : PadSum p) : Cancels p := by
  unfold PadSum at hp
  rw [Finset.sum_filter] at hp
  let f (k : ℕ) := if !isActiveMask24 k then
    (if hk : k < 1024 then valAt p ⟨k,hk⟩ else 0) else 0
  change ∑ k ∈ Finset.range 1024, f k = 0 at hp
  rw [← Fin.sum_univ_eq_sum_range] at hp
  simpa only [Cancels,mask,f,Fin.isLt,_root_.dite_true,Fin.eta] using hp

theorem off_row (s : Statement) (b : BaseTrace) (z : F × F)
    (j : Fin 1024) (hj : Pin3.inactive (number (rowOrder j)).val = true) :
    rustHelperRow s b z j.val = 0 := by
  rw [rowOrder,Equiv.trans_apply,Payment.index,Equiv.apply_symm_apply] at hj
  have side {f} (h : Pin3.Side f) (i : Link3) : (f (Pin3.edge i)).r ≠ j.val := by
    intro e
    have q := (Pin3.usedSide h i).2.2
    rw [e,hj] at q
    contradiction
  simp only [rustHelperRow,ite_eq_right (side (f := Edge.src) (.inl rfl) _),
    ite_eq_right (side (f := Edge.dst) (.inr rfl) _),Finset.sum_const_zero,sub_zero]

theorem padded {s : Statement} {b : BaseTrace} {z : F × F} {p h r : Pad}
    (hp : PadSum p)
    (act : ∀ j : Fin 1024, valAt h j = rustHelperRow s b z j.val)
    (plus : ∀ j : Fin 1024, valAt r j = valAt h j + valAt p j) : Cancels r := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (cancels_of_pad hp)
  intro j _
  split
  · rename_i hj
    rw [plus,act,off_row _ _ _ _ hj,zero_add]
  · rfl

#print axioms mask
#print axioms off_row
#print axioms padded
end
end V2.Prover11
