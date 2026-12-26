import Sound.Extraction

open Finset List
namespace V2.Sound.IOP.Cost

def transform : ℕ := 8 + 4 + 4
def scan : ℕ := 3*6 + 9*3 + 2*63 + 2*(transform + 6) + 4*29*2
def matrix (n columns : ℕ) := n * (columns*transform + 7*3 + (n-1) +
  (n + 4*columns)*(2*n-1))
def permutation : ℕ := 9*(24*5+4*11) + 8*24*4 + 22*(4+23+48)
def transfer : ℕ := (1+3*2+2+24+21)*permutation + 10+3*22+20

/-- Analytical field operation count for the scan, elimination and transfer
check of PROOF128. Indexing and log processing are separate. -/
def operations (tested : ℕ) := tested * scan + matrix 256 27 + transfer

theorem components :
    scan = 447 ∧ matrix 256 27 = 47798272 ∧ transfer = 210372 := by
  unfold scan matrix transfer permutation transform
  omega

theorem cap {n : ℕ} (h : n ≤ N) : operations n ≤ 985435588 := by
  obtain ⟨s,m,t⟩ := components
  rw [operations,s,m,t]
  unfold N at h
  omega

theorem scan_limit (s : Scan) :
    s.order.length = N ∧ ∀ l : List Line₁, l <+: s.order → operations l.length ≤ 985435588 := by
  have len := List.toFinset_card_of_nodup s.distinct
  rw [s.all,card_univ] at len
  simp only [Line₁,Line₂,Fintype.card_prod,Fintype.card_fin] at len
  have eq : s.order.length = N := by unfold N; omega
  exact ⟨eq,fun _ h => cap (h.length_le.trans_eq eq)⟩

#print axioms components
#print axioms cap
#print axioms scan_limit
end V2.Sound.IOP.Cost
