import model4.Tail
noncomputable section
namespace V2Model.Withdrawal
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 250000
variable {w : Witness M} (h : covers w)
local notation "A" => ordered V2.Sound.Geom.v2Geometry w
include h

theorem permuted (r g : ℕ) (hr : r < 1024) :
    poseidon r (cell A r) (cell A (r+1)) (cell A (r ^^^ 12)) g = 0 := by
  by_cases active : r/16 < 57 ∧ r%16 < 11
  · have same (s : ℕ) (hs : s < 1023) (c : ℕ) (hc : c < 27) :
        cell A s c = cell (ordered V2.Sound.Geom.v2Geometry (witness table)) s c :=
      (h s hs c hc).trans (cellRaw table s c (by omega) hc).symm
    have bound : ∀ i : Fin 912, i.val ^^^ 12 < 1023 := by decide
    refine Eq.trans ?_ (poseidon_zero table r g hr)
    apply V2.ZK3.P15.poseidon_state_congr
    · exact same r (by omega)
    · exact fun c hc => same (r+1) (by omega) c (by omega)
    · exact fun c hc => same (r ^^^ 12) (bound ⟨r,by omega⟩) c (by omega)
  unfold poseidon
  rw [ite_eq_right active]

attribute [local irreducible] table pay Payment.cell Payment.ordered Payment.Pin3.payment Payment.poseidon

theorem lanesOf (i : Row) (j : Fin 31) :
    (Pin3.relation stmt V2.Sound.Geom.v2Geometry).lanes w i j = 0 := by
    unfold Pin3.relation Pin3.lanes
    dsimp only
    by_cases hj : j.val < 7
    · rw [ite_eq_left hj]
      exact permuted h (number i).val j.val (number i).isLt
    rw [ite_eq_right hj]
    unfold Payment.pack
    apply Finset.sum_eq_zero
    intro k _
    rw [paid h (number i).val (4 * (j.val-7) + k.val) (number i).isLt,mul_zero]

theorem validOf : Valid (Pin3.relation stmt V2.Sound.Geom.v2Geometry) w :=
  ⟨lanesOf h, Pin3.copy_identity stmt (Pin3.completeAir stmt V2.Sound.Geom.v2Geometry)
    A (linksOf allCertified h allLinks)⟩

omit h in
theorem traceValid : Valid (Pin3.relation stmt V2.Sound.Geom.v2Geometry) (witness table) :=
  validOf (w:=witness table) (fun r hr c hc => cellRaw table r c (by omega) hc)

#print axioms traceValid
end V2Model.Withdrawal
