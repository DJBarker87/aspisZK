import Priv3.Lanes
import Priv3.Copies

noncomputable section
namespace V2.ZK3.P15
open Sound Sound.IOP Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local notation "A" => Payment.ordered V2.Sound.Geom.v2Geometry wTraceLog

private theorem original (i : Link)
    (on : Payment.Pin3.enabled wStmt (Payment.Pin3.old i) = true) :
    Payment.Pin3.pattern A (Payment.Pin3.old i) (Payment.Pin3.edge (Payment.Pin3.old i)).src =
    Payment.Pin3.pattern A (Payment.Pin3.old i) (Payment.Pin3.edge (Payment.Pin3.old i)).dst := by
  unfold Payment.Pin3.enabled at on
  rw [Payment.Pin3.oldEdge] at on
  have h : Payment.difference wStmt A i = 0 := wTraceLog_copies i
  have mem : i ∈ (Payment.links wStmt A).enabled := Finset.mem_filter.mpr ⟨Finset.mem_univ i,on⟩
  rw [Payment.difference,ite_eq_left mem,sub_eq_zero] at h
  rw [Payment.Pin3.oldEdge, Payment.Pin3.oldPattern, Payment.Pin3.oldPattern]
  exact h

private theorem same (i : Link3) (a b : Endpoint)
    (width : a.width = b.width) (ar : a.r < 1023) (br : b.r < 1023)
    (cells : ∀ j < a.width, a.start+j < 27 ∧ b.start+j < 27 ∧
      wTraceRaw a.r (a.start+j) = wTraceRaw b.r (b.start+j))
    (clean : i.val ≠ 135 ∧ i.val ≠ 136) :
    Payment.Pin3.pattern A i a = Payment.Pin3.pattern A i b := by
  unfold Payment.Pin3.pattern
  rw [← width]
  apply congrArg (_ + Polynomial.X * ·)
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨la,lb,h⟩ := cells j (Finset.mem_range.mp hj)
  rw [wCell_eq _ _ ar la, wCell_eq _ _ br lb, h]
  simp [Payment.Pin3.offset,clean.1,clean.2]

private theorem capacity (j : ℕ) (hj : j < 10) :
    wTraceRaw 427 (14+j) = changeSalt ⟨j,hj⟩ := by
  rw [saltAt]
  change V2.ZK.P15.blockRowM (wBlockInit 26) (wBlockAbs 26) 11 (14+j) = wOut26 (14+j)
  rw [blockRowM_lt24 _ _ _ (by decide) _ (by omega)]
  rfl

private theorem low (j : ℕ) (hj : j < 4) :
    wTraceRaw 427 (14+j) = wTraceRaw 492 (10+j) := by
  rw [capacity j (by omega)]
  change _ = V2.ZK.P15.blockRowM (wBlockInit 30) (wBlockAbs 30) 12 (10+j)
  simp [V2.ZK.P15.blockRowM, wBlockAbs, wAbs30, show 10+j < 24 by omega,
    show ¬(10+j < 10) by omega, show 10+j < 14 by omega]
  rfl

private theorem high (j : ℕ) (hj : j < 6) :
    wTraceRaw 427 (18+j) = wTraceRaw 508 (0+j) := by
  rw [show 18+j = 14+(j+4) by omega, capacity _ (by omega), zero_add]
  change _ = V2.ZK.P15.blockRowM (wBlockInit 31) (wBlockAbs 31) 12 j
  simp [V2.ZK.P15.blockRowM, wBlockAbs, wAbs31, show j < 24 by omega, hj]
  rfl

private theorem tailCases (i : Link3) (h : ¬i.val < 132) :
    i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 := by
  simp only [Fin.ext_iff]
  change i.val = 132 ∨ i.val = 133 ∨ i.val = 134 ∨ i.val = 135 ∨ i.val = 136 ∨ i.val = 137
  omega

theorem allLinks (i : Link3) (hi : i ∈ (Payment.Pin3.links wStmt A).enabled) :
    (Payment.Pin3.links wStmt A).src i = (Payment.Pin3.links wStmt A).dst i := by
  have on : Payment.Pin3.enabled wStmt i = true := (Finset.mem_filter.mp hi).2
  by_cases h : i.val < 132
  · by_cases h15 : i.val = 15
    · have : i = 15 := Fin.ext h15
      subst i
      exact same 15 ⟨64,0,22,1⟩ ⟨1017,0,0,1⟩ rfl (by decide) (by decide)
        (fun j hj => ⟨by dsimp only at hj ⊢; omega, by dsimp only at hj ⊢; omega,
          by rw [show j = 0 by dsimp only at hj; omega]; rfl⟩) (by decide)
    · by_cases h16 : i.val = 16
      · have : i = 16 := Fin.ext h16
        subst i
        exact same 16 ⟨913,0,0,1⟩ ⟨1017,1,1,1⟩ rfl (by decide) (by decide)
          (fun j hj => ⟨by dsimp only at hj ⊢; omega, by dsimp only at hj ⊢; omega,
            by rw [show j = 0 by dsimp only at hj; omega]; rfl⟩) (by decide)
      · exact original ⟨i.val, by omega⟩ on
  change Payment.Pin3.pattern A i (Payment.Pin3.edge i).src =
    Payment.Pin3.pattern A i (Payment.Pin3.edge i).dst
  rcases tailCases i h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact same 132 ⟨427,0,0,24⟩ ⟨464,0,0,24⟩ rfl (by decide) (by decide)
      (fun j hj => ⟨by dsimp only at hj ⊢; omega, by dsimp only at hj ⊢; omega, rfl⟩) (by decide)
  · exact absurd on (by decide)
  · exact same 134 ⟨475,0,10,4⟩ ⟨492,0,10,4⟩ rfl (by decide) (by decide)
      (fun j hj => ⟨by dsimp only at hj ⊢; omega, by dsimp only at hj ⊢; omega, low j hj⟩) (by decide)
  · exact same 135 ⟨475,1,0,6⟩ ⟨508,0,0,6⟩ rfl (by decide) (by decide)
      (fun j hj => ⟨by dsimp only at hj ⊢; omega, by dsimp only at hj ⊢; omega, high j hj⟩) (by decide)
  · exact absurd on (by decide)
  · exact absurd on (by decide)

theorem wTraceLog_valid :
    Valid (Payment.Pin3.relation wStmt V2.Sound.Geom.v2Geometry) wTraceLog := by
  refine ⟨wTraceLog_lanes, fun i => ?_⟩
  change Payment.Pin3.allZero wStmt A i = 0
  unfold Payment.Pin3.allZero
  exact ite_eq_left allLinks

#print axioms allLinks
#print axioms wTraceLog_valid
end V2.ZK3.P15
