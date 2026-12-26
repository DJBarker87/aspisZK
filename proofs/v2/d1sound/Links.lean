import model.Bridge.Spend
import model.Bridge.Extract

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open V2Model Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
variable {D : Geometry M F G} {s : Statement} {w : Witness M}

private theorem paired (D : Geometry M F G) (w : Witness M) (i : Link3) (a b : Endpoint)
    (width : a.width = b.width)
    (cells : ∀ k < a.width, traceCellM w a.r (a.start+k) = traceCellM w b.r (b.start+k)) :
    pattern (ordered D w) i a = pattern (ordered D w) i b := by
  unfold pattern
  rw [← width]
  apply congrArg (_ + Polynomial.X * ·)
  apply Finset.sum_congr rfl
  intro j hj
  rw [V2.Redirect.word_eq,V2.Redirect.word_eq]
  exact congrArg (fun x => Polynomial.C (algebraMap M F x) * X ^ j)
    (cells j (Finset.mem_range.mp hj))

private theorem tailCases (i : Link3) (h : ¬i.val < 132) :
    i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 := by
  simp only [Fin.ext_iff]
  change i.val = 132 ∨ i.val = 133 ∨ i.val = 134 ∨ i.val = 135 ∨ i.val = 136 ∨ i.val = 137
  omega

attribute [local irreducible] allZero Payment.allZeroD1 edge pattern Payment.edgeD1 Payment.patternD1 Payment.enabledD1

/-- Under Option B3 (V2-PIN-5), the copy schedule has 138 links (132 core links
including `InputLeafOccupancy` at 15 and `InputSelectedSecond` at 16, plus 6 D1
parallel output-salt squeeze links at 132..137). Rows 1018 and 1019 are inactive. -/
theorem allLinksD1 (h : D1AirRelation s D w) (i : Link3)
    (hi : i ∈ (links s (ordered D w)).enabled) :
    (links s (ordered D w)).src i = (links s (ordered D w)).dst i := by
  have on : enabled s i = true := (mem_filter.mp hi).2
  change pattern _ i (edge i).src = pattern _ i (edge i).dst
  by_cases lt : i.val < 132
  · by_cases h15 : i.val = 15
    · have : i = 15 := Fin.ext h15
      subst i
      have he : edge 15 = ⟨0,0,⟨64,0,22,1⟩,⟨1017,0,0,1⟩⟩ := by
        rw [edge_eq_edgeD1]; simp only [Payment.edgeD1, Payment.edgesD1]; rfl
      rw [he]
      exact paired D w 15 ⟨64,0,22,1⟩ ⟨1017,0,0,1⟩ rfl
        (fun k hk => by rw [show k = 0 by change k < 1 at hk; omega]; exact h.2.inputOcc)
    · by_cases h16 : i.val = 16
      · have : i = 16 := Fin.ext h16
        subst i
        have he : edge 16 = ⟨0,0,⟨913,0,0,1⟩,⟨1017,1,1,1⟩⟩ := by
          rw [edge_eq_edgeD1]; simp only [Payment.edgeD1, Payment.edgesD1]; rfl
        rw [he]
        exact paired D w 16 ⟨913,0,0,1⟩ ⟨1017,1,1,1⟩ rfl
          (fun k hk => by rw [show k = 0 by change k < 1 at hk; omega]; exact h.2.selectedSecond)
      · have h0 := h.1.2 0
        change Payment.allZeroD1 s (ordered D w) 0 = 0 at h0
        have hall : ∀ j : Payment.LinkD1, Payment.enabledD1 s j = true →
            Payment.patternD1 (ordered D w) j (Payment.edgeD1 j).src =
            Payment.patternD1 (ordered D w) j (Payment.edgeD1 j).dst := by
          by_contra hn
          rw [show Payment.allZeroD1 s (ordered D w) 0 = 1 from by unfold Payment.allZeroD1; exact ite_eq_right hn] at h0
          exact one_ne_zero h0
        have en : Payment.enabledD1 s i = true := by rwa [← enabled_eq_enabledD1]
        simpa only [edge_eq_edgeD1, pattern_eq_patternD1] using hall i en
  rcases tailCases i lt with rfl|rfl|rfl|rfl|rfl|rfl
  · have he : edge 132 = ⟨0,0,⟨427,0,0,24⟩,⟨464,0,0,24⟩⟩ := by
      rw [edge_eq_edgeD1]; simp only [Payment.edgeD1, Payment.edgesD1]; rfl
    rw [he]
    exact paired D w 132 ⟨427,0,0,24⟩ ⟨464,0,0,24⟩ rfl
      (fun k hk => by simp only [Nat.zero_add]; exact h.2.changeCarry ⟨k,hk⟩)
  · have he : edge 133 = ⟨1,0,⟨427,1,0,24⟩,⟨512,0,0,24⟩⟩ := by
      rw [edge_eq_edgeD1]; simp only [Payment.edgeD1, Payment.edgesD1]; rfl
    have ht : s.transfer = true := by
      rw [enabled_eq_enabledD1] at on; unfold Payment.enabledD1 at on
      rw [← edge_eq_edgeD1, he] at on; exact on
    rw [he]
    exact paired D w 133 ⟨427,1,0,24⟩ ⟨512,0,0,24⟩ rfl
      (fun k hk => by simp only [Nat.zero_add]; exact h.2.recipientCarry ht ⟨k,hk⟩)
  · have he : edge 134 = ⟨0,0,⟨475,0,10,4⟩,⟨492,0,10,4⟩⟩ := by
      rw [edge_eq_edgeD1]; simp only [Payment.edgeD1, Payment.edgesD1]; rfl
    rw [he]
    exact paired D w 134 ⟨475,0,10,4⟩ ⟨492,0,10,4⟩ rfl
      (fun k hk => h.2.changeHead ⟨k,hk⟩)
  · have he : edge 135 = ⟨0,0,⟨475,1,0,6⟩,⟨508,0,0,6⟩⟩ := by
      rw [edge_eq_edgeD1]; simp only [Payment.edgeD1, Payment.edgesD1]; rfl
    rw [he]
    exact paired D w 135 ⟨475,1,0,6⟩ ⟨508,0,0,6⟩ rfl
      (fun k hk => by simp only [Nat.zero_add]; exact h.2.changeTail ⟨k,hk⟩)
  · have he : edge 136 = ⟨1,0,⟨523,0,10,4⟩,⟨444,0,10,4⟩⟩ := by
      rw [edge_eq_edgeD1]; simp only [Payment.edgeD1, Payment.edgesD1]; rfl
    have ht : s.transfer = true := by
      rw [enabled_eq_enabledD1] at on; unfold Payment.enabledD1 at on
      rw [← edge_eq_edgeD1, he] at on; exact on
    rw [he]
    exact paired D w 136 ⟨523,0,10,4⟩ ⟨444,0,10,4⟩ rfl
      (fun k hk => h.2.recipientHead ht ⟨k,hk⟩)
  · have he : edge 137 = ⟨1,0,⟨523,1,0,6⟩,⟨460,0,0,6⟩⟩ := by
      rw [edge_eq_edgeD1]; simp only [Payment.edgeD1, Payment.edgesD1]; rfl
    have ht : s.transfer = true := by
      rw [enabled_eq_enabledD1] at on; unfold Payment.enabledD1 at on
      rw [← edge_eq_edgeD1, he] at on; exact on
    rw [he]
    exact paired D w 137 ⟨523,1,0,6⟩ ⟨460,0,0,6⟩ rfl
      (fun k hk => by simp only [Nat.zero_add]; exact h.2.recipientTail ht ⟨k,hk⟩)

private theorem flag {a : BaseTrace}
    (h : ∀ i ∈ (links s a).enabled, (links s a).src i = (links s a).dst i)
    (j : Link) : allZero s a j = 0 := by
  unfold allZero
  exact ite_eq_left h

theorem validD1_iff : Valid (relation s D) w ↔ D1AirRelation s D w := by
  refine ⟨extractTrace,fun h => ⟨?_,?_⟩⟩
  · intro i j
    have base := h.1.1 i j
    have hp : ∀ r z y x, Pin3.payment s r z y x = Payment.paymentD1 s r z y x := fun _ _ _ _ => rfl
    simpa only [relation,lanes,hp,Payment.baseD1,Payment.lanesD1] using base
  · intro i
    exact flag (allLinksD1 h) i

#print axioms allLinksD1
#print axioms validD1_iff
end V2.Sound.IOP.Payment.Pin3
