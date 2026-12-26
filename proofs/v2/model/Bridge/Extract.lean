import model.Bridge.Projection

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

open V2Model

theorem extractTrace {D : Geometry M F G} {s : Statement} {w : Witness M}
    (h : Valid (relation s D) w) : Pin3AirRelation s D w := by
  obtain ⟨a,b⟩ := inverses h
  refine ⟨prior h, ?_, ?_, ?_, ?_, ?_, ?_, a, b⟩
  · intro k
    have e := linked h 133 rfl k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 427 (14+k.val)) + 0 =
      algebraMap M F (traceCellM w 492 (10+k.val)) + 0 at e
    apply (algebraMap M F).injective
    simpa only [Nat.zero_add,Nat.add_zero,add_zero] using e
  · intro k
    have e := linked h 134 rfl k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 427 (18+k.val)) + 0 =
      algebraMap M F (traceCellM w 508 (0+k.val)) + 0 at e
    apply (algebraMap M F).injective
    simpa only [Nat.zero_add,Nat.add_zero,add_zero] using e
  · intro ht k
    have e := linked h 135 (show s.transfer = true from ht) k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 492 (10+k.val)) +
        algebraMap M F (recipientSaltOffset24 ⟨(k.val)%10,by omega⟩) =
      algebraMap M F (traceCellM w 444 (10+k.val)) + 0 at e
    apply (algebraMap M F).injective
    rw [map_add]
    have q : (⟨(k.val)%10, by omega⟩ : Fin 10) = ⟨k.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [q] at e
    simpa only [Nat.zero_add,Nat.add_zero,add_zero] using e
  · intro ht k
    have e := linked h 136 (show s.transfer = true from ht) k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 508 (0+k.val)) +
        algebraMap M F (recipientSaltOffset24 ⟨(4+k.val)%10,by omega⟩) =
      algebraMap M F (traceCellM w 460 (0+k.val)) + 0 at e
    apply (algebraMap M F).injective
    rw [map_add]
    have q : (⟨(4+k.val)%10, by omega⟩ : Fin 10) = ⟨4+k.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [q] at e
    simpa only [Nat.zero_add,Nat.add_zero,add_zero] using e
  · have e := linked h 137 rfl 0 (by decide) (by decide)
    change algebraMap M F (traceCellM w 43 (9+0)) + 0 =
      algebraMap M F (traceCellM w 1019 (0+0)) + 0 at e
    apply (algebraMap M F).injective
    simpa only [Nat.zero_add,Nat.add_zero,add_zero] using e
  · have e := linked h 138 rfl 0 (by decide) (by decide)
    change algebraMap M F (traceCellM w 540 (9+0)) + 0 =
      algebraMap M F (traceCellM w 1019 (2+0)) + 0 at e
    apply (algebraMap M F).injective
    simpa only [Nat.zero_add,Nat.add_zero,add_zero] using e
#print axioms extractTrace
end V2.Sound.IOP.Payment.Pin3
