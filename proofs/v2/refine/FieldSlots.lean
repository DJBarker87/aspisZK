import CoinAddresses

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

theorem addr_eq (e : Fin orderF ≃ F) {r n : ℕ} {suffix : Bytes}
    {i : Test} (k : Fin (v2 e i).count) (j : Fin (width i))
    (stage : (stageOf r).1 = i) (atSlot : position r suffix n = some (k.val,j.val)) :
    slot e r suffix n = some ⟨i,k,j⟩ := by
  subst i
  simp only [slot,atSlot,Option.bind_eq_bind,Option.bind_some]
  rw [dite_eq_left ⟨k.isLt,j.isLt⟩]

theorem guarded {P : Prop} [Decidable P] {u : Unit} (h : guard P = some u) : P := by
  by_contra bad
  simp only [guard,bad,↓reduceIte] at h
  contradiction

variable {x c pub : Bytes} {s : Stops} {z : Digest} {log : Recorded t e l}
variable (ord : OrderedStates t Q) (uniq : Uncontested e t Q)
  (ok : parseProof t (script log) x c s pub = some z)

include ord uniq ok

theorem single_slot {r : ℕ} (hr : r ∈ rows)
    (small : r ≠ 27 ∧ r ≠ 30 ∧ r ≠ 32 ∧ r ≠ 33 ∧ r ≠ 34)
    {i : Test} (k : Fin (v2 e i).count) (j : Fin (width i))
    (stage : (stageOf r).1 = i) (adr : position r [1] 0 = some (k.val,j.val)) :
    (probe e t (startPos (script log) r) i k j).isSome := by
  obtain ⟨o,u,h⟩ := row_origin ord log ok hr
  obtain ⟨a,b,d,f,g⟩ := small
  simp only [squeezeRow,a,b,d,f,g,or_self,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,gu,_⟩ := h
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (guarded gu)
  exact Option.isSome_iff_exists.mpr ⟨v,read_at ord uniq (at_first o) (by decide)
    (tail := []) (by decide) (addr_eq e k j stage adr) hv⟩

theorem affine_slot (k : Fin 58) :
    (probe e t (script log .affineBatch 0).pos .affineBatch k (0 : Fin 1)).isSome := by
  obtain ⟨o,u,h⟩ := row_origin ord log ok (r := 30) (by decide)
  simp only [squeezeRow,show ¬(30:ℕ) = 34 by decide,show ¬(30:ℕ) = 27 by decide,↓reduceIte,
    Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,gu,_⟩ := h
  let i : Fin 29 := ⟨k.val/2,by omega⟩
  let j : Fin 2 := ⟨k.val%2,by omega⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (guarded gu i j)
  have adr : position 30 [1,(i.val+1).toUInt8,j.val.toUInt8] 0 = some (k.val,0) := by
    simp only [position,show ¬(30:ℕ) = 27 by decide,↓reduceIte,
      UInt8.toNat_ofNat_of_lt' (show i.val+1 < 256 by omega),
      UInt8.toNat_ofNat_of_lt' (show j.val < 256 by omega)]
    rw [ite_eq_left ⟨trivial,by omega,j.isLt⟩]
    unfold i j
    simp only [Nat.add_sub_cancel]
    rw [show 2 * (k.val / 2) + k.val % 2 = k.val by omega]
  exact Option.isSome_iff_exists.mpr ⟨v,read_at ord uniq (at_first o) (by decide)
    (tail := [(i.val+1).toUInt8,j.val.toUInt8]) (by simp)
    (addr_eq e (i := .affineBatch) k (0 : Fin 1) rfl adr) hv⟩

theorem fold_slot (r : ℕ) (hr : r = 32 ∨ r = 33) (i : Test)
    (stage : (stageOf r).1 = i) (k : Fin (v2 e i).count) (lt : k.val < 2)
    (j : Fin (width i)) (zero : j.val = 0) :
    (probe e t (startPos (script log) r) i k j).isSome := by
  obtain ⟨o,u,h⟩ := row_origin ord log ok (r := r) (by rcases hr with rfl|rfl <;> decide)
  simp only [squeezeRow,show r ≠ 34 by omega,show r ≠ 27 by omega,show r ≠ 30 by omega,
    hr,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,gu,_⟩ := h
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (guarded gu ⟨k.val,lt⟩)
  have adr : position r [1,k.val.toUInt8] 0 = some (k.val,j.val) := by
    simp only [position,hr,↓reduceIte,UInt8.toNat_ofNat_of_lt' (show k.val < 256 by omega),zero]
  exact Option.isSome_iff_exists.mpr ⟨v,read_at ord uniq (at_first o) (by decide)
    (tail := [k.val.toUInt8]) (by simp) (addr_eq e k j stage adr) hv⟩

#print axioms addr_eq
#print axioms guarded
#print axioms single_slot
#print axioms affine_slot
#print axioms fold_slot
end
end V2.Refine.OnlineProof
