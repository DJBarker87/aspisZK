import P7.Values

noncomputable section
namespace V2.Sound.IOP.Payment
open scoped Classical V2.Sound.Concrete

variable {s : Statement} (D : Geometry M F G) (a : Witness M)
local notation "v" => cell (ordered D a)

theorem valueAt (h : Valid (relation s D) a) (r : ℕ)
    (hr : r = 1008 ∨ r = 1010 ∨ r = 1012) : bounded (v r 10) := by
  apply amountBound (y := v (r+1)) (x := v (r ^^^ 12))
  apply extract D a h r (by omega) _ (amountLow (smallCells D a _) (smallCells D a _) (smallCells D a _))
  intro i lo hi
  rw [payment,if_neg (show ¬i < 24 by omega),if_neg (by omega : ¬i < 48),if_pos hi,if_pos hr]

theorem equations (h : Valid (relation s D) a) :
    ∀ i < 36, conservation s (v 1014) (v 1015) i = 0 := by
  apply extract D a h 1014 (by decide) _ (consLow (smallCells D a _) (smallCells D a _))
  intro i lo hi
  rw [payment,if_neg (show ¬i < 24 by omega),if_neg (by omega : ¬i < 48),if_pos hi,
    if_neg (by decide : ¬(1014 = 1008 ∨ 1014 = 1010 ∨ 1014 = 1012)),if_pos rfl]

theorem linksAt (h : Valid (relation s D) a) :
    v 44 6 = v 1008 10 ∧ (s.transfer = true → v 460 6 = v 1010 10) ∧
    v 508 6 = v 1012 10 ∧ v 1008 10 = v 1014 0 ∧ v 1010 10 = v 1014 1 ∧
    v 1012 10 = v 1015 1 ∧ v 1014 2 = v 1015 0 := by
  have e (i : Link) (on : enabled s i = true) (hs : 0 < (edge i).src.width)
      (hd : 0 < (edge i).dst.width) := connected s (ordered D a) i (h.2 i) on 0 hs hd
  exact ⟨e 8 rfl (by decide) (by decide),fun t => e 9 t (by decide) (by decide),
    e 10 rfl (by decide) (by decide),e 11 rfl (by decide) (by decide),
    e 12 rfl (by decide) (by decide),e 13 rfl (by decide) (by decide),e 14 rfl (by decide) (by decide)⟩

theorem payout (h : Valid (relation s D) a) (w : s.transfer = false) :
    v 1010 10 = algebraMap M F s.amount := by
  have sc (i : Fin 4) :
      payment s 1010 (v 1010) (v 1011) (v (1010 ^^^ 12)) (4*23+i.val) =
      if i.val = 3 then v 1010 10 - algebraMap M F s.amount else 0 := by
    fin_cases i <;> simp [payment,scalar,digests,w]
  have mem (i : Fin 4) :
      payment s 1010 (v 1010) (v 1011) (v (1010 ^^^ 12)) (4*23+i.val) ∈ small := by
    rw [sc]
    split
    · exact small.sub_mem (smallCells D a _ _) ⟨_,rfl⟩
    · exact small.zero_mem
  have z := unpack _ _ mem (packed D a h 1010 (by decide) 23 (by decide)) 3
  rw [sc,if_pos (show (3 : Fin 4).val = 3 by decide)] at z
  exact sub_eq_zero.mp z

/-- The three values are taken from the note inputs. In a withdrawal
the middle value is public. -/
theorem spend (u : Public) (ok : validate u = some s) (h : Valid (relation s D) a) :
    ∃ input paid change : M, input.val < 2^30 ∧ paid.val < 2^30 ∧ change.val < 2^30 ∧
      v 44 6 = algebraMap M F input ∧ v 508 6 = algebraMap M F change ∧
      (s.transfer = true → v 460 6 = algebraMap M F paid) ∧
      (s.transfer = false → paid = s.amount ∧ 0 < paid.val) ∧
      input.val = paid.val + change.val + s.fee.val := by
  obtain ⟨input,hi,ei⟩ := valueAt D a h 1008 (.inl rfl)
  obtain ⟨paid,hp,ep⟩ := valueAt D a h 1010 (.inr (.inl rfl))
  obtain ⟨change,hc,ec⟩ := valueAt D a h 1012 (.inr (.inr rfl))
  have he := equations D a h
  obtain ⟨rest,hr,er⟩ := restBound he
  obtain ⟨i,p,c,l,m,n,r⟩ := linksAt D a h
  refine ⟨input,paid,change,hi,hp,hc,i.trans ei,c.trans ec,fun t => (p t).trans ep,?_,?_⟩
  · intro w
    have eq := (algebraMap M F).injective (ep.symm.trans (payout D a h w))
    exact ⟨eq,eq.symm ▸ (withdrawal u ok w).1⟩
  · have row : v 1014 0 - v 1014 1 - v 1014 2 = 0 := he 33 (by decide)
    have next : v 1015 0 - v 1015 1 - algebraMap M F s.fee = 0 := he 34 (by decide)
    rw [← l,← m,ei,ep,er] at row
    rw [← r,← n,er,ec] at next
    exact conservationNat u ok hp hc hr row next

#print axioms valueAt
#print axioms equations
#print axioms linksAt
#print axioms payout
#print axioms spend
end V2.Sound.IOP.Payment
