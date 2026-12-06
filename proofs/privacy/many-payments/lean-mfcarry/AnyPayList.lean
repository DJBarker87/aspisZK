/-! AnyPay, generic list layer (core Lean only).
`dedupBy k l` keeps one representative per key `k`, every kept element is a
member of `l`, every key of `l` is represented, and the kept keys are pairwise
distinct, hence injective on `Fin` indices. Used to turn any finite payment
universe into a table with distinct public inputs. -/
set_option autoImplicit false

noncomputable section
open Classical

namespace AnyPayList

variable {α β : Type} (k : α → β)

def dedupBy : List α → List α
  | [] => []
  | a :: l => if ∃ b ∈ dedupBy l, k b = k a then dedupBy l else a :: dedupBy l

theorem dedupBy_mem : ∀ (l : List α) (x : α), x ∈ dedupBy k l → x ∈ l
  | [], x, h => by simp [dedupBy] at h
  | a :: l, x, h => by
    unfold dedupBy at h
    split at h
    · exact List.mem_cons_of_mem a (dedupBy_mem l x h)
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem a (dedupBy_mem l x h)

theorem dedupBy_cover : ∀ (l : List α) (x : α), x ∈ l → ∃ b ∈ dedupBy k l, k b = k x
  | [], x, h => by simp at h
  | a :: l, x, h => by
    unfold dedupBy
    rcases List.mem_cons.mp h with h | h
    · subst h
      split
      · assumption
      · exact ⟨x, List.mem_cons_self, rfl⟩
    · obtain ⟨b, hb, hk⟩ := dedupBy_cover l x h
      split
      · exact ⟨b, hb, hk⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, hk⟩

theorem dedupBy_pairwise : ∀ (l : List α), (dedupBy k l).Pairwise (fun a b => k a ≠ k b)
  | [] => by simp [dedupBy]
  | a :: l => by
    unfold dedupBy
    split
    · exact dedupBy_pairwise l
    · rename_i hno
      refine List.Pairwise.cons ?_ (dedupBy_pairwise l)
      intro b hb hk
      exact hno ⟨b, hb, hk.symm⟩

theorem pairwise_injective (l : List α) (h : l.Pairwise (fun a b => k a ≠ k b)) :
    Function.Injective (fun i : Fin l.length => k l[i]) := by
  intro i j hij
  have hp := List.pairwise_iff_getElem.mp h
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact absurd hij (hp i.val j.val i.isLt j.isLt hlt)
  · exact heq
  · exact absurd hij.symm (hp j.val i.val j.isLt i.isLt hgt)

theorem dedupBy_injective (l : List α) :
    Function.Injective (fun i : Fin (dedupBy k l).length => k (dedupBy k l)[i]) :=
  pairwise_injective k _ (dedupBy_pairwise k l)

/-- If `k` is already injective on `l`, every member of `l` is kept itself. -/
theorem dedupBy_keeps (l : List α) (hk : ∀ a ∈ l, ∀ b ∈ l, k a = k b → a = b)
    (x : α) (hx : x ∈ l) : x ∈ dedupBy k l := by
  obtain ⟨b, hb, hkb⟩ := dedupBy_cover k l x hx
  have : b = x := hk b (dedupBy_mem k l b hb) x hx hkb
  exact this ▸ hb

theorem dedupBy_ne_nil (l : List α) (x : α) (hx : x ∈ l) : 0 < (dedupBy k l).length := by
  obtain ⟨b, hb, _⟩ := dedupBy_cover k l x hx
  exact List.length_pos_of_mem hb

theorem fin_mem (l : List α) (i : Fin l.length) : l[i] ∈ l :=
  List.getElem_mem i.isLt

theorem dedupBy_fin_mem (l : List α) (i : Fin (dedupBy k l).length) : (dedupBy k l)[i] ∈ l :=
  dedupBy_mem k l _ (fin_mem _ i)

/-- Every member of `l` has an index in `dedupBy k l` carrying its key. -/
theorem dedupBy_index (l : List α) (x : α) (hx : x ∈ l) :
    ∃ i : Fin (dedupBy k l).length, k (dedupBy k l)[i] = k x := by
  obtain ⟨b, hb, hkb⟩ := dedupBy_cover k l x hx
  obtain ⟨n, hn, hbn⟩ := List.mem_iff_getElem.mp hb
  exact ⟨⟨n, hn⟩, by show k (dedupBy k l)[n] = k x; rw [hbn]; exact hkb⟩

/-- Same, the indexed element being `x` itself when `k` is injective on `l`. -/
theorem dedupBy_index_exact (l : List α) (hk : ∀ a ∈ l, ∀ b ∈ l, k a = k b → a = b)
    (x : α) (hx : x ∈ l) : ∃ i : Fin (dedupBy k l).length, (dedupBy k l)[i] = x := by
  obtain ⟨n, hn, hxn⟩ := List.mem_iff_getElem.mp (dedupBy_keeps k l hk x hx)
  exact ⟨⟨n, hn⟩, hxn⟩

/-- Canonical note → index map: note `n < length` names row `n`; others the fallback. -/
def entryOf (m : Nat) (fallback : Fin m) (n : Nat) : Fin m :=
  if h : n < m then ⟨n, h⟩ else fallback

theorem entryOf_index (m : Nat) (fallback : Fin m) (i : Fin m) : entryOf m fallback i.val = i := by
  simp [entryOf, i.isLt]

theorem entryOf_surjective (m : Nat) (fallback : Fin m) : Function.Surjective (entryOf m fallback) :=
  fun i => ⟨i.val, entryOf_index m fallback i⟩

end AnyPayList
end

#print axioms AnyPayList.dedupBy_mem
#print axioms AnyPayList.dedupBy_cover
#print axioms AnyPayList.dedupBy_injective
#print axioms AnyPayList.dedupBy_keeps
#print axioms AnyPayList.entryOf_surjective
