import AspisPinnedFoldCertificates
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic

/-- Split finite case proofs before introducing concrete field expressions. -/
theorem all_fin32_chunks (P : Fin 32 → Prop)
    (h : ∀ a : Fin 4, ∀ b : Fin 8, P ⟨8*a.val+b.val,by omega⟩) : ∀ i, P i := by
  intro i
  have hi := h ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩
  have he : (⟨8*(i.val/8)+i.val%8,by omega⟩ : Fin 32) = i := Fin.ext (by change 8*(i.val/8)+i.val%8 = i.val; omega)
  rw [he] at hi
  exact hi

theorem all_fin16_chunks (P : Fin 16 → Prop)
    (h : ∀ a : Fin 2, ∀ b : Fin 8, P ⟨8*a.val+b.val,by omega⟩) : ∀ i, P i := by
  intro i
  have hi := h ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩
  have he : (⟨8*(i.val/8)+i.val%8,by omega⟩ : Fin 16) = i := Fin.ext (by change 8*(i.val/8)+i.val%8 = i.val; omega)
  rw [he] at hi
  exact hi

#print axioms all_fin32_chunks
#print axioms all_fin16_chunks
end AspisRefine.PinnedArithmetic
