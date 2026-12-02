import GuardModelFamilyTailAttachment

/-! Exact definitional output transport, isolated from concrete field maps.
OutputDefinition names only the literal column formula and is supplied by
reflexivity at the model; it is not a source-image or coverage premise. -/
noncomputable section
namespace PTOP.GuardModel
open PTOP.ProtocolRecords PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencyPQCoefficientMap
variable {E : Type*} [Field E]
set_option maxRecDepth 2048

theorem family0_tail_identified (a0 a1 : E) (w : Vec E 1024)
    (raw : Fin 7 → Vec E 1024) (cx lx : Fin 22 → E) (col : Fin 1024 → Fin 21 → E)
    (ColumnEntries : ∀ j, col j = (flatColumn (n:=64) a0 a1 w raw cx lx j).2)
    (ch : Fin 3) (d : Fin 256) (out : Fin 21 → E)
    (OutputDefinition : out = fun k => col ⟨(4*d.val+(ch.val+1))%1024,by omega⟩ k -
      a0^(ch.val+1) * col ⟨(4*d.val)%1024,by omega⟩ k) :
    tail a0 a1 w raw cx lx (familyDirection0 a0 a1 ch (innerUnpack (n:=64) (Pi.single d 1))) = out := by
  rw [OutputDefinition]
  have hi : 4*d.val+(ch.val+1)<1024 := by omega
  have hz : 4*d.val<1024 := by omega
  simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hz]
  exact family0_tail_from_columns a0 a1 w raw cx lx col ColumnEntries ch d

theorem family1_tail_identified (a0 a1 : E) (w : Vec E 1024)
    (raw : Fin 7 → Vec E 1024) (cx lx : Fin 22 → E) (col : Fin 1024 → Fin 21 → E)
    (ColumnEntries : ∀ j, col j = (flatColumn (n:=64) a0 a1 w raw cx lx j).2)
    (ch : Fin 3) (d : Fin 64) (out : Fin 21 → E)
    (OutputDefinition : out = fun k => col ⟨(16*d.val+4*(ch.val+1))%1024,by omega⟩ k -
      a1^(ch.val+1) * col ⟨(16*d.val)%1024,by omega⟩ k) :
    tail a0 a1 w raw cx lx (familyDirection1 a0 a1 ch (Pi.single d 1)) = out := by
  rw [OutputDefinition]
  have hi : 16*d.val+4*(ch.val+1)<1024 := by omega
  have hz : 16*d.val<1024 := by omega
  have hj : wire (wire d ⟨ch.val+1,by omega⟩) 0 = (⟨16*d.val+4*(ch.val+1),hi⟩ : Fin 1024) := by
    apply Fin.ext; simp only [wire,Fin.val_mk,Fin.val_zero]; omega
  have hk : wire (wire d 0) 0 = (⟨16*d.val,hz⟩ : Fin 1024) := by
    apply Fin.ext; simp only [wire,Fin.val_mk,Fin.val_zero]; omega
  have h := family1_tail_from_columns a0 a1 w raw cx lx col ColumnEntries ch d
  rw [hj,hk] at h
  simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hz] using h

#print axioms family0_tail_identified
#print axioms family1_tail_identified
end PTOP.GuardModel
