import ReadbackJoin7
import TweakCancel6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
open aspis_statement.pool_v1.pair_forest_trace
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem bank_word_canonical7 bank (h : I1.BankShape bank) (c r : Nat)
    (hc : c < 16) (hr : r < 1024) : I1.CanonM ((bank[c]!).val[r]!) := by
  have hc' : c < bank.val.length := by simpa [Array.length] using hc
  have cm : bank.val[c]! ∈ bank.val := by
    simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
      using (List.getElem_mem (l := bank.val) (n := c) hc')
  obtain ⟨len,can⟩ := h _ cm
  rw [Array.getElem!_Nat_eq]
  apply can
  have hr' : r < (bank.val[c]!).val.length := by omega
  have eq := List.getElem!_of_getElem? (List.getElem?_eq_getElem hr')
  rw [eq]
  exact List.getElem_mem hr'

theorem registry_word_canonical7 (c : I1.Compilation) (h : I1.CanonicalCompilation c)
    (col row : Nat) (hc : col < 16) (hr : row < 1024) :
    I1.CanonM (((bankByKind c.trace.stable.c1 c.trace.late (registryBankKind row))[col]!).val[row]!) := by
  unfold registryBankKind
  cases intendedLate row <;> simp only [Bool.false_eq_true,↓reduceIte,bankByKind]
  · exact bank_word_canonical7 _ h.1 col row hc hr
  · exact bank_word_canonical7 _ h.2.1 col row hc hr

/-- The bound is obtained at the untweaked path-source cell, never postulated. -/
theorem path_source_canonical7 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (hcan : I1.CanonicalCompilation c) w p pt cur left right
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (hpath : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l)
    (side : PathSide7) (l lane : Nat) (hl : l < 24) (hlane : lane < 8)
    (col row key : Usize) (hc : col.val = pathColumn7 side lane)
    (hr : row.val = pathPhysicalRow7 side l) (hk : key.val = col.val*1024+row.val) :
    I1.CanonM (pathWord7 cur left right side l lane) := by
  have cb : col.val < 16 := by cases side <;> simp_all [pathColumn7] <;> omega
  have rb : row.val < 1024 := by
    have pb : pathRow l ≤ 93 := by unfold pathRow; omega
    cases side <;> simp_all [pathPhysicalRow7] <;> omega
  rw [←path_endpoint_read7 platform w p _ _ _ pt cur left right hs hpt hpath side l lane hl hlane col row key hc hr hk]
  exact registry_word_canonical7 c hcan col.val row.val cb rb

/-- Same successful entry supplies canonicality; no CanonM premise remains. -/
theorem transfer_path_tweak_cancel7 (platform : I1.PlatformWord64) pub witness ctx snap c
    (hentry : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 pub witness ctx snap = ok (.Ok c))
    w p pt cur left right
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (hpath : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l)
    (l : Nat) (hl : l < 24) (col row key : Usize)
    (hc : col.val = 15) (hr : row.val = 913+pathRow l)
    (hk : key.val = col.val*1024+row.val) t
    (ht : aspis_r0_block_writer_copies.m31_add (right[l]!)[7]! aspis_r0_block_writer_copies.TWEAK = ok t) :
    aspis_core.field.M31.add t 1051521018#u32 = ok (right[l]!)[7]! := by
  have can := (I1.i1_target platform).1 pub witness ctx snap c hentry
  exact canonical_tweak_cancel _ t
    (path_source_canonical7 platform c can w p pt cur left right hs hpt hpath
      .right l 7 hl (by decide) col row key hc hr hk) ht

theorem withdrawal_path_tweak_cancel7 (platform : I1.PlatformWord64) pub witness ctx snap c
    (hentry : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 pub witness ctx snap = ok (.Ok c))
    w p pt cur left right
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt)
    (hpath : ∀ l, l < 24 → PathLevelReads w.bits cur left right pt.path l)
    (l : Nat) (hl : l < 24) (col row key : Usize)
    (hc : col.val = 15) (hr : row.val = 913+pathRow l)
    (hk : key.val = col.val*1024+row.val) t
    (ht : aspis_r0_block_writer_copies.m31_add (right[l]!)[7]! aspis_r0_block_writer_copies.TWEAK = ok t) :
    aspis_core.field.M31.add t 1051521018#u32 = ok (right[l]!)[7]! := by
  have can := (I1.i1_target platform).2 pub witness ctx snap c hentry
  exact canonical_tweak_cancel _ t
    (path_source_canonical7 platform c can w p pt cur left right hs hpt hpath
      .right l 7 hl (by decide) col row key hc hr hk) ht

#print axioms bank_word_canonical7
#print axioms path_source_canonical7
#print axioms transfer_path_tweak_cancel7
#print axioms withdrawal_path_tweak_cancel7
end I2
