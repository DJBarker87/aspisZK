import SatFields
import SatPaymentData
import SatWallet
import SatAllocation
import CausalGuard

noncomputable section
namespace PTOP.Satisfier.Payment
open PTOP.EarlyRows PTOP.TypedSpecPivot
open AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem publicChunk0_length : publicChunk0.length = 32 := by decide
theorem publicChunk1_length : publicChunk1.length = 32 := by decide
theorem publicChunk2_length : publicChunk2.length = 32 := by decide
theorem publicChunk3_length : publicChunk3.length = 32 := by decide
theorem publicChunk4_length : publicChunk4.length = 32 := by decide
theorem publicChunk5_length : publicChunk5.length = 32 := by decide
theorem publicChunk6_length : publicChunk6.length = 32 := by decide
theorem publicChunk7_length : publicChunk7.length = 32 := by decide
theorem publicChunk8_length : publicChunk8.length = 32 := by decide
theorem publicChunk9_length : publicChunk9.length = 32 := by decide
theorem publicChunk10_length : publicChunk10.length = 32 := by decide
theorem publicChunk11_length : publicChunk11.length = 32 := by decide
theorem publicChunk12_length : publicChunk12.length = 32 := by decide
theorem publicChunk13_length : publicChunk13.length = 32 := by decide
theorem publicChunk14_length : publicChunk14.length = 32 := by decide
theorem publicChunk15_length : publicChunk15.length = 32 := by decide
theorem publicChunk16_length : publicChunk16.length = 32 := by decide
theorem publicChunk17_length : publicChunk17.length = 32 := by decide
theorem publicChunk18_length : publicChunk18.length = 32 := by decide
theorem publicChunk19_length : publicChunk19.length = 32 := by decide
theorem publicChunk20_length : publicChunk20.length = 32 := by decide
theorem publicChunk21_length : publicChunk21.length = 32 := by decide
theorem publicChunk22_length : publicChunk22.length = 32 := by decide
theorem publicChunk23_length : publicChunk23.length = 32 := by decide
theorem publicChunk24_length : publicChunk24.length = 32 := by decide
theorem publicChunk25_length : publicChunk25.length = 32 := by decide
theorem publicChunk26_length : publicChunk26.length = 32 := by decide
theorem publicChunk27_length : publicChunk27.length = 32 := by decide
theorem publicChunk28_length : publicChunk28.length = 32 := by decide
theorem publicChunk29_length : publicChunk29.length = 32 := by decide
theorem publicChunk30_length : publicChunk30.length = 32 := by decide
theorem publicChunk31_length : publicChunk31.length = 32 := by decide
theorem publicChunk32_length : publicChunk32.length = 32 := by decide
theorem publicChunk33_length : publicChunk33.length = 32 := by decide
theorem publicChunk34_length : publicChunk34.length = 32 := by decide
theorem publicChunk35_length : publicChunk35.length = 32 := by decide
theorem publicChunk36_length : publicChunk36.length = 32 := by decide
theorem publicChunk37_length : publicChunk37.length = 32 := by decide
theorem publicChunk38_length : publicChunk38.length = 32 := by decide
theorem publicChunk39_length : publicChunk39.length = 32 := by decide
theorem publicChunk40_length : publicChunk40.length = 32 := by decide
theorem publicChunk41_length : publicChunk41.length = 32 := by decide
theorem publicChunk42_length : publicChunk42.length = 32 := by decide
theorem publicChunk43_length : publicChunk43.length = 32 := by decide
theorem publicChunk44_length : publicChunk44.length = 32 := by decide
theorem publicChunk45_length : publicChunk45.length = 32 := by decide
theorem publicChunk46_length : publicChunk46.length = 32 := by decide
theorem publicChunk47_length : publicChunk47.length = 32 := by decide
theorem publicChunk48_length : publicChunk48.length = 32 := by decide
theorem publicChunk49_length : publicChunk49.length = 28 := by decide

theorem publicNats_length : publicNats.length = 1596 := by
  simp only [publicNats, List.length_append, publicChunk0_length, publicChunk1_length, publicChunk2_length, publicChunk3_length, publicChunk4_length, publicChunk5_length, publicChunk6_length, publicChunk7_length, publicChunk8_length, publicChunk9_length, publicChunk10_length, publicChunk11_length, publicChunk12_length, publicChunk13_length, publicChunk14_length, publicChunk15_length, publicChunk16_length, publicChunk17_length, publicChunk18_length, publicChunk19_length, publicChunk20_length, publicChunk21_length, publicChunk22_length, publicChunk23_length, publicChunk24_length, publicChunk25_length, publicChunk26_length, publicChunk27_length, publicChunk28_length, publicChunk29_length, publicChunk30_length, publicChunk31_length, publicChunk32_length, publicChunk33_length, publicChunk34_length, publicChunk35_length, publicChunk36_length, publicChunk37_length, publicChunk38_length, publicChunk39_length, publicChunk40_length, publicChunk41_length, publicChunk42_length, publicChunk43_length, publicChunk44_length, publicChunk45_length, publicChunk46_length, publicChunk47_length, publicChunk48_length, publicChunk49_length]

/-- Head evaluation reads the first cell only, never the witness columns. -/
theorem publicNats_head : publicNats.head? = some 0 := by rfl

attribute [local irreducible] publicNats columns

def publicBytes : Bytes := publicNats.map (fun n : Nat => (⟨n % 256, Nat.mod_lt _ (by decide)⟩ : AspisV8R19.DuplexFrames.Byte))

attribute [local irreducible] publicBytes

theorem publicBytes_length : publicBytes.length = 1596 := by
  unfold publicBytes
  rw [List.length_map, publicNats_length]

theorem publicBytes_head : publicBytes.head? = some 0 := by
  unfold publicBytes
  rw [List.head?_map, publicNats_head]
  rfl

def publicInput : AspisRR.Public :=
  ⟨publicBytes, by
    rw [publicBytes_length]
    change 79 + 1596 ≤ 131072
    omega, 2⟩

/-- Specific public input of the v2 real payment (relayer format, 1596 bytes). -/
theorem public_input_specific : publicInput.pubBytes = publicBytes ∧
    publicInput.tag = 2 ∧ publicInput.pubBytes.length = 1596 :=
  ⟨rfl, rfl, publicBytes_length⟩

theorem guard : PVSim.Causal.sourcePublicCheck publicInput = true := by
  unfold PVSim.Causal.sourcePublicCheck
  apply decide_eq_true
  constructor
  · change publicBytes.length % 4 = 0
    rw [publicBytes_length]
  · left
    change (publicBytes.head?.getD 0).val = 0
    rw [publicBytes_head]
    rfl

/-- Physical index in the exported compilation, with MSB first. -/
def rowIndex (r : Fin 10 → Bool) : Nat :=
  ∑ i : Fin 10, if r i then 2^(9-i.val) else 0

/-- Base-valued witness lifted from the actual 16 compiled columns. -/
def pre : Columns PTOP.Satisfier.F 10 := fun l r =>
  if l.val < 16 then ((columns.getD l.val []).getD (rowIndex r) 0 : PTOP.Satisfier.F) else 0

/-- Nat-cast base membership is structural in a symbolic natural. -/
theorem base_nat (n : Nat) : (n : PTOP.Satisfier.F) ∈ PTOP.Satisfier.base := by
  induction n with
  | zero => exact (PTOP.Satisfier.base).zero_mem
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (PTOP.Satisfier.base).add_mem ih (PTOP.Satisfier.base).one_mem

theorem hpre : pre ∈ typedColumns PTOP.Satisfier.base := by
  intro l _ r
  unfold pre
  split
  · exact base_nat _
  · exact (PTOP.Satisfier.base).zero_mem

#print axioms guard
#print axioms hpre
#print axioms public_input_specific
end PTOP.Satisfier.Payment
end
