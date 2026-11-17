import AspisCampaignFirstReadMass
import BinMerkleNodeCodec

/-! Round 6. Exact one-block atom ceiling and the literal terminal-start
class. These are model lemmas; the ceiling is not asserted to be the maximum
over decoded terminal completions. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 FS2.Duplex
open AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

/-- A fresh, successfully decoded start at a literal binary parent address.
The model includes its 0x12 domain byte: 64 child bytes, 65 address bytes. -/
def TermStart (a : Bytes) (T : Bytes → Option State) : Prop :=
  T a = none ∧ AspisRows40.FinalStarts.decFinal a T ≠ none ∧
    ∃ children : BinMerkle32Path.Children, a = BinMerkle32Path.nodeInput children

theorem termStart_length (a : Bytes) (T : Bytes → Option State) (h : TermStart a T) :
    a.length = 65 := by
  obtain ⟨_, _, children, rfl⟩ := h
  exact BinMerkle32Path.nodeInput_length children

theorem round5_mem : TermStart FirstRead.query.toBytes FirstRead.rawTable :=
  ⟨FirstRead.raw_fresh, FirstRead.final_decodes, FirstRead.children, FirstRead.query_is_node⟩

/-- The length restriction applies before any assumptions about acceptance. -/
theorem absorb_payload_length (a : Addr SelectedTranscriptParams.L)
    (children : BinMerkle32Path.Children) (hs : a.toBytes = BinMerkle32Path.nodeInput children)
    (s : State) (label : AspisV8R19.DuplexFrames.Byte) (data : Bytes)
    (hp : parseAbsorb a = some (s,label,data)) : data.length = 31 := by
  unfold parseAbsorb at hp
  dsimp only at hp
  split at hp
  · have he := Option.some.inj hp
    have hd : a.toBytes.drop 34 = data := congrArg (fun x => x.2.2) he
    rw [← hd, List.length_drop, hs, BinMerkle32Path.nodeInput_length]
  · simp at hp

/-- The exact maximum atom of reduction of B equiprobable integers modulo n,
when n <= B. No state universe is enumerated. -/
def atomCeiling (B n : Nat) : ℚ := (((B-1)/n+1 : Nat) : ℚ)/B

theorem encoded_atom_le {A E : Type} [Fintype A] [Fintype E]
    {B n : Nat} (hn : 0 < n) (hB : 0 < B) (hnB : n ≤ B)
    (input : A ≃ Fin B) (output : Fin n ≃ E) (y : E) :
    mean (fun a => indicator (output (R0C.ModuloCounting.reduce hn (input a)) = y)) ≤
      atomCeiling B n := by
  rw [FirstRead.encoded_atom_exact hn input output y ((output.symm y).isLt.trans_le hnB)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg B)
  exact_mod_cast Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le (B-1) (output.symm y).val)) 1

theorem encoded_atom_max {A E : Type} [Fintype A] [Fintype E]
    {B n : Nat} (hn : 0 < n) (hB : 0 < B)
    (input : A ≃ Fin B) (output : Fin n ≃ E) :
    mean (fun a => indicator
      (output (R0C.ModuloCounting.reduce hn (input a)) = output ⟨0,hn⟩)) =
      atomCeiling B n := by
  rw [FirstRead.encoded_atom_exact hn input output (output ⟨0,hn⟩)
    (by simpa only [Equiv.symm_apply_apply] using hB)]
  simp only [Equiv.symm_apply_apply, Fin.val_zero, Nat.sub_zero, atomCeiling]

def circleCeiling : ℚ := atomCeiling (256^32) (AspisV8R15.ExactTowerBase.P^4)

theorem circleCeiling_nonneg : 0 ≤ circleCeiling := by
  unfold circleCeiling atomCeiling
  positivity

theorem qm31_atom_le (y : AspisV8R15.ExactTowerBase.QM31Exact) :
    mean (fun s : State => indicator (R0P.SemSource.qm31Sample s = y)) ≤ circleCeiling := by
  apply encoded_atom_le (by norm_num [AspisV8R15.ExactTowerBase.P])
    (by positivity) (by norm_num [AspisV8R15.ExactTowerBase.P])
    R0C.ModuloField.blockRank R0P.SemSource.qm31Rank

theorem circleCeiling_attained :
    mean (fun s : State => indicator
      (R0P.SemSource.qm31Sample s = R0P.SemSource.qm31Rank ⟨0, by
        norm_num [AspisV8R15.ExactTowerBase.P]⟩)) = circleCeiling := by
  exact encoded_atom_max (by norm_num [AspisV8R15.ExactTowerBase.P]) (by positivity)
    R0C.ModuloField.blockRank R0P.SemSource.qm31Rank

theorem circleAtom_le : FirstRead.circleAtom ≤ circleCeiling := by
  unfold FirstRead.circleAtom circleCeiling atomCeiling
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le (256^32-1)
      (R0P.SemSource.qm31Rank.symm R0P.SemSource.circleFallbackParameter1).val)) 1

/-- Exact upper atom at row 25; the row-5 lower witness is retained. -/
theorem row25_mass_le (P : LiteralTranscript.Prefix) (hP : P.round = 25)
    (T : Bytes → Option State) (x : State) :
    mean (fun b : State => indicator (AspisCharge40.classifier40 AspisOneTx.decodePairS
      P (.payload FirstRead.current) T
      (TranscriptView.Value.ordinary (FirstRead.p.σ 25 b),x))) ≤ circleCeiling := by
  rw [FirstRead.row25_mass_exact P hP T x]
  exact circleAtom_le

/-- Row 26's parameter bad set has at most one member. Its exact universal
one-block cap is the quotient ceiling, rather than 1/n + 1/B. -/
theorem circle1_mass_le (z0 : AspisR0.ChordGeometry.Point AspisWideTower.WideExact)
    (hz0 : z0 ≠ R0P.SemSource.circleFallback1) :
    mean (fun s : State => indicator
      (R0P.SemSource.circleBad1Pred z0 (R0P.SemSource.qm31Sample s))) ≤ circleCeiling := by
  let bad := Finset.univ.filter (R0P.SemSource.circleBad1Pred z0)
  have hm := R0C.ModuloCounting.event_mass_le R0P.SemSource.qm31Sample
    circleCeiling qm31_atom_le bad
  have he (s : State) : R0P.SemSource.qm31Sample s ∈ bad ↔
      R0P.SemSource.circleBad1Pred z0 (R0P.SemSource.qm31Sample s) := by
    simp [bad]
  rw [mean_congr (fun s => indicator_iff (he s))] at hm
  have hc : (bad.card : ℚ) ≤ 1 := by
    exact_mod_cast R0P.SemSource.circleBad1_card z0 hz0
  exact hm.trans (by nlinarith [circleCeiling_nonneg])

#print axioms termStart_length
#print axioms round5_mem
#print axioms absorb_payload_length
#print axioms encoded_atom_le
#print axioms encoded_atom_max
#print axioms qm31_atom_le
#print axioms circleCeiling_attained
#print axioms circleAtom_le
#print axioms row25_mass_le
#print axioms circle1_mass_le
end AspisCampaign.Terminal
end
