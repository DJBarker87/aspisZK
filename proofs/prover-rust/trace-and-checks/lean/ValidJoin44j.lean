import ValidJoin44i

noncomputable section
open scoped BigOperators
namespace I3
open Classical Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def TraceBase44 (pre : Columns QM31Exact 10) : Prop :=
  ∀ l : Fin 16, ∀ r, ∃ v : M31Exact, pre ⟨l.val, by omega⟩ r = baseToQ v

theorem pre_trace_base44 (base : Subfield QM31Exact) (compiled : I1.Compilation) :
    TraceBase44 (preOf39 (canonicalEmbedding42 base) compiled) := by
  intro l r
  refine ⟨absM31 ((compiled.semantic_c1.c1[l.val]!).val[rowIndex39 r]!), ?_⟩
  simp only [preOf39, if_pos l.isLt, canonicalEmbedding42]
  exact (base_word_nat44 _).symm

theorem adjusted_trace_base44 {E Ch : Type} [Field E]
    (pivot : Fin 10 → Bool) (pub : Public QM31Exact E Ch 10 64 22)
    (pre : Columns QM31Exact 10) (hb : TraceBase44 pre) :
    TraceBase44 (PTOP.TraceValidityP.adjustedTrace pivot pub pre) := by
  intro l r
  choose v hv using hb l
  rw [PTOP.TraceValidityP.adjusted_trace_column]
  unfold PTOP.LinkModel.balanceAt
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  split_ifs
  · refine ⟨-∑ s ∈ (PTOP.LinkModelPivot.allInactive pivot pub).erase
        (PTOP.TraceModelP.depR pivot pub l), v s, ?_⟩
    rw [map_neg, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    exact hv s
  · exact ⟨v r, hv r⟩

/-- The arbitrary-column base-lift hypothesis needed by the Poseidon theorem
holds for the encoded model witness, including its overwritten trace cells. -/
theorem model_trace_lift44 {E : Type} [Field E]
    (base : Subfield QM31Exact) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (SemanticChallenges22 QM31Exact) 10 64 22)
    (compiled : I1.Compilation) (index : ℕ) (variant : R0P.Variant) (lambda chi : QM31Exact) :
    ∀ i r, i < 16 → r < 1024 → ∃ v : Nat,
      colCell23 (encodeColumns42 (witnessAt23 pivot pub
        (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi)) i r = (v : QM31Exact) := by
  intro i r hi hr
  let row : Fin 10 → Bool := rowBits42 ⟨r, hr⟩
  have hrindex : rowIndex39 row = r := rowIndex_bits42 ⟨r, hr⟩
  have he := encodeColumns42_cells (witnessAt23 pivot pub
    (preOf39 (canonicalEmbedding42 base) compiled) index variant lambda chi)
    (⟨i, by omega⟩ : Fin 29) row
  rw [hrindex] at he
  have hn : (⟨i, by omega⟩ : Fin 29) ≠ 26 := by
    intro h
    have hv := congrArg Fin.val h
    change i = 26 at hv
    omega
  obtain ⟨v, hv⟩ := adjusted_trace_base44 pivot pub _ (pre_trace_base44 base compiled) ⟨i, hi⟩ row
  refine ⟨v.val, ?_⟩
  rw [he]
  simp only [witnessAt23, if_neg hn]
  rw [hv]
  calc
    baseToQ v = baseToQ (v.val : M31Exact) := congrArg baseToQ (ZMod.natCast_zmod_val v).symm
    _ = (v.val : QM31Exact) := map_natCast baseToQ v.val

#print axioms pre_trace_base44
#print axioms adjusted_trace_base44
#print axioms model_trace_lift44
end I3
