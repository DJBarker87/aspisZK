import SatCloseCore
import SatEighteen

/-! Route C at the real payment. The clear material cube (target field
`material_cube_clear_added`) at Payment.pre, index 9, privateTransfer, Native.g,
Payment.terminal, from the three retained rows and `PaymentBank cc`: an auxiliary
compilation value whose bank words are the payment's exported cells and satisfy
the finite bank facts. `cc` is a carrier for those predicates only; nothing here
says it is the native compiler's return value. -/
noncomputable section
namespace PTOP.Satisfier.Close
open Classical Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ComposeArithmetic23P
open PTOP.SpecAttempt (Public)
open I3
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- The auxiliary bank holds exactly the exported 16 by 1024 payment cells. -/
def BankCells (cc : I1.Compilation) : Prop :=
  ∀ i r, i < 16 → r < 1024 →
    (I2.bankWord9 cc i r).val = (PTOP.Satisfier.Payment.columns.getD i []).getD r 0

structure PaymentBank (cc : I1.Compilation) : Prop where
  cells : BankCells cc
  facts : BankFacts cc PTOP.Satisfier.Payment.semanticPublic

theorem pre_cell (cc : I1.Compilation) (h : BankCells cc) (i r : Nat) (hi : i < 16) (hr : r < 1024) :
    PTOP.Satisfier.Payment.pre ⟨i, by omega⟩ (rowBits42 ⟨r, hr⟩) =
      baseToQ (absM31 (I2.bankWord9 cc i r)) := by
  rw [base_word_nat44, h i r hi hr]
  have hx : PTOP.Satisfier.Payment.rowIndex (rowBits42 ⟨r, hr⟩) = r := rowIndex_bits42 ⟨r, hr⟩
  simp only [PTOP.Satisfier.Payment.pre, hi, if_true, hx]

theorem encoded_witness_cell {E : Type} [Field E] (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub) (cc : I1.Compilation) (h : BankCells cc)
    (lambda chi : QM31Exact) (i r : Nat) (hi : i < 16) (hr : r < 1023) :
    colCell23 (encodeColumns42 (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
      lambda chi)) i r = baseToQ (absM31 (I2.bankWord9 cc i r)) := by
  let row : Fin 10 → Bool := rowBits42 ⟨r, by omega⟩
  have hrindex : rowIndex39 row = r := rowIndex_bits42 ⟨r, by omega⟩
  have he := encodeColumns42_cells (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
    lambda chi) (⟨i, by omega⟩ : Fin 29) row
  rw [hrindex] at he
  rw [he]
  have hn : (⟨i, by omega⟩ : Fin 29) ≠ 26 := by
    intro h
    have hv := congrArg Fin.val h
    change i = 26 at hv
    omega
  simp only [witnessAt23, if_neg hn]
  rw [adjusted_trace_used44 pivot pub shape _ ⟨i, hi⟩ row (by rw [hrindex]; exact hr)]
  exact pre_cell cc h i r hi (by omega)

theorem payment_agreements {E : Type} [Field E] (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceModelP.PublicShape pivot pub) (cc : I1.Compilation) (h : BankCells cc)
    (lambda chi : QM31Exact) :
    ColumnsAgree23 (encodeColumns42 (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
      lambda chi)) cc ∧
    ColumnsAgreeCopy27 (encodeColumns42 (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
      lambda chi)) cc ∧
    ColumnsAgreePartial23 (encodeColumns42 (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
      lambda chi)) cc := by
  refine ⟨?_, ?_, ?_⟩
  · intro i r hu
    have hb : i < 16 ∧ r < 1023 := by
      unfold UsedValueCell23 at hu
      omega
    exact encoded_witness_cell pivot pub shape cc h lambda chi i r hb.1 hb.2
  · intro i r hu
    have hb : i < 16 ∧ r < 1023 := by
      unfold I2.CopyUsed27 at hu
      omega
    exact encoded_witness_cell pivot pub shape cc h lambda chi i r hb.1 hb.2
  · intro b hb
    have hcell : (I2.PartialWriterValueS7Core.cellOf b).1 < 1023 ∧ (I2.PartialWriterValueS7Core.cellOf b).2 < 16 := by
      unfold I2.PartialWriterValueS7Core.cellOf; split_ifs <;> omega
    exact encoded_witness_cell pivot pub shape cc h lambda chi _ _ hcell.2 hcell.1

/-- Both helper-lane sums of the payment witness at a clear challenge. -/
theorem payment_lane_sums {E : Type} [Field E] (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (lambda chi : QM31Exact)
    (clear : helperClear23 PTOP.Satisfier.Payment.pre 9 .privateTransfer lambda chi) :
    LaneSums31 (encodeColumns42 (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
      lambda chi)) := by
  refine ⟨?_, model_helper_off_active47 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer lambda chi⟩
  let f := PTOP.TraceValidityP.helperR PTOP.Satisfier.Payment.pre 9 .privateTransfer lambda chi
  have hcell : ∀ a : Fin 1024, colCell23 (encodeColumns42 (witnessAt23 pivot pub
      PTOP.Satisfier.Payment.pre 9 .privateTransfer lambda chi)) 26 a.val = f (rowBits42 a) := by
    intro a
    have hc := encodeColumns42_cells (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
      lambda chi) (⟨26, by decide⟩ : Fin 29) (rowBits42 a)
    rw [rowIndex_bits42] at hc
    rw [hc]
    simp only [witnessAt23, f]
    rfl
  rw [Finset.sum_range (fun r => colCell23 (encodeColumns42 (witnessAt23 pivot pub
      PTOP.Satisfier.Payment.pre 9 .privateTransfer lambda chi)) 26 r)]
  simp only [hcell]
  have hs : (∑ a : Fin 1024, f (rowBits42 a)) = ∑ row, f row := Equiv.sum_comp rowEquiv42 f
  rw [hs]
  exact PTOP.Satisfier.CopyReadback.helper_balance lambda chi clear

/-- The payment witness is valid at any public record of the payment's
geometry, at every clear challenge, for every pair of masks. -/
theorem payment_boundary {E : Type} [Field E]
    (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
    (trailing : StdU16TrailingZerosAdopted16Nov) (pivot : Fin 10 → Bool)
    (pub : Public QM31Exact E (PTOP.ComposeArithmetic22P.SemanticChallenges22 QM31Exact) 10 64 22)
    (shape : PTOP.TraceReadsP.TerminalShape pivot pub) (hpivot : pivot ∉ pub.inactive)
    (hshift : PublicShiftOn10_45 pub.shift)
    (cc : I1.Compilation) (bank : PaymentBank cc)
    (clear : helperClear23 PTOP.Satisfier.Payment.pre 9 .privateTransfer
      pub.challenge.lambda pub.challenge.chi) :
    PTOP.SpecAttemptPivot.boundaryValid pivot (PTOP.ConcreteSources.aSource PTOP.Satisfier.base 10)
      (PTOP.ConcreteSources2Pivot.bSource2 pivot pub PTOP.Satisfier.base (PTOP.TraceModelP.elig pivot pub)
        (PTOP.TraceModelP.depR pivot pub))
      (terminal40 (terminalTransport42 PTOP.Satisfier.base (canonicalEmbedding42 PTOP.Satisfier.base))
        PTOP.Satisfier.Payment.semanticPublic) pub
      (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
        pub.challenge.lambda pub.challenge.chi) := by
  let c := emittedChallenge42 pub.challenge pub.eta
  have hlam : CanonQM31 c.lambda := emitted_rep_canonical49 _
  have hl : absQM31 c.lambda = pub.challenge.lambda := abs_emittedRep42 _
  have hc : absQM31 c.chi = pub.challenge.chi := abs_emittedRep42 _
  have hcn : helperClear23 PTOP.Satisfier.Payment.pre
      PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot.next_pair_index.val .privateTransfer
      (absQM31 c.lambda) (absQM31 c.chi) := by
    rw [PTOP.Satisfier.Payment.semantic_index, hl, hc]
    exact clear
  have hg := genuine_columns49 platform pivot pub shape.toSelectedShape.toPublicShape
    PTOP.Satisfier.Payment.pre PTOP.Satisfier.Payment.semanticPublic.transition.live_snapshot.next_pair_index
    .privateTransfer PTOP.Satisfier.Payment.semanticPublic rfl rfl c hlam hcn
  rw [PTOP.Satisfier.Payment.semantic_index, hl, hc] at hg
  have hag := payment_agreements pivot pub shape.toSelectedShape.toPublicShape cc bank.cells
    pub.challenge.lambda pub.challenge.chi
  exact all_masks_of_bank platform std trailing pivot pub PTOP.Satisfier.base shape hpivot hshift
    (PTOP.ConcreteSources.aSource PTOP.Satisfier.base 10)
    (witnessAt23 pivot pub PTOP.Satisfier.Payment.pre 9 .privateTransfer
      pub.challenge.lambda pub.challenge.chi)
    cc PTOP.Satisfier.Payment.semanticPublic bank.facts .privateTransfer rfl hag.1 hag.2.1 hag.2.2
    (witness_at_balanced43 pivot pub shape hpivot _ 9 .privateTransfer _ _) c hlam
    (terminal_match_on10_45 PTOP.Satisfier.base
      (terminalTransport42 PTOP.Satisfier.base (canonicalEmbedding42 PTOP.Satisfier.base))
      PTOP.Satisfier.Payment.semanticPublic pub c encodeColumns42
      (terminalChallenge42_canonical PTOP.Satisfier.base (canonicalEmbedding42 PTOP.Satisfier.base) pub)
      (terminalClaims45_of_shift pub hshift))
    hg (payment_lane_sums pivot pub _ _ clear)

theorem native_shift_on10 : PublicShiftOn10_45 PTOP.Satisfier.Native.g.shift :=
  fun point _ w i => PTOP.Satisfier.Native.shift_coordinates point w i

#print axioms pre_cell
#print axioms payment_agreements
#print axioms payment_lane_sums
#print axioms payment_boundary
#print axioms native_shift_on10
end PTOP.Satisfier.Close
end
