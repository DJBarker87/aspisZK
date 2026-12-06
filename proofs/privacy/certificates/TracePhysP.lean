import TraceLayoutP
/- Pass 36 pivot port of lean/TracePhys.lean (sha256 6a194d35f2566c83): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Per-proof physical and coefficient charts. Public argument data only.
Source pin aee17fea8c4: transport.rs:4,10–17 moves low two-bit digit d
into digit TAU[d], preserving the two bits inside each digit. The row number
is a physical array index. weights.rs:211 and :730–739 put index bit b at
Boolean coordinate 9-b. state_only_hiding.rs:847–879 writes ten M columns,
each in increasing physical row order. These conventions agree.
The source transcriptions remain to be attached to emitted functions. -/
noncomputable section
namespace PTOP.TracePhysP
variable (pivot : Fin 10 → Bool)
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot LinkModel LinkModelPivot TraceModelP TraceReadsP
open PTOP.SpecAttempt hiding Output V boundaryValid geo law mem_support obs pubLaw pubLaw_none publish sE sL sM sN sOffset sRhs sU sVP specPass specPass_public specValid spec_complete spec_count spec_field_privacy spec_public_sampler support terminalDegree uniform_support value weights
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The physical Boolean chart, with symbolic bit inverse laws. -/
def physEquiv : _root_.Equiv (Fin 1024) TraceRows where
  toFun := physicalRow
  invFun := R0P.rowOf
  left_inv := TraceReadGeometryP.row_physical
  right_inv := R0P.rowBits_rowOf

theorem phys_left (j : Fin 1024) : physEquiv.symm (physicalRow j) = j :=
  physEquiv.symm_apply_apply j

theorem phys_right (r : TraceRows) : physicalRow (physEquiv.symm r) = r :=
  physEquiv.apply_symm_apply r

theorem phys_bit (j : Fin 1024) (i : Fin 10) :
    physEquiv j i = j.val.testBit (9-i.val) := rfl

variable {F E Ch : Type} [Field F] [Field E]
  (c : Public F E Ch 10 64 22)

/-- Coefficient j is stored at the S2 physical row; no draw value occurs. -/
def S2Chart : Prop := ∀ j : Fin 1024, (physEquiv.symm (c.order j)).val = TraceLinkP.s2Row j.val

/-- The five two-bit digits, without enumeration of rows. -/
theorem s2_transcription (j : Fin 1024) :
    (ProtocolRecords.s2Row j).val = TraceLinkP.s2Row j.val := by
  simp only [TraceLinkP.s2Row,Fin.sum_univ_succ]
  norm_num only [Fin.val_zero,Fin.val_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    pow_zero,pow_one,Nat.reducePow,Nat.div_one,Nat.mul_one,Finset.sum_empty,Nat.add_zero]
  dsimp only [ProtocolRecords.s2Row]
  omega

/-- Generic positional arithmetic on five two-bit digits. -/
theorem digit_laws (a b c d e : ℕ) (ha : a < 4) (hb : b < 4)
    (hc : c < 4) (hd : d < 4) (he : e < 4) :
    let x := a*64+b*256+c*16+d+e*4
    x%4 = d ∧ x/4%4 = e ∧ x/16%4 = c ∧ x/64%4 = a ∧ x/256%4 = b := by
  dsimp only
  omega

/-- Two-bit digit bounds, not a table of the 1024 rows. -/
theorem s2_digits (j : Fin 1024) :
    (ProtocolRecords.s2Row j).val%4 = j.val/64%4 ∧
    (ProtocolRecords.s2Row j).val/4%4 = j.val/256%4 ∧
    (ProtocolRecords.s2Row j).val/16%4 = j.val/16%4 ∧
    (ProtocolRecords.s2Row j).val/64%4 = j.val%4 ∧
    (ProtocolRecords.s2Row j).val/256%4 = j.val/4%4 :=
  digit_laws _ _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem s2_involutive : Function.Involutive ProtocolRecords.s2Row := by
  intro j
  apply Fin.ext
  have hd := s2_digits j
  change (ProtocolRecords.s2Row j).val%4*64 +
    ((ProtocolRecords.s2Row j).val/4%4)*256 +
    ((ProtocolRecords.s2Row j).val/16%4)*16 +
    ((ProtocolRecords.s2Row j).val/64%4) +
    ((ProtocolRecords.s2Row j).val/256%4)*4 = j.val
  rw [hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2]
  have h0 := Nat.mod_add_div j.val 4
  have h1 := Nat.mod_add_div (j.val/4) 4
  have h2 := Nat.mod_add_div (j.val/16) 4
  have h3 := Nat.mod_add_div (j.val/64) 4
  have h4 := Nat.mod_add_div (j.val/256) 4
  simp only [Nat.div_div_eq_div_mul,Nat.reduceMul] at h1 h2 h3 h4
  have := j.isLt
  omega

def s2Equiv : _root_.Equiv (Fin 1024) (Fin 1024) :=
  ⟨ProtocolRecords.s2Row,ProtocolRecords.s2Row,s2_involutive,s2_involutive⟩

def coefficientChart : _root_.Equiv (Fin 1024) TraceRows := s2Equiv.trans physEquiv

theorem coefficient_chart (j : Fin 1024) :
    (physEquiv.symm (coefficientChart j)).val = TraceLinkP.s2Row j.val := by
  rw [show coefficientChart j = physEquiv (ProtocolRecords.s2Row j) from rfl,
    physEquiv.symm_apply_apply]
  exact s2_transcription j

theorem s2_one : TraceLinkP.s2Row 1 = 64 := by
  exact (s2_transcription (1 : Fin 1024)).symm

theorem s2_four : TraceLinkP.s2Row 4 = 256 := by
  exact (s2_transcription (4 : Fin 1024)).symm

theorem s2_sixteen : TraceLinkP.s2Row 16 = 16 := by
  exact (s2_transcription (16 : Fin 1024)).symm

theorem s2_sixtyfour : TraceLinkP.s2Row 64 = 1 := by
  exact (s2_transcription (64 : Fin 1024)).symm

/-- The old identifying condition contradicts this coefficient chart. -/
theorem physical_order_false (h : S2Chart c) : ¬ TraceLayoutP.PhysicalOrder c := by
  intro ho
  have he := h 1
  rw [ho,phys_left] at he
  change 1 = TraceLinkP.s2Row 1 at he
  rw [s2_one] at he
  omega

/-- The rowBits field alone pins the physical chart of any dictionary. -/
theorem dictionary_phys (base : Subfield F) (d : TraceLinkP.RawOwn F base)
    (h : TraceLinkP.OwnDictionary base c d) : d.rows = physEquiv := by
  apply Equiv.ext
  intro j
  funext i
  exact h.rowBits j i

theorem dictionary_s2 (base : Subfield F) (d : TraceLinkP.RawOwn F base)
    (h : TraceLinkP.OwnDictionary base c d) : S2Chart c := by
  intro j
  rw [← dictionary_phys c base d h]
  exact h.order j

#print axioms physEquiv
#print axioms phys_left
#print axioms phys_right
#print axioms phys_bit
#print axioms S2Chart
#print axioms s2_transcription
#print axioms digit_laws
#print axioms s2_digits
#print axioms s2_involutive
#print axioms s2Equiv
#print axioms coefficientChart
#print axioms coefficient_chart
#print axioms s2_one
#print axioms s2_four
#print axioms s2_sixteen
#print axioms s2_sixtyfour
#print axioms physical_order_false
#print axioms dictionary_phys
#print axioms dictionary_s2
end PTOP.TracePhysP
