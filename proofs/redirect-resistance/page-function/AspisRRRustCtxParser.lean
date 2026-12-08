import AspisRRRealKSBridge
import RplPremTypes
import AspisBlitzRustAllocFilter

/-! Concrete parser (`rustParser`), publication map (`pubOf`), and off-row-33
erased-message congruence for `verifyI`.

Because `InputImage` constrains `input.statement`, `input.stored`, and
`LiteralTranscript.erase (input.proof j)` only for `j ≠ 33`, `callerImage d c`
(defined by `Classical.choose`) is not uniquely fixed at row 33 or on word
annotations. Instead, `rustParser` produces `Messages.baseMsgs bs parsed` on
parsed bytes, `EntryImage c (toInput rustParser (pubOf d c))` holds on every
admitted `c`, and `verifyI D (toInput rustParser (pubOf d c))` is literally equal
as a program (same verdict and same read log for every oracle `H`) to
`verifyI D (callerImage d c)`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRRRustCtx
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisV8R19.OracleProgramOps (bind)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext)
open AspisBlitzRustConv (EntryImage)
open AspisBlitzRustConvW5 (callerFilter callerImage callerImage_spec)
open AspisBlitzRustAlloc (callerFilter3 callerFilter3_sub)
open AspisRR.RealKSBridge (verifyI dsep toHC progRun_toHC)

/-- Oracle-free admissibility predicate: negation of the allocation-free filter
`callerFilter3`. -/
def adm (c : EntryContext) : Bool := !callerFilter3 c

theorem adm_eq_true_iff (c : EntryContext) :
    adm c = true ↔ callerFilter3 c = false := by
  cases h : callerFilter3 c <;> simp [adm, h]

theorem adm_implies_callerFilter_false (c : EntryContext) (h : adm c = true) :
    callerFilter c = false :=
  callerFilter3_sub c ((adm_eq_true_iff c).mp h)

/-- Concrete total proof parser matching `InputImage` (`Messages.baseMsgs`). -/
def rustParser : ManySpend2.AspisPublication.FullProofParser := fun bs =>
  match AspisOneTx.parseSummed bs with
  | none => fun _ => .payload ⟨[], Nat.zero_le _⟩
  | some parsed => AspisRefine.Messages.baseMsgs bs parsed

/-- Oracle-free publication extracted from a transaction context `c`. -/
def pubOf (d : Input) (c : EntryContext) : ManySpend2.AspisPublication.Publication :=
  { statement := (callerImage d c).statement
    proofBytes := (callerImage d c).stored
    usedKey := fun _ => 0 }

/-- The model input formed by applying `rustParser` to `pubOf d c`. -/
abbrev rustInput (d : Input) (c : EntryContext) : Input :=
  ManySpend.RplPrem.toInput rustParser (pubOf d c)

/-- Off-row-33 erased-message congruence for the effectful R33 model verifier.
Extends `AspisRefine.Transport.verifier_erasure` by noting that row 33 is
computed internally by `AspisR33.derived33` and never reads `pf 33`. -/
theorem verifier_erasure_off33 (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (pub : LiteralTranscript.Public) (pf pf' : LiteralByteProtocol.Proof)
    (same : ∀ i, i ≠ 33 → LiteralTranscript.erase (pf' i) = LiteralTranscript.erase (pf i)) :
    AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf' =
      AspisR33.Decision.verifier D stored (AspisR33.dV_aspisR33 stored) pub pf := by
  have aux (k i : Nat) (a b : LiteralTranscript.Prefix)
      (hp : LiteralTranscript.erasePrefix a = LiteralTranscript.erasePrefix b) :
      bind (AspisR33.rowsR33 (AspisR33.pr D) stored pf' k i a)
        (fun tr => AspisR33.dV_aspisR33 stored (LiteralTranscript.erasePrefix tr)
          (LiteralTranscript.erase (pf' 40))) =
      bind (AspisR33.rowsR33 (AspisR33.pr D) stored pf k i b)
        (fun tr => AspisR33.dV_aspisR33 stored (LiteralTranscript.erasePrefix tr)
          (LiteralTranscript.erase (pf 40))) := by
    induction k generalizing i a b with
    | zero =>
      simp only [AspisR33.rowsR33, AspisV8R19.OracleProgramOps.bind, hp, same 40 (by decide)]
    | succ k ih =>
      have hm : LiteralTranscript.erase ((AspisR33.pr D).msg stored pf' i a) =
          LiteralTranscript.erase ((AspisR33.pr D).msg stored pf i b) := by
        by_cases hi : i = 33
        · simp only [AspisR33.pr, AspisR33.protocolR33, hi, ite_true,
            AspisR33.derived33, AspisR33.read33, hp]
        · simp only [AspisR33.pr, AspisR33.protocolR33, hi, ite_false, same i hi]
      have hs : LiteralByteSampler.samp i a ((AspisR33.pr D).msg stored pf' i a) =
          LiteralByteSampler.samp i b ((AspisR33.pr D).msg stored pf i b) := by
        unfold LiteralByteSampler.samp LiteralTranscript.samp
        rw [hp, hm]
      simp only [AspisR33.rowsR33, AspisR33.program_bind_assoc]
      change bind (LiteralByteSampler.samp i a ((AspisR33.pr D).msg stored pf' i a)).toProgram _ =
        bind (LiteralByteSampler.samp i b ((AspisR33.pr D).msg stored pf i b)).toProgram _
      rw [hs]
      congr 1
      funext c
      apply ih
      rw [LiteralTranscript.erasePrefix_ext, LiteralTranscript.erasePrefix_ext, hp, hm]
  exact aux 40 0 _ _ rfl

/-- The decision function of `verifyI` is `AspisR33.dV_aspisR33`. -/
theorem dsep_eq_dV_aspisR33 : dsep = AspisR33.dV_aspisR33 :=
  AspisBlitzRustCamp.separatedDecision_eq_transportDecision

/-- `verifyI D` depends on its `Input` only through `statement`, `stored`, and
erased proof messages off row 33. Both the verdict and the full read log agree. -/
theorem verifyI_eq_of_off33 (D : LiteralByteProtocol.Decoder) (i1 i2 : Input)
    (hstmt : i1.statement = i2.statement)
    (hstored : i1.stored = i2.stored)
    (hproof : ∀ j, j ≠ 33 → LiteralTranscript.erase (i1.proof j) = LiteralTranscript.erase (i2.proof j)) :
    verifyI D i1 = verifyI D i2 := by
  unfold verifyI
  rw [dsep_eq_dV_aspisR33]
  apply congrArg toHC
  unfold AspisR33.HitMass.verifier
  rw [hstmt, hstored]
  exact verifier_erasure_off33 D i2.stored i2.statement i2.proof i1.proof hproof

/-- On every `callerFilter`-admitted context, `rustInput d c` is an `EntryImage` of `c`. -/
theorem entryImage_rustInput (d : Input) (c : EntryContext) (h : callerFilter c = false) :
    EntryImage c (rustInput d c) := by
  obtain ⟨s, pub, proof, hci, mpub, parsed, hpub, hp, hstored, hstmt, _⟩ :=
    callerImage_spec d c h
  refine ⟨s, pub, proof, hci, mpub, parsed, hpub, hp, hstored, hstmt, fun j _ => ?_⟩
  simp only [rustInput, ManySpend.RplPrem.toInput, pubOf, rustParser, hstored, hp]

/-- On every `callerFilter`-admitted context, `rustInput d c` agrees with
`callerImage d c` on erased proof messages off row 33. -/
theorem rustInput_off33 (d : Input) (c : EntryContext) (h : callerFilter c = false) :
    ∀ j, j ≠ 33 →
      LiteralTranscript.erase ((rustInput d c).proof j) =
        LiteralTranscript.erase ((callerImage d c).proof j) := by
  obtain ⟨s, pub, proof, _, mpub, parsed, _, hp, hstored, _, hsame⟩ :=
    callerImage_spec d c h
  intro j hj
  simp only [rustInput, ManySpend.RplPrem.toInput, pubOf, rustParser, hstored, hp]
  exact (hsame j hj).symm

/-- On every `callerFilter`-admitted context, `verifyI D (toInput rustParser (pubOf d c))`
equals `verifyI D (callerImage d c)` as an interface program (same verdict and reads). -/
theorem verifyI_rustInput_eq_callerImage (D : LiteralByteProtocol.Decoder)
    (d : Input) (c : EntryContext) (h : callerFilter c = false) :
    verifyI D (rustInput d c) = verifyI D (callerImage d c) :=
  verifyI_eq_of_off33 D (rustInput d c) (callerImage d c) rfl rfl (rustInput_off33 d c h)

/-- Evaluating `verifyI D i` on `H` returns `true` iff `Transport.ModelAccepts D H i`. -/
theorem verifyI_eval_iff_modelAccepts (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (i : Input) :
    (AspisRR.RealCoupling.progRun H (verifyI D i)).1 = true ↔
      AspisRefine.Transport.ModelAccepts D H i := by
  unfold verifyI AspisRefine.Transport.ModelAccepts
  rw [progRun_toHC, dsep_eq_dV_aspisR33]

/-- On every `callerFilter`-admitted context, `verifyI D (rustInput d c)` accepts on `H`
iff `Transport.ModelAccepts D H (callerImage d c)`. -/
theorem verifyI_rustInput_iff_modelAccepts (D : LiteralByteProtocol.Decoder)
    (d : Input) (c : EntryContext) (H : Bytes → State) (h : callerFilter c = false) :
    (AspisRR.RealCoupling.progRun H (verifyI D (rustInput d c))).1 = true ↔
      AspisRefine.Transport.ModelAccepts D H (callerImage d c) := by
  rw [verifyI_rustInput_eq_callerImage D d c h, verifyI_eval_iff_modelAccepts]

#check @verifier_erasure_off33
#print axioms verifier_erasure_off33
#check @verifyI_rustInput_eq_callerImage
#print axioms verifyI_rustInput_eq_callerImage
#check @entryImage_rustInput
#print axioms entryImage_rustInput
#check @verifyI_rustInput_iff_modelAccepts
#print axioms verifyI_rustInput_iff_modelAccepts

end AspisRRRustCtx
end
