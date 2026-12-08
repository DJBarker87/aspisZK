import AspisRRRustCtxSound
import AspisBlitzRustCleanSemantic

/-! Converse direction (single submission, one oracle, one earlier log, no
`simulate`, no `Adversary`):
* Under `ClaimsBoxOK` and the six adopted library rows, if `adm c = true`,
  `verifyI D (toInput rustParser (pubOf d c))` evaluates to `true` on `H`, and
  `rustVerdict H c = false`, then either `pre ++ (progRun H (verifyI D (rustInput d c))).2`
  contains a `BinCombinedMerkleCollision.Coll` at threshold `N + 1111`, or
  `AspisBlitzRustBad.circlePointsCoincideCtx d c H` holds.
* Without assuming `ClaimsBoxOK`: `rust_converse_dichotomy` splits on `ClaimsBoxOK`
  (which is independent of `c` and `H`): either `∀ c H, rustVerdict H c = false`
  (so any redirect/forgery event requiring a Rust-accepted submission is empty, mass 0),
  or the single-submission converse above holds for all `c`, `H`, `pre`, `N`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRRRustCtx
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRefine.Stage2 (EntryContext RustAccepts Bad)
open AspisBlitzRustConvW5 (callerImage callerImage_spec rustVerdict rustVerdict_image)
open AspisBlitzRustAlloc (callerFilter3_sub)
open AspisBlitzRustBad (circlePointsCoincideCtx)
open AspisBlitzRustClean (ClaimsBoxOK not_claimsBoxOK_verdict_false converseOffFilter3_circle_clean)
open AspisRR.RealKSBridge (verifyI)
open AspisRR.RealCoupling (progRun)
attribute [local instance] Classical.propDecidable

/-- `Bad` depends on `Input` only through `statement` and `stored`, so it agrees
definitionally on `rustInput d c` and `callerImage d c`. -/
theorem bad_rustInput_iff_callerImage (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) (d : Input) (c : EntryContext) (H : Bytes → State) :
    Bad D X c H (rustInput d c) ↔ Bad D X c H (callerImage d c) := Iff.rfl

/-- Without `ClaimsBoxOK`, Rust accepts no context on any oracle. -/
theorem rustVerdict_false_of_not_claimsBoxOK
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hnb : ¬ ClaimsBoxOK) (c : EntryContext) (H : Bytes → State) :
    rustVerdict H c = false :=
  not_claimsBoxOK_verdict_false ContractNe hnb c H

/-- Single-submission converse under `ClaimsBoxOK` and the six adopted rows,
for one earlier log `pre` consistent with `H` of length ≤ `N`. -/
theorem rust_converse_single
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hBox : ClaimsBoxOK)
    (c : EntryContext) (H : Bytes → State)
    (pre : List (Bytes × State)) (N : Nat)
    (hcons : ∀ a ∈ pre, a.2 = H a.1) (hlen : pre.length ≤ N)
    (hadm : adm c = true)
    (hmodel : (progRun H (verifyI D (rustInput d c))).1 = true)
    (hrust : rustVerdict H c = false) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N + 1111)
      (pre ++ (progRun H (verifyI D (rustInput d c))).2, ()) ∨
    circlePointsCoincideCtx d c H := by
  let X := (AspisRows40.Protocol.protocol D).extract
  have hS3 := (adm_eq_true_iff c).mp hadm
  have hf := callerFilter3_sub c hS3
  have himg_ci := callerImage_spec d c hf
  have himg_ri := entryImage_rustInput d c hf
  have hmodel_ci := (verifyI_rustInput_iff_modelAccepts D d c H hf).mp hmodel
  have hmodel_ri := (verifyI_eval_iff_modelAccepts D H (rustInput d c)).mp hmodel
  by_cases hb : Bad D X c H (callerImage d c)
  · left
    exact bad_to_log_coll D X ContractNe ContractMap ContractAny ContractUnwrap ContractClone
      c H (rustInput d c) pre N hcons hlen himg_ri hb (Or.inr hmodel_ri)
  · by_cases hco : circlePointsCoincideCtx d c H
    · right; exact hco
    · exfalso
      have hacc := converseOffFilter3_circle_clean D X d ContractNe ContractMap ContractAny
        ContractUnwrap ContractReserve ContractClone hBox c H hS3 himg_ci hb hco hmodel_ci
      rw [rustVerdict_image c H (callerImage d c) himg_ci] at hrust
      exact (of_decide_eq_false hrust) hacc

/-- Own-log specialization (`pre = []`, `N = 0`) of `rust_converse_single`. -/
theorem rust_converse_single_own
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hBox : ClaimsBoxOK)
    (c : EntryContext) (H : Bytes → State)
    (hadm : adm c = true)
    (hmodel : (progRun H (verifyI D (rustInput d c))).1 = true)
    (hrust : rustVerdict H c = false) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv 1111
      ((progRun H (verifyI D (rustInput d c))).2, ()) ∨
    circlePointsCoincideCtx d c H := by
  simpa only [List.nil_append, Nat.zero_add] using
    rust_converse_single D d ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone hBox c H [] 0 (fun _ h => nomatch h) (Nat.le_refl 0)
      hadm hmodel hrust

/-- Combined two-sided disagreement bound under `ClaimsBoxOK`: on any admitted
context `c`, any disagreement between `rustVerdict H c` and `verifyI D (rustInput d c)`
yields either a Merkle collision in `pre ++ verifierLog` or model acceptance with
coinciding circle points. -/
theorem rust_model_disagreement_single
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (hBox : ClaimsBoxOK)
    (c : EntryContext) (H : Bytes → State)
    (pre : List (Bytes × State)) (N : Nat)
    (hcons : ∀ a ∈ pre, a.2 = H a.1) (hlen : pre.length ≤ N)
    (hadm : adm c = true)
    (hne : rustVerdict H c ≠ (progRun H (verifyI D (rustInput d c))).1) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N + 1111)
      (pre ++ (progRun H (verifyI D (rustInput d c))).2, ()) ∨
    ((progRun H (verifyI D (rustInput d c))).1 = true ∧ circlePointsCoincideCtx d c H) := by
  cases hr : rustVerdict H c
  · cases hm : (progRun H (verifyI D (rustInput d c))).1
    · exact absurd (hr.trans hm.symm) hne
    · rcases rust_converse_single D d ContractNe ContractMap ContractAny ContractUnwrap
        ContractReserve ContractClone hBox c H pre N hcons hlen hadm hm hr with hcoll | hco
      · exact Or.inl hcoll
      · exact Or.inr ⟨rfl, hco⟩
  · cases hm : (progRun H (verifyI D (rustInput d c))).1
    · rcases (rustVerdict_sound_or_coll D d ContractNe ContractMap ContractAny ContractUnwrap
        ContractReserve ContractClone c H pre N hcons hlen hr).2 with hmt | hcoll
      · exact absurd (hm.symm.trans hmt) (by decide)
      · exact Or.inl hcoll
    · exact absurd (hr.trans hm.symm) hne

/-- `ClaimsBoxOK`-free dichotomy for redirect/forgery games: under only the six
adopted library rows, either Rust accepts NOTHING on any context and any oracle
(so any event requiring a Rust-accepted submission is empty), or the single-submission
converse holds for every admitted context, oracle, and consistent earlier log. -/
theorem rust_converse_dichotomy
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone) :
    (∀ c H, rustVerdict H c = false) ∨
    (∀ c H pre N, (∀ a ∈ pre, a.2 = H a.1) → pre.length ≤ N →
      adm c = true →
      (progRun H (verifyI D (rustInput d c))).1 = true →
      rustVerdict H c = false →
      BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N + 1111)
        (pre ++ (progRun H (verifyI D (rustInput d c))).2, ()) ∨
      circlePointsCoincideCtx d c H) := by
  by_cases hBox : ClaimsBoxOK
  · right
    intro c H pre N hcons hlen hadm hmodel hrust
    exact rust_converse_single D d ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone hBox c H pre N hcons hlen hadm hmodel hrust
  · left
    exact fun c H => rustVerdict_false_of_not_claimsBoxOK ContractNe hBox c H

#check @rust_converse_single
#print axioms rust_converse_single
#check @rust_model_disagreement_single
#print axioms rust_model_disagreement_single
#check @rust_converse_dichotomy
#print axioms rust_converse_dichotomy

end AspisRRRustCtx
end
