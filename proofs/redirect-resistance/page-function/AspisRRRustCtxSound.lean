import AspisRRRustCtxParser
import AspisBlitzRustEmbFinal

/-! Sound direction (single submission, no probability, no `simulate`, no `Adversary`):
under the six adopted library-contract rows of `rust_campaign_soundness_final`,
`rustVerdict H c = true` implies `adm c = true` unconditionally, and implies that
either `verifyI D (toInput rustParser (pubOf d c))` evaluates to `true` on `H`,
or a Merkle leaf-duplicate collision (`BinCombinedMerkleCollision.Coll`) occurs in
`pre ++ (progRun H (verifyI D (rustInput d c))).2` (and in particular in the
verifier's own read log of length ≤ 1111 when `pre = []`).

Note: the forward refinement `forward_lib` in the frozen pin requires
`¬ Bad D X c H input` (no Merkle leaf-duplicate collision), because Rust's merged
Merkle verifier deduplicates equal-index occurrences by digest equality. Hence
the collision-free conclusion is `adm c = true ∧ (verifyI = true ∨ Coll)`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRRRustCtx
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisR1
open AspisR1.OraclePortStoredExperimentC4 (Input Prover)
open AspisRefine.Stage2 (EntryContext RustAccepts Bad)
open AspisBlitzRustConv (EntryImage)
open AspisBlitzRustConvW5 (rustVerdict rustVerdict_image forward_lib)
open AspisBlitzRustAlloc (callerFilter3 callerFilter3_verdict_false)
open AspisRR.RealKSBridge (verifyI progRun_toHC)
open AspisRR.RealCoupling (progRun)
attribute [local instance] Classical.propDecidable

/-- A deterministic prover that replays a fixed query list and outputs `i`. -/
def replayProver (qs : List Bytes) (i : Input) : Prover :=
  match qs with
  | [] => .done i
  | q :: rest => .ask q (fun _ => replayProver rest i)

theorem replayProver_eval_snd (H : Bytes → State) (qs : List Bytes) (i : Input) :
    (eval H (replayProver qs i)).2 = i := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp only [replayProver, eval, ih]

theorem replayProver_eval_len (H : Bytes → State) (qs : List Bytes) (i : Input) :
    (eval H (replayProver qs i)).1.length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp only [replayProver, eval, List.length_cons, ih]

theorem replayProver_eval_fst (H : Bytes → State) (pre : List (Bytes × State)) (i : Input)
    (hcons : ∀ a ∈ pre, a.2 = H a.1) :
    (eval H (replayProver (pre.map Prod.fst) i)).1 = pre := by
  induction pre with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.2 = H a.1 := hcons a (List.mem_cons_self ..)
    have hrest : ∀ b ∈ rest, b.2 = H b.1 := fun b hb => hcons b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, replayProver, eval, ih hrest]
    cases a with
    | mk q s =>
      simp only at ha
      rw [ha]

/-- Single-submission collision bridge: if `EntryImage c i`, `Bad D X c H i`, and
either Rust or the model accepts `i` on `H`, then for any earlier log `pre`
consistent with `H` of length ≤ `N`, the combined log
`pre ++ (progRun H (verifyI D i)).2` contains a `BinCombinedMerkleCollision.Coll`
at threshold `N + 1111`. -/
theorem bad_to_log_coll (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (c : EntryContext) (H : Bytes → State) (i : Input)
    (pre : List (Bytes × State)) (N : Nat)
    (hcons : ∀ a ∈ pre, a.2 = H a.1) (hlen : pre.length ≤ N)
    (himg : EntryImage c i) (hb : Bad D X c H i)
    (acc : RustAccepts c H i ∨ AspisRefine.Transport.ModelAccepts D H i) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N + 1111)
      (pre ++ (progRun H (verifyI D i)).2, ()) := by
  let P : Prover := replayProver (pre.map Prod.fst) i
  have hq : ∀ H' : Bytes → State, (eval H' P).1.length ≤ N := by
    intro H'
    rw [replayProver_eval_len, List.length_map]
    exact hlen
  have hP2 : (eval H P).2 = i := replayProver_eval_snd H _ i
  have hP1 : (eval H P).1 = pre := replayProver_eval_fst H pre i hcons
  have hc := AspisBlitzRustEmb.bad_join D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractClone P N hq c H (by rwa [hP2]) (by rwa [hP2]) (by rwa [hP2])
  have hc' := AspisBlitzRustEmb.coll_mono SelectedTranscriptParams.params.iv le_rfl _ () hc
  have hlog : (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 =
      pre ++ (progRun H (verifyI D i)).2 := by
    rw [AspisR33.HitMass.original_eval, hP1, hP2]
    unfold verifyI
    rw [progRun_toHC, dsep_eq_dV_aspisR33]
  rwa [hlog] at hc'

/-- Unconditional admissibility of any Rust-accepted context (under `ContractNe`
and `ContractReserve`). -/
theorem rustVerdict_true_adm
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (c : EntryContext) (H : Bytes → State)
    (hacc : rustVerdict H c = true) : adm c = true := by
  cases hf : callerFilter3 c
  · exact (adm_eq_true_iff c).mpr hf
  · rw [callerFilter3_verdict_false ContractNe ContractReserve c hf H] at hacc
    exact absurd hacc (by decide)

/-- Sound direction off `Bad`: if `rustVerdict H c = true` and `¬ Bad D X c H (rustInput d c)`,
then `adm c = true` and `verifyI D (rustInput d c)` accepts on `H`. -/
theorem rustVerdict_sound_offBad
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (c : EntryContext) (H : Bytes → State)
    (hacc : rustVerdict H c = true)
    (hnbad : ¬ Bad D X c H (rustInput d c)) :
    adm c = true ∧ (progRun H (verifyI D (rustInput d c))).1 = true := by
  have hadm := rustVerdict_true_adm ContractNe ContractReserve c H hacc
  have hf := adm_implies_callerFilter_false c hadm
  have himg := entryImage_rustInput d c hf
  have hrust : RustAccepts c H (rustInput d c) := by
    rw [rustVerdict_image c H (rustInput d c) himg] at hacc
    exact of_decide_eq_true hacc
  have hmodel := forward_lib D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone c H (rustInput d c) hrust hnbad
  exact ⟨hadm, (verifyI_eval_iff_modelAccepts D H (rustInput d c)).mpr hmodel⟩

/-- Sound direction with prefix log: under only the six adopted library rows,
`rustVerdict H c = true` implies `adm c = true` and either `verifyI D (rustInput d c)`
evaluates to `true` on `H` or a Merkle collision occurs in `pre ++ verifierLog`. -/
theorem rustVerdict_sound_or_coll
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (c : EntryContext) (H : Bytes → State)
    (pre : List (Bytes × State)) (N : Nat)
    (hcons : ∀ a ∈ pre, a.2 = H a.1) (hlen : pre.length ≤ N)
    (hacc : rustVerdict H c = true) :
    adm c = true ∧
      ((progRun H (verifyI D (rustInput d c))).1 = true ∨
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N + 1111)
          (pre ++ (progRun H (verifyI D (rustInput d c))).2, ())) := by
  let X := (AspisRows40.Protocol.protocol D).extract
  have hadm := rustVerdict_true_adm ContractNe ContractReserve c H hacc
  refine ⟨hadm, ?_⟩
  by_cases hb : Bad D X c H (rustInput d c)
  · right
    have hf := adm_implies_callerFilter_false c hadm
    have himg := entryImage_rustInput d c hf
    have hrust : RustAccepts c H (rustInput d c) := by
      rw [rustVerdict_image c H (rustInput d c) himg] at hacc
      exact of_decide_eq_true hacc
    exact bad_to_log_coll D X ContractNe ContractMap ContractAny ContractUnwrap ContractClone
      c H (rustInput d c) pre N hcons hlen himg hb (Or.inl hrust)
  · left
    exact (rustVerdict_sound_offBad D X d ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone c H hacc hb).2

/-- Own-log specialization (`pre = []`, `N = 0`) of `rustVerdict_sound_or_coll`. -/
theorem rustVerdict_sound_or_own_coll
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (c : EntryContext) (H : Bytes → State)
    (hacc : rustVerdict H c = true) :
    adm c = true ∧
      ((progRun H (verifyI D (rustInput d c))).1 = true ∨
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv 1111
          ((progRun H (verifyI D (rustInput d c))).2, ())) := by
  simpa only [List.nil_append, Nat.zero_add] using
    rustVerdict_sound_or_coll D d ContractNe ContractMap ContractAny ContractUnwrap
      ContractReserve ContractClone c H [] 0 (fun _ h => nomatch h) (Nat.le_refl 0) hacc

#check @rustVerdict_true_adm
#print axioms rustVerdict_true_adm
#check @rustVerdict_sound_offBad
#print axioms rustVerdict_sound_offBad
#check @rustVerdict_sound_or_coll
#print axioms rustVerdict_sound_or_coll
#check @rustVerdict_sound_or_own_coll
#print axioms rustVerdict_sound_or_own_coll

end AspisRRRustCtx
end
