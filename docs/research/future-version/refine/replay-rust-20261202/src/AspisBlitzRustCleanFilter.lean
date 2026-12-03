import AspisBlitzRustAllocFinal

/-! Wave 18 (Part A, F2): Elimination of `ProposedClaimsBoxArray3Success`.
At its single call site (`r1_semantic.claims`), `Vec::into_boxed_slice` and
`Box::<[T; 3]>::try_from` are called on the single fixed zero-filled length-3 vector
produced by `aspis_core.r0.heap.filled _ 3#usize (Array.repeat 29#usize QM31.ZERO)`,
independent of both the entry context `c` and the oracle `H`.
We define `ClaimsBoxOK`, prove that every accepting run of the emitted verifier implies
`ClaimsBoxOK` (under adopted `sliceArrayNe`), that `¬ ClaimsBoxOK` forces
`rustVerdict H c = false` everywhere and `rustCampaignMassF = 0`, and that `ClaimsBoxOK`
directly yields `claims_converse_clean` without `ProposedClaimsBoxArray3Success`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustClean
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.SemanticTranscript AspisRefine.Relation
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound AspisV8R19.OracleFiniteSupport
open AspisRefine.Extension AspisV8PairedCommitment AspisBlitzRustCampW2
open AspisBlitzRustConvW2 AspisBlitzRustConvW4 AspisBlitzRustConvW5 AspisBlitzRustConvW6
open AspisBlitzRustConvW15 AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustAlloc
attribute [local instance] Classical.propDecidable

/-- The fixed zero-filled length-3 vector in `r1_semantic.claims` succeeds through
`filled`, `Vec::into_boxed_slice`, and `Box::<[T; 3]>::try_from` (independent of both
entry context `c` and oracle `H`). No length-preservation lemma on `into_boxed_slice` is
needed because `try_from 3#usize box = .ok (.Ok seed)` already yields a length-3 `Array`. -/
def ClaimsBoxOK : Prop :=
  ∃ (vec : alloc.vec.Vec (Array aspis_core.field.QM31 29#usize))
    (box : Slice (Array aspis_core.field.QM31 29#usize))
    (seed : Array (Array aspis_core.field.QM31 29#usize) 3#usize),
    aspis_core.r0.heap.filled
      (Array.Insts.CoreMarkerCopy 29#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
      3#usize (Array.repeat 29#usize aspis_core.field.QM31.ZERO) = .ok (.Ok vec) ∧
    alloc.vec.Vec.into_boxed_slice alloc.alloc.Global vec = .ok box ∧
    BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 3#usize box = .ok (.Ok seed)

/-- Successful `r1_semantic.claims` implies `ClaimsBoxOK`. -/
theorem claims_box_of_ok (p : r1_wire.Prefix)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (h : r1_semantic.claims p = .ok (.Ok claims)) :
    ClaimsBoxOK := by
  unfold r1_semantic.claims at h
  obtain ⟨r, _, h⟩ := (first_bind_return _ _ _).mp h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok vr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok] at h
    obtain ⟨r1, hr1, h⟩ := (first_bind_return _ _ _).mp h
    cases r1 with
    | Err e =>
      simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        aspis_r1_cost_probe.r1_semantic.claims.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok vec =>
      simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        bind_tc_eq, bind_ok] at h
      obtain ⟨box, hbox, h⟩ := (first_bind_return _ _ _).mp h
      obtain ⟨r2, hr2, h⟩ := (first_bind_return _ _ _).mp h
      cases r2 with
      | Err e =>
        simp! only [core.result.Result.map_err, bind_tc_eq, Aeneas.Std.bind_assoc] at h
        obtain ⟨e', _, h⟩ := (first_bind_return _ _ _).mp h
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h
      | Ok seed =>
        exact ⟨vec, box, seed, hr1, hbox, hr2⟩

/-- Every accepting run of the emitted Rust verifier implies `ClaimsBoxOK`. -/
theorem rustAccepts_implies_claimsBoxOK
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (c : EntryContext) (H : Bytes → State) (input : Input)
    (h : RustAccepts c H input) :
    ClaimsBoxOK := by
  obtain ⟨pub, proof, _, hvh, _⟩ := rust_accepts_cut c H input h
  obtain ⟨_, prepared, gout, scratch, _, source, _, _, hpath, _, hcont, _⟩ :=
    Parser.verify_success_parser_cut ContractNe (dig H) pub proof () .NONE hvh
  have hbuf := Parser.allocated_cut_buffered proof scratch source hpath
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprefix⟩ :=
    (Parser.packed_buffered_path_iff ContractNe proof source).mp hbuf
  obtain ⟨sem, hs, _⟩ := Parser.prepare_prefix_success (dig H) pub () .NONE _ gout source prepared hcont
  have hverify := Parser.prefix_semantic_call (dig H) pub () source sem hprefix hs
  obtain ⟨p, _, _, _, _, _, _, claims, _, _, _, _, _, _, _, _, _, hclaims, _⟩ :=
    verified_carried_fields H pub source.1.semantic sem hverify
  exact claims_box_of_ok p claims hclaims

/-- If `¬ ClaimsBoxOK`, the emitted Rust verifier rejects every entry context under every oracle. -/
theorem not_claimsBoxOK_verdict_false
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hnb : ¬ ClaimsBoxOK) (c : EntryContext) (H : Bytes → State) :
    rustVerdict H c = false := by
  unfold rustVerdict
  exact decide_eq_false (fun ⟨input, hacc⟩ =>
    hnb (rustAccepts_implies_claimsBoxOK ContractNe c H input hacc))

private theorem shadow_reply_eq_clean {I A C : Type} (V : C → Program I A Bool) (R : C → Bool)
    (adv : Adversary I A C) (H : I → A) (n : Nat)
    (own full : Log I A) (hist : List (C × Bool)) :
    ∀ r ∈ shadow V R adv H n own full hist, r.reply = R r.context := by
  induction n generalizing own full hist with
  | zero => intro r hr; cases hr
  | succ n ih =>
    intro r hr
    simp only [shadow, List.mem_cons] at hr
    rcases hr with rfl | hr
    · rfl
    · exact ih _ _ _ r hr

/-- If `¬ ClaimsBoxOK`, `rustCampaignMassF S` is identically `0` for every filter `S`. -/
theorem rustCampaignMassF_eq_zero_of_not_claimsBoxOK
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hnb : ¬ ClaimsBoxOK)
    (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    rustCampaignMassF S D d adv k g = 0 := by
  unfold rustCampaignMassF
  have hzero : ∀ h : {q // q ∈ embDomainF S D d adv k} → State,
      mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        indicator (rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins)) = 0 := by
    intro h
    have hinner : ∀ coins : GSConcreteByteDecoderBank.RawCoins,
        indicator (rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins) = 0 := by
      intro coins
      have hnf : ¬ rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins := by
        rintro ⟨r, hr, hfail⟩
        have hrep := shadow_reply_eq_clean (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] [] r hr
        have hfv := not_claimsBoxOK_verdict_false ContractNe hnb r.context
          (extendWith (embDomainF S D d adv k) h g)
        rw [hfv] at hrep
        exact Bool.noConfusion (hfail.1.symm.trans hrep)
      simp [indicator, hnf]
    simp only [hinner, mean_const]
  simp only [hzero, mean_const]

/-- Replacement for `claims_converse_alloc` using `ClaimsBoxOK` directly (no `box3`,
no `hAlloc`, no `reserve`). -/
theorem claims_converse_clean
    (hBox : ClaimsBoxOK)
    (p : r1_wire.Prefix) (vr : r1_wire.ValidatedRecord)
    (c0 c1 c2 : Array aspis_core.field.QM31 29#usize)
    (hvr : r1_wire.Prefix.validated_record p 25#u8 = .ok (.Ok vr))
    (h0 : r1_wire.ValidatedRecord.decode_k 29#usize vr 0#usize = .ok (.Ok c0))
    (h1 : r1_wire.ValidatedRecord.decode_k 29#usize vr 29#usize = .ok (.Ok c1))
    (h2 : r1_wire.ValidatedRecord.decode_k 29#usize vr 58#usize = .ok (.Ok c2)) :
    ∃ claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize,
      r1_semantic.claims p = .ok (.Ok claims) ∧
      ∀ j : Fin 3, arrayAt claims j = ![c0, c1, c2] j := by
  obtain ⟨vec, box, seed, hvec, hbox, hseed⟩ := hBox
  let s1 := Aeneas.Std.Array.set seed 0#usize c0
  let s2 := Aeneas.Std.Array.set s1 1#usize c1
  let s3 := Aeneas.Std.Array.set s2 2#usize c2
  refine ⟨s3, ?_, ?_⟩
  · unfold r1_semantic.claims
    rw [hvr]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine (first_bind_return _ _ _).2 ⟨.Ok vec, hvec, ?_⟩
    simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    refine (first_bind_return _ _ _).2 ⟨box, hbox, ?_⟩
    refine (first_bind_return _ _ _).2 ⟨.Ok seed, hseed, ?_⟩
    simp! only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, h0]
    rw [Array.index_mut_usize, array_index_at seed 0#usize (by scalar_tac)]
    simp! only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, uncurry, h1,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [Array.index_mut_usize, array_index_at s1 1#usize (by scalar_tac)]
    simp! only [bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, uncurry, h2,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [array_update_at s2 2#usize (by scalar_tac), bind_ok]
  · intro j
    fin_cases j <;> simp [s3, s2, s1, arrayAt_set]

#check @ClaimsBoxOK
#check @rustAccepts_implies_claimsBoxOK
#check @not_claimsBoxOK_verdict_false
#check @claims_converse_clean
#print axioms rustAccepts_implies_claimsBoxOK
end AspisBlitzRustClean
end
