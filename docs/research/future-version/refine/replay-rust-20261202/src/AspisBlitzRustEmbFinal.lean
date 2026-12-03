import AspisBlitzRustEmbReplay
import AspisBlitzRustConvW5Campaign
import AspisBlitzRustConvModelBad
import AspisBlitzRustConvW6Claims
import AspisBlitzRustCampW3ModelFeedback
import AspisBlitzRustCampModelBridge
import AspisRR190Extract
import AspisRR224Exp
import AspisRRKS3Events
import AspisStage2TransportOC

/-! The campaign end of the Rust verifier argument, CONDITIONAL on the open
`ConverseOffFilter` (with Bad' = False) and the two proposed library rows.
(1) bad-event join: Stage2.Bad on an admitted entry image, with Rust OR model
acceptance, lies in the model log of the submission's prefix prover;
(2) filtered embedding: `embed` (AspisBlitzRustEmbReplay) over the PADDED
model verifier; (3) the campaign theorem.  The ghost log read by the extractor
is the adversary's reads interleaved with the MODEL verifier's reads on the
image of each admitted entry and on the fixed fallback input for each
caller-rejected entry (padding).  Target not yet established. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustEmb
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension AspisV8PairedCommitment
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Padded model verifier: caller-rejected entries run the model verifier on
the fallback input and answer false; admitted entries run it on their image. -/
def paddedModel (D : LiteralByteProtocol.Decoder) (d : Input) (c : EntryContext) :
    Program Bytes State Bool :=
  if callerFilter c = true then bind (modelOnImage D d c) (fun _ => .done false)
  else modelOnImage D d c

theorem paddedModel_log (D : LiteralByteProtocol.Decoder) (d : Input) (H : Bytes → State)
    (c : EntryContext) :
    (eval H (paddedModel D d c)).1 =
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (callerImage d c))).1 := by
  cases hc : callerFilter c
  · simp only [paddedModel, hc, modelOnImage]
    rfl
  · simp only [paddedModel, hc, modelOnImage, ite_true, AspisV8R19.OracleProgramOps.eval_bind,
      eval, List.append_nil]

theorem paddedModel_filtered (D : LiteralByteProtocol.Decoder) (d : Input) (H : Bytes → State)
    (c : EntryContext) (hc : callerFilter c = true) : (eval H (paddedModel D d c)).2 = false := by
  simp [paddedModel, hc, AspisV8R19.OracleProgramOps.eval_bind, eval]

theorem paddedModel_admitted (D : LiteralByteProtocol.Decoder) (d : Input)
    (c : EntryContext) (hc : callerFilter c = false) : paddedModel D d c = modelOnImage D d c := by
  simp [paddedModel, hc]

theorem paddedModel_reads (D : LiteralByteProtocol.Decoder) (d : Input) (H : Bytes → State)
    (c : EntryContext) : (eval H (paddedModel D d c)).1.length ≤ 1111 := by
  rw [paddedModel_log]
  exact AspisRR.RoundKS4.pass_length D _ H

theorem filtered_none {C : Type} (V : C → Program Bytes State Bool) :
    filtered (fun _ => false) V = V := by
  funext c
  simp [filtered]

theorem embHitsBadMono {I A : Type} [DecidableEq I]
    (b c : I → Table I A → A → Prop) (h : ∀ a t f, b a t f → c a t f)
    (t : Table I A) (tr : List (I × A)) : hitsBad b t tr → hitsBad c t tr := by
  induction tr generalizing t with
  | nil => exact False.elim
  | cons cell rest ih =>
      rintro (⟨fresh, bad⟩ | later)
      · exact Or.inl ⟨fresh, h _ _ _ bad⟩
      · exact Or.inr (ih _ later)

theorem coll_mono {O O' : Type} (iv : State) {N N' : Nat} (hN : N ≤ N')
    (v : View Bytes State O) (o' : O')
    (h : BinCombinedMerkleCollision.Coll iv N v) :
    BinCombinedMerkleCollision.Coll iv N' (v.1, o') := by
  change hitsBad _ emptyTable v.1 at h
  change hitsBad _ emptyTable v.1
  refine embHitsBadMono _ _ ?_ _ _ h
  intro a t f hb
  unfold AspisR1.AllAddressCollision.bad AspisR1.AllAddressCollision.Small at hb ⊢
  obtain ⟨⟨s, hs, hcov⟩, rest⟩ := hb
  exact ⟨⟨s, lt_of_lt_of_le hs hN, hcov⟩, rest⟩

/-! ## (1) The bad-event join -/

theorem accept_of_model (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (hm : Transport.ModelAccepts D H (eval H P).2) :
    (AspisR33.Run.run40 D (OraclePortStoredAdmissionC4.canon P) H).2.2 = true := by
  simp only [AspisR33.Run.run40, AspisR33.HitMass.original_eval,
    OraclePortStoredAdmissionC4.canon_eval, AspisRR.Round224.verifier_canonInput]
  exact hm

/-- Stage2.Bad of an admitted entry image IS the model's reached-transcript
duplicate event `reachedBad` of the same prover (via `image_reached`). -/
theorem bad_reached (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (P : Prover) (c : EntryContext) (H : Bytes → State)
    (himg : EntryImage c (eval H P).2) (hb : Bad D X c H (eval H P).2) :
    reachedBad D P H := by
  obtain ⟨_, pub, proof, _, image⟩ := himg
  obtain ⟨mpub, parsed, hpub, hp, stored, statement, _⟩ := id image
  have hr := image_reached D X P H pub proof mpub parsed hpub hp image
  obtain ⟨bp, bq, hbp, hbq, hbad⟩ := hb
  have hbp' : AspisOneTx.parseSummed (codecModelBytes proof) = some bp := by
    rw [← stored]
    exact hbp
  have ep : bp = parsed := Option.some.inj (hbp'.symm.trans hp)
  subst ep
  refine ⟨_, _, ?_, ?_, hbad⟩
  · simpa only [AspisR33.Run.input, OraclePortStoredAdmissionC4.canon_eval,
      OraclePortStoredAdmissionC4.canonInput] using hbp
  · rw [hr]
    rw [stored, statement] at hbq
    exact hbq

/-- The join: Bad on an admitted image, with Rust acceptance OR model
acceptance, gives a collision in the MODEL log of the prover's run (prover
reads, then one model verifier pass). -/
theorem bad_join (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (P : Prover) (N : Nat) (hq : ∀ H : Bytes → State, (eval H P).1.length ≤ N)
    (c : EntryContext) (H : Bytes → State)
    (himg : EntryImage c (eval H P).2) (hb : Bad D X c H (eval H P).2)
    (acc : RustAccepts c H (eval H P).2 ∨ Transport.ModelAccepts D H (eval H P).2) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (N+1111)
      (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)) := by
  have hexp : RecordedBinaryExperimentBin.binaryCollision (N+1111) (eval H (AspisR33.exp D P)) := by
    rcases acc with ha | hm
    · exact covered D X Join.public_endpoint
        (fun pub proof H => Messages.hsem_with_library_digest
          ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
          (fun sp _ lambda chi cl cc =>
            Semantic.SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc))
        (Messages.hmerkle ContractNe ContractMap ContractAny D X) ContractNe P N hq c H ha hb
    · exact model_accepted_bad_covered D P N hq H (accept_of_model D P H hm)
        (bad_reached D X P c H himg hb)
  change hitsBad _ emptyTable (eval H (AspisR33.exp D P)).1 at hexp
  rw [AspisRR.Round190.exp_log, AspisRR.Round224.verifier_canonInput,
    AspisR33.HitMass.original_eval] at hexp
  change hitsBad _ emptyTable (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1
  rw [AspisR33.HitMass.original_eval]
  exact AspisRR.RoundKS3.hitsBad_dup _ _ _ _ hexp

/-- Placement in the campaign: a submission of the padded model-feedback
simulation with an admitted entry, Bad, and Rust or model acceptance has a
collision in its own recorded prefix log, at the coupling's threshold. -/
theorem run_cov (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModel D d) id adv H k [] [] ≤ Q)
    (H : Bytes → State) (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ (eval H (simulate (paddedModel D d) id adv k [] [] [])).2)
    (hS : callerFilter r.context = false)
    (hb : Bad D X r.context H (callerImage d r.context))
    (acc : RustAccepts r.context H (callerImage d r.context) ∨
      Transport.ModelAccepts D H (callerImage d r.context)) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) := by
  obtain ⟨hruns, _⟩ := camp_embed_zero D AspisR33.dV_aspisR33 (paddedModel D d) adv
    (callerImage d) H (paddedModel_log D d H) k
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  have hcamp : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModel D d) adv (callerImage d)) k [] [])).2[i]? =
        some (toRun D AspisR33.dV_aspisR33 (callerImage d) H r) := by
    simp [hruns, hi]
  have hik : i < k := by
    by_contra hge
    have hle : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
        (embed (paddedModel D d) adv (callerImage d)) k [] [])).2.length ≤ i := by
      rw [AspisRR.RoundKS2.camp_length]
      omega
    rw [List.getElem?_eq_none hle] at hcamp
    cases hcamp
  have heq := Option.some.inj (hcamp.symm.trans (AspisRR.RoundKS2.camp_get D AspisR33.dV_aspisR33
    (embed (paddedModel D d) adv (callerImage d)) H k [] [] i hik))
  have hlog : r.log = (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33
      (AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
        (embed (paddedModel D d) adv (callerImage d)) i [] []))).1 := by
    have h1 := congrArg Prod.fst heq
    simpa only [toRun, List.nil_append] using h1
  have himgP : callerImage d r.context = (eval H (AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
      (embed (paddedModel D d) adv (callerImage d)) i [] [])).2 := by
    have h1 := congrArg (fun v : RunView => v.2.1) heq
    simpa only [toRun, AspisR33.HitMass.original_eval] using h1
  have hq : ∀ H' : Bytes → State, (eval H' (AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
      (embed (paddedModel D d) adv (callerImage d)) i [] [])).1.length ≤ Q + i*1111 := by
    intro H'
    have h1 := AspisBlitzRustCampW3.model_prefix_reads D
      (embed (paddedModel D d) adv (callerImage d)) H' k [] [] i hik
    rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision] at h1
    have h2 := (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModel D d) adv
      (callerImage d) H' (paddedModel_log D d H') k).2
    have h3 := budget H'
    omega
  rw [himgP] at hb acc
  have spec := callerImage_spec d r.context hS
  rw [himgP] at spec
  have hc := bad_join D X ContractNe ContractMap ContractAny ContractUnwrap ContractClone
    _ (Q + i*1111) hq r.context H spec hb acc
  rw [hlog]
  exact coll_mono _ (by omega) _ _ hc

/-- Every disagreement of the Rust verdict with the padded model verdict is
covered (the coupling's `covered` premise), from the adopted rows, the
allocation proposal and the converse residual with Bad' = False. -/
theorem disagreement_covered (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X callerFilter (callerImage d) (fun _ _ => False))
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModel D d) id adv H k [] [] ≤ Q) :
    ∀ H r, r ∈ (eval H (simulate (filtered (fun _ => false) (paddedModel D d)) id adv k [] [] [])).2 →
      rustVerdict H r.context ≠ r.reply →
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) := by
  intro H r hr ne
  rw [filtered_none] at hr
  have reply := submission_reply (paddedModel D d) adv H k [] [] [] r hr
  cases hS : callerFilter r.context
  · have spec := callerImage_spec d r.context hS
    rw [paddedModel_admitted D d r.context hS] at reply
    by_cases hb : Bad D X r.context H (callerImage d r.context)
    · refine run_cov D X d ContractNe ContractMap ContractAny ContractUnwrap ContractClone
        adv k Q budget H r hr hS hb ?_
      cases hv : rustVerdict H r.context
      · right
        rw [hv] at ne
        have hrep : r.reply = true := by
          cases h' : r.reply
          · exact absurd h'.symm ne
          · rfl
        rw [reply] at hrep
        exact hrep
      · left
        rw [rustVerdict_image r.context H _ spec] at hv
        exact of_decide_eq_true hv
    · exfalso
      have veq := rust_model_verdict_eq_off_of_converse D X callerFilter (callerImage d)
        (fun _ _ => False) ContractNe ContractMap ContractAny ContractUnwrap ContractReserve
        ContractClone alloc conv r.context H hS spec hb (fun h => h)
      exact ne (veq.trans reply.symm)
  · exfalso
    apply ne
    rw [callerFilter_verdict_false r.context hS H, reply, paddedModel_filtered D d H r.context hS]

/-! ## (3) The campaign theorem -/

/-- Finite domain covering both model programs (padded simulation, embedded campaign). -/
def embDomain (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) : Finset Bytes :=
  support (simulate (paddedModel D d) id adv k [] [] []) ∪
    support (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModel D d) adv (callerImage d)) k [] [])

/-- A Rust-feedback record as a run view: ghost model log, image input, RUST verdict. -/
def rustRunView (d : Input) (r : Submission Bytes State EntryContext Bool) : RunView :=
  (r.log, (callerImage d r.context, r.reply))

/-- Some submission accepted by the RUST verifier whose node extraction, run on
that submission's ghost model log, fails. -/
def rustFails (D : LiteralByteProtocol.Decoder) (d : Input)
    (runs : List (Submission Bytes State EntryContext Bool))
    (coins : GSConcreteByteDecoderBank.RawCoins) : Prop :=
  ∃ r ∈ runs, AspisRR.RoundKSC2.nodeFails D (rustRunView d r) coins

/-- Mass over the uniform oracle on `embDomain` (extension `g` outside) and the
extractor coins, in the Rust-feedback campaign with ghost model log. -/
def rustCampaignMass (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (rustFails D d (shadow (paddedModel D d)
        (rustVerdict (extendWith (embDomain D d adv k) h g)) adv
        (extendWith (embDomain D d adv k) h g) k [] [] []) coins)))

theorem sim_to_camp (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hf : rustFails D d (eval H (simulate (paddedModel D d) id adv k [] [] [])).2 coins) :
    ∃ v ∈ (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModel D d) adv (callerImage d)) k [] [])).2,
        AspisRR.RoundKSC2.nodeFails D v coins := by
  obtain ⟨r, hr, hn⟩ := hf
  obtain ⟨hruns, _⟩ := camp_embed_zero D AspisR33.dV_aspisR33 (paddedModel D d) adv
    (callerImage d) H (paddedModel_log D d H) k
  have hreply := submission_reply (paddedModel D d) adv H k [] [] [] r hr
  have hacc : r.reply = true := by
    have hn' := hn
    obtain ⟨h1, _⟩ := hn'
    exact h1
  have hrv : rustRunView d r = toRun D AspisR33.dV_aspisR33 (callerImage d) H r := by
    cases hS : callerFilter r.context
    · rw [paddedModel_admitted D d r.context hS] at hreply
      simp only [rustRunView, toRun, hreply, modelOnImage]
    · rw [paddedModel_filtered D d H r.context hS] at hreply
      rw [hreply] at hacc
      cases hacc
  refine ⟨toRun D AspisR33.dV_aspisR33 (callerImage d) H r, ?_, ?_⟩
  · rw [hruns]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  · rw [← hrv]
    exact hn

theorem mean_add_const_le {X : Type} [Fintype X] (f : X → ℚ) (c : ℚ) (hc : 0 ≤ c) :
    mean (fun x => f x + c) ≤ mean f + c := by
  rw [FS.mean_add]
  rcases isEmpty_or_nonempty X with he | hne
  · simp only [mean, Finset.univ_eq_empty, Finset.sum_empty, zero_div, zero_add]
    exact hc
  · simp only [mean_const, le_refl]

theorem support_sim_sub (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) :
    support (simulate (filtered (fun _ => false) (paddedModel D d)) id adv k [] [] []) ⊆
      embDomain D d adv k := by
  rw [filtered_none]
  intro x hx
  unfold embDomain
  exact Finset.mem_union_left _ hx

theorem support_camp_sub (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) :
    support (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModel D d) adv (callerImage d)) k [] []) ⊆ embDomain D d adv k := by
  intro x hx
  unfold embDomain
  exact Finset.mem_union_right _ hx

/-- Coupling step (per extractor coin): Rust-feedback ghost campaign vs the
padded model-feedback simulation, error kappa(Q+1111k). -/
theorem coupling_step (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X callerFilter (callerImage d) (fun _ _ => False))
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) (coins : GSConcreteByteDecoderBank.RawCoins) :
    mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        indicator (rustFails D d (shadow (paddedModel D d)
          (rustVerdict (extendWith (embDomain D d adv k) h g)) adv
          (extendWith (embDomain D d adv k) h g) k [] [] []) coins)) ≤
      mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        indicator (rustFails D d (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2 coins)) +
        BinCombinedMerkleCollision.kappa (Q+k*1111) := by
  have cov := disagreement_covered D X d ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone alloc conv adv k Q (fun H => budget H _)
  have h := logged_campaign_mass (paddedModel D d) (fun _ => false) rustVerdict adv k Q 1111
    SelectedTranscriptParams.params.iv (paddedModel_reads D d) (fun H => budget H _) cov
    (embDomain D d adv k) (support_sim_sub D d adv k) g (fun _ runs => rustFails D d runs coins)
  rw [filtered_none] at h
  exact h

/-- Embedding step (per coin): the padded simulation's event implies the
model campaign event of `embed`. -/
theorem embed_step (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        indicator (rustFails D d (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2 coins)) ≤
      mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        indicator (∃ v ∈ (eval (extendWith (embDomain D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModel D d) adv (callerImage d)) k [] [])).2,
          AspisRR.RoundKSC2.nodeFails D v coins)) :=
  FS.mean_mono (fun h => FS.indicator_mono (sim_to_camp D d adv k _ coins))

theorem win_eq (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    AspisRR.RoundKSC2.nodeCampaignWin D (embed (paddedModel D d) adv (callerImage d)) k =
      mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        AspisRR.RoundKSC2.nodeCampMass D (eval (extendWith (embDomain D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModel D d) adv (callerImage d)) k [] [])).2) := by
  unfold AspisRR.RoundKSC2.nodeCampaignWin
  rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision]
  exact (finite_support_extension_law _ _ (support_camp_sub D d adv k) g
    (fun v => AspisRR.RoundKSC2.nodeCampMass D v.2)).symm

/-- Read bound Q' = Q: the embedded model adversary reads exactly what the
context adversary reads in the padded model-feedback simulation. -/
theorem embed_reads (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q) :
    ∀ H : Bytes → State, AspisRR.RoundKS4.advReads D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode)
      (embed (paddedModel D d) adv (callerImage d)) H k [] [] ≤ Q := by
  intro H
  rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision,
    (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModel D d) adv (callerImage d) H
      (paddedModel_log D d H) k).2]
  exact budget H _

theorem comm_eq (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
          indicator (∃ v ∈ (eval (extendWith (embDomain D d adv k) h g)
            (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
              (embed (paddedModel D d) adv (callerImage d)) k [] [])).2,
            AspisRR.RoundKSC2.nodeFails D v coins))) =
      AspisRR.RoundKSC2.nodeCampaignWin D (embed (paddedModel D d) adv (callerImage d)) k := by
  rw [win_eq D d adv k g]
  unfold AspisRR.RoundKSC2.nodeCampMass
  exact mean_comm _

/-- THE THEOREM (conditional).  For every adversary against the RUST verifier
making at most Q oracle reads whatever verdicts it receives, and k ≥ 1
submissions: the mass of some Rust-accepted submission whose node extraction
on its ghost model log fails is at most (Q+k)/2^100 + kappa(Q+1111k).
Hypotheses: six adopted rows, the allocation proposal, the boxed-slice
proposal, and the open converse residual (given the boxed-slice proposal). -/
theorem rust_campaign_soundness_conditional
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (box : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (conv : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success →
      ConverseOffFilter D X callerFilter (callerImage d) (fun _ _ => False))
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    rustCampaignMass D d adv k g ≤
      ((Q:ℚ) + (k:ℚ))/(2:ℚ)^100 + BinCombinedMerkleCollision.kappa (Q+k*1111) := by
  have hkap : (0:ℚ) ≤ BinCombinedMerkleCollision.kappa (Q+k*1111) := by
    unfold BinCombinedMerkleCollision.kappa
    positivity
  have d4 := AspisRR.RoundKSC5.campaign_D4_final D
    (embed (paddedModel D d) adv (callerImage d)) k Q hk (embed_reads D d adv k Q budget)
  have s1 := fun coins => (coupling_step D X d ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone alloc (conv box) adv k Q budget g coins).trans
      (add_le_add (embed_step D d adv k g coins) le_rfl)
  unfold rustCampaignMass
  rw [mean_comm]
  refine (FS.mean_mono s1).trans ((mean_add_const_le _ _ hkap).trans ?_)
  rw [comm_eq D d adv k g]
  exact add_le_add d4 le_rfl

#check @bad_reached
#print axioms bad_reached
#check @bad_join
#print axioms bad_join
#check @run_cov
#print axioms run_cov
#check @disagreement_covered
#print axioms disagreement_covered
#check @sim_to_camp
#print axioms sim_to_camp
#check @rust_campaign_soundness_conditional
#print axioms rust_campaign_soundness_conditional

end AspisBlitzRustEmb
end
