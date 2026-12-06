import AspisBlitzRustBadCircle

/-! Filter-parametric generalisation of the Rust campaign coupling and
circle-coincidence mass bound. Used to instantiate the campaign soundness
theorem at `callerFilter2` (which adds the transition-consistency check).
Note: the coupling only requires `∀ c H, S c = true → rustVerdict H c = false`
(that the Rust verdict on a filtered input is false for every oracle), not that
Rust rejects before reading the oracle: `paddedModelF` runs `modelOnImage` and
returns `false`, producing the exact same ghost log. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustFinal
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension AspisV8PairedCommitment
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustBad
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean R0C.V3.hitsChain3 GenericNoHit.hitFrom
  LiteralClassifier.bad AspisAcceptance.bad AspisR33.exp AspisR33.transcriptR33

/-- Filter-parametric padded model verifier: filtered entries run the model
verifier on `callerImage d c` and answer `false`; admitted entries run it on
`callerImage d c`. -/
def paddedModelF (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (c : EntryContext) : Program Bytes State Bool :=
  if S c = true then bind (modelOnImage D d c) (fun _ => .done false)
  else modelOnImage D d c

theorem paddedModelF_log (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (H : Bytes → State) (c : EntryContext) :
    (eval H (paddedModelF S D d c)).1 =
      (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (callerImage d c))).1 := by
  cases hc : S c
  · simp only [paddedModelF, hc, modelOnImage]
    rfl
  · simp only [paddedModelF, hc, modelOnImage, ite_true, AspisV8R19.OracleProgramOps.eval_bind,
      eval, List.append_nil]

theorem paddedModelF_filtered (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder)
    (d : Input) (H : Bytes → State) (c : EntryContext) (hc : S c = true) :
    (eval H (paddedModelF S D d c)).2 = false := by
  simp [paddedModelF, hc, AspisV8R19.OracleProgramOps.eval_bind, eval]

theorem paddedModelF_admitted (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder)
    (d : Input) (c : EntryContext) (hc : S c = false) :
    paddedModelF S D d c = modelOnImage D d c := by
  simp [paddedModelF, hc]

theorem paddedModelF_reads (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (H : Bytes → State) (c : EntryContext) :
    (eval H (paddedModelF S D d c)).1.length ≤ 1111 := by
  rw [paddedModelF_log]
  exact AspisRR.RoundKS4.pass_length D _ H

/-- Finite domain covering both filter-parametric model programs. -/
def embDomainF (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) : Finset Bytes :=
  support (simulate (paddedModelF S D d) id adv k [] [] []) ∪
    support (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) adv (callerImage d)) k [] [])

/-- Mass over the uniform oracle on `embDomainF` and extractor coins in the
Rust-feedback campaign with ghost model log. -/
def rustCampaignMassF (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
      indicator (rustFails D d (shadow (paddedModelF S D d)
        (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
        (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins)))

/-- Campaign mass of the event that some `S`-admitted, model-accepted
submission of the padded model-feedback simulation satisfies `Bad'`. -/
def badEventMassF (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
    indicator (∃ r ∈ (eval (extendWith (embDomainF S D d adv k) h g)
      (simulate (paddedModelF S D d) id adv k [] [] [])).2,
      S r.context = false ∧ r.reply = true ∧
        Bad' r.context (extendWith (embDomainF S D d adv k) h g)))

private theorem indicator_nonneg (P : Prop) : (0 : ℚ) ≤ indicator P := by
  unfold indicator
  split_ifs <;> norm_num

private theorem badEventMassF_nonneg (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder)
    (d : Input) (Bad' : EntryContext → (Bytes → State) → Prop)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    (0 : ℚ) ≤ badEventMassF S D d Bad' adv k g := by
  unfold badEventMassF
  have h0 : mean (fun _ : {q // q ∈ embDomainF S D d adv k} → State => (0 : ℚ)) = 0 := mean_const 0
  rw [← h0]
  exact mean_mono (fun _ => indicator_nonneg _)

theorem run_cov_F (S : EntryContext → Bool) (hsub : ∀ c, S c = false → callerFilter c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModelF S D d) id adv H k [] [] ≤ Q)
    (H : Bytes → State) (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2)
    (hS : S r.context = false)
    (hb : Bad D X r.context H (callerImage d r.context))
    (acc : RustAccepts r.context H (callerImage d r.context) ∨
      Transport.ModelAccepts D H (callerImage d r.context)) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) := by
  obtain ⟨hruns, _⟩ := camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) adv
    (callerImage d) H (paddedModelF_log S D d H) k
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  have hcamp : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2[i]? =
        some (toRun D AspisR33.dV_aspisR33 (callerImage d) H r) := by
    simp [hruns, hi]
  have hik : i < k := by
    by_contra hge
    have hle : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
        (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2.length ≤ i := by
      rw [AspisRR.RoundKS2.camp_length]
      omega
    rw [List.getElem?_eq_none hle] at hcamp
    cases hcamp
  have heq := Option.some.inj (hcamp.symm.trans (AspisRR.RoundKS2.camp_get D AspisR33.dV_aspisR33
    (embed (paddedModelF S D d) adv (callerImage d)) H k [] [] i hik))
  have hlog : r.log = (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33
      (AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
        (embed (paddedModelF S D d) adv (callerImage d)) i [] []))).1 := by
    have h1 := congrArg Prod.fst heq
    simpa only [toRun, List.nil_append] using h1
  have himgP : callerImage d r.context = (eval H (AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) adv (callerImage d)) i [] [])).2 := by
    have h1 := congrArg (fun v : RunView => v.2.1) heq
    simpa only [toRun, AspisR33.HitMass.original_eval] using h1
  have hq : ∀ H' : Bytes → State, (eval H' (AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) adv (callerImage d)) i [] [])).1.length ≤ Q + i*1111 := by
    intro H'
    have h1 := AspisBlitzRustCampW3.model_prefix_reads D
      (embed (paddedModelF S D d) adv (callerImage d)) H' k [] [] i hik
    rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision] at h1
    have h2 := (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) adv
      (callerImage d) H' (paddedModelF_log S D d H') k).2
    have h3 := budget H'
    omega
  rw [himgP] at hb acc
  have spec := callerImage_spec d r.context (hsub r.context hS)
  rw [himgP] at spec
  have hc := bad_join D X ContractNe ContractMap ContractAny ContractUnwrap ContractClone
    _ (Q + i*1111) hq r.context H spec hb acc
  rw [hlog]
  exact coll_mono _ (by omega) _ _ hc

theorem disagreement_covered_bad_F (S : EntryContext → Bool)
    (hsub : ∀ c, S c = false → callerFilter c = false)
    (hrej : ∀ c, S c = true → ∀ H, rustVerdict H c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X S (callerImage d) Bad')
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModelF S D d) id adv H k [] [] ≤ Q) :
    ∀ H r, r ∈ (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2 →
      rustVerdict H r.context ≠ r.reply →
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) ∨
          (S r.context = false ∧ r.reply = true ∧ Bad' r.context H) := by
  intro H r hr ne
  have reply := submission_reply (paddedModelF S D d) adv H k [] [] [] r hr
  cases hS : S r.context
  · have spec := callerImage_spec d r.context (hsub r.context hS)
    rw [paddedModelF_admitted S D d r.context hS] at reply
    by_cases hb : Bad D X r.context H (callerImage d r.context)
    · left
      refine run_cov_F S hsub D X d ContractNe ContractMap ContractAny ContractUnwrap ContractClone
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
    · by_cases hb' : Bad' r.context H
      · right
        refine ⟨rfl, ?_, hb'⟩
        cases hrep : r.reply
        · exfalso
          cases hv : rustVerdict H r.context
          · exact ne (hv.trans hrep.symm)
          · rw [rustVerdict_image r.context H _ spec] at hv
            have hm := forward_lib D X ContractNe ContractMap ContractAny ContractUnwrap
              ContractReserve ContractClone r.context H _ (of_decide_eq_true hv) hb
            rw [reply] at hrep
            exact Bool.noConfusion (hrep.symm.trans hm)
        · rfl
      · exfalso
        have veq := rust_model_verdict_eq_off_of_converse D X S (callerImage d)
          Bad' ContractNe ContractMap ContractAny ContractUnwrap ContractReserve
          ContractClone alloc conv r.context H hS spec hb hb'
        exact ne (veq.trans reply.symm)
  · exfalso
    apply ne
    rw [hrej r.context hS H, reply, paddedModelF_filtered S D d H r.context hS]

theorem logged_event_containment_bad_F (S : EntryContext → Bool)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State) (k N : Nat) (iv : State)
    (covered : ∀ r ∈ (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2,
      rustVerdict H r.context ≠ r.reply →
        BinCombinedMerkleCollision.Coll iv N (r.log, ()) ∨
          (S r.context = false ∧ r.reply = true ∧ Bad' r.context H))
    (event : List (Submission Bytes State EntryContext Bool) → Prop)
    (hit : event (shadow (paddedModelF S D d) (rustVerdict H) adv H k [] [] [])) :
    event (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2 ∨
      prefixCollision iv N (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2 ∨
      ∃ r ∈ (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2,
        S r.context = false ∧ r.reply = true ∧ Bad' r.context H := by
  rcases views_eq_or_model_disagreement (paddedModelF S D d) (rustVerdict H) adv H k [] [] with
    same | ⟨c, b, mem, ne⟩
  · exact Or.inl (shadow_eq_model_of_view_eq (paddedModelF S D d) (rustVerdict H) adv H k [] [] []
      same ▸ hit)
  · rw [← simulation_view (paddedModelF S D d) id adv H k [] [] []] at mem
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp mem
    have hc : r.context = c := congrArg Prod.fst eq
    have hb : r.reply = b := congrArg Prod.snd eq
    rcases covered r hr (by simpa only [hc, hb] using ne) with hcoll | hbad
    · exact Or.inr (Or.inl ⟨r, hr, hcoll⟩)
    · exact Or.inr (Or.inr ⟨r, hr, hbad⟩)

theorem sim_to_camp_F (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins)
    (hf : rustFails D d (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2 coins) :
    ∃ v ∈ (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2,
        AspisRR.RoundKSC2.nodeFails D v coins := by
  obtain ⟨r, hr, hn⟩ := hf
  obtain ⟨hruns, _⟩ := camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) adv
    (callerImage d) H (paddedModelF_log S D d H) k
  have hreply := submission_reply (paddedModelF S D d) adv H k [] [] [] r hr
  have hacc : r.reply = true := hn.1
  have hrv : rustRunView d r = toRun D AspisR33.dV_aspisR33 (callerImage d) H r := by
    cases hS : S r.context
    · rw [paddedModelF_admitted S D d r.context hS] at hreply
      simp only [rustRunView, toRun, hreply, modelOnImage]
    · rw [paddedModelF_filtered S D d H r.context hS] at hreply
      rw [hreply] at hacc
      cases hacc
  refine ⟨toRun D AspisR33.dV_aspisR33 (callerImage d) H r, ?_, ?_⟩
  · rw [hruns]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  · rwa [← hrv]

theorem support_sim_sub_F (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) :
    support (simulate (filtered (fun _ => false) (paddedModelF S D d)) id adv k [] [] []) ⊆
      embDomainF S D d adv k := by
  rw [filtered_none]
  intro x hx
  unfold embDomainF
  exact Finset.mem_union_left _ hx

theorem support_camp_sub_F (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) :
    support (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) adv (callerImage d)) k [] []) ⊆ embDomainF S D d adv k := by
  intro x hx
  unfold embDomainF
  exact Finset.mem_union_right _ hx

theorem embed_step_F (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State)
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (rustFails D d (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2 coins)) ≤
      mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (∃ v ∈ (eval (extendWith (embDomainF S D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2,
          AspisRR.RoundKSC2.nodeFails D v coins)) :=
  FS.mean_mono (fun _ => FS.indicator_mono (sim_to_camp_F S D d adv k _ coins))

theorem win_eq_F (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    AspisRR.RoundKSC2.nodeCampaignWin D (embed (paddedModelF S D d) adv (callerImage d)) k =
      mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        AspisRR.RoundKSC2.nodeCampMass D (eval (extendWith (embDomainF S D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2) := by
  unfold AspisRR.RoundKSC2.nodeCampaignWin
  rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision]
  exact (finite_support_extension_law _ _ (support_camp_sub_F S D d adv k) g
    (fun v => AspisRR.RoundKSC2.nodeCampMass D v.2)).symm

theorem embed_reads_F (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q) :
    ∀ H : Bytes → State, AspisRR.RoundKS4.advReads D
      (AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode)
      (embed (paddedModelF S D d) adv (callerImage d)) H k [] [] ≤ Q := by
  intro H
  rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision,
    (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) adv (callerImage d) H
      (paddedModelF_log S D d H) k).2]
  exact budget H _

theorem comm_eq_F (S : EntryContext → Bool) (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    mean (fun coins : GSConcreteByteDecoderBank.RawCoins =>
        mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
          indicator (∃ v ∈ (eval (extendWith (embDomainF S D d adv k) h g)
            (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
              (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2,
            AspisRR.RoundKSC2.nodeFails D v coins))) =
      AspisRR.RoundKSC2.nodeCampaignWin D (embed (paddedModelF S D d) adv (callerImage d)) k := by
  rw [win_eq_F S D d adv k g]
  unfold AspisRR.RoundKSC2.nodeCampMass
  exact mean_comm _

theorem coupling_step_bad_F (S : EntryContext → Bool)
    (hsub : ∀ c, S c = false → callerFilter c = false)
    (hrej : ∀ c, S c = true → ∀ H, rustVerdict H c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X S (callerImage d) Bad')
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) (B' : ℚ)
    (hBad' : badEventMassF S D d Bad' adv k g ≤ B')
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (rustFails D d (shadow (paddedModelF S D d)
          (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
          (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins)) ≤
      mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (rustFails D d (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2 coins)) +
        (BinCombinedMerkleCollision.kappa (Q+k*1111) + B') := by
  have cov := disagreement_covered_bad_F S hsub hrej D X d Bad' ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone alloc conv adv k Q (fun H => budget H _)
  have coll : mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
      indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
        (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2)) ≤
      BinCombinedMerkleCollision.kappa (Q+k*1111) := by
    have hsup : support (simulate (paddedModelF S D d) id adv k [] [] []) ⊆
        embDomainF S D d adv k := by
      simpa only [filtered_none] using support_sim_sub_F S D d adv k
    rw [finite_support_extension_law _ _ hsup g
      (fun v => indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111) v.2))]
    exact shared_collision_mass (paddedModelF S D d) id adv k Q 1111
      SelectedTranscriptParams.params.iv (paddedModelF_reads S D d) (fun H => budget H _)
  have hstep : mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
      indicator (rustFails D d (shadow (paddedModelF S D d)
        (rustVerdict (extendWith (embDomainF S D d adv k) h g)) adv
        (extendWith (embDomainF S D d adv k) h g) k [] [] []) coins)) ≤
      mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (rustFails D d (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2 coins) +
        (indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
          (eval (extendWith (embDomainF S D d adv k) h g)
            (simulate (paddedModelF S D d) id adv k [] [] [])).2) +
         indicator (∃ r ∈ (eval (extendWith (embDomainF S D d adv k) h g)
            (simulate (paddedModelF S D d) id adv k [] [] [])).2,
            S r.context = false ∧ r.reply = true ∧
              Bad' r.context (extendWith (embDomainF S D d adv k) h g)))) := by
    apply mean_mono
    intro h
    have h1 := indicator_mono (logged_event_containment_bad_F S D d Bad' adv
      (extendWith (embDomainF S D d adv k) h g) k (Q+k*1111) SelectedTranscriptParams.params.iv
      (cov (extendWith (embDomainF S D d adv k) h g)) (fun runs => rustFails D d runs coins))
    have h2 := indicator_or_le
      (rustFails D d (eval (extendWith (embDomainF S D d adv k) h g)
        (simulate (paddedModelF S D d) id adv k [] [] [])).2 coins)
      (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
          (eval (extendWith (embDomainF S D d adv k) h g)
            (simulate (paddedModelF S D d) id adv k [] [] [])).2 ∨
       ∃ r ∈ (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2,
          S r.context = false ∧ r.reply = true ∧
            Bad' r.context (extendWith (embDomainF S D d adv k) h g))
    have h3 := indicator_or_le
      (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
        (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2)
      (∃ r ∈ (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2,
          S r.context = false ∧ r.reply = true ∧
            Bad' r.context (extendWith (embDomainF S D d adv k) h g))
    linarith
  rw [mean_add, mean_add] at hstep
  have hb : mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
      indicator (∃ r ∈ (eval (extendWith (embDomainF S D d adv k) h g)
        (simulate (paddedModelF S D d) id adv k [] [] [])).2,
        S r.context = false ∧ r.reply = true ∧
          Bad' r.context (extendWith (embDomainF S D d adv k) h g))) ≤ B' := hBad'
  linarith

theorem rust_campaign_soundness_conditional_bad_F (S : EntryContext → Bool)
    (hsub : ∀ c, S c = false → callerFilter c = false)
    (hrej : ∀ c, S c = true → ∀ H, rustVerdict H c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X S (callerImage d) Bad')
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) (B' : ℚ)
    (hBad' : badEventMassF S D d Bad' adv k g ≤ B') :
    rustCampaignMassF S D d adv k g ≤
      ((Q:ℚ) + (k:ℚ))/(2:ℚ)^100 + BinCombinedMerkleCollision.kappa (Q+k*1111) + B' := by
  have hkap : (0:ℚ) ≤ BinCombinedMerkleCollision.kappa (Q+k*1111) := by
    unfold BinCombinedMerkleCollision.kappa
    positivity
  have hB' : (0:ℚ) ≤ B' := (badEventMassF_nonneg S D d Bad' adv k g).trans hBad'
  have hconst : (0:ℚ) ≤ BinCombinedMerkleCollision.kappa (Q+k*1111) + B' := by linarith
  have d4 := AspisRR.RoundKSC5.campaign_D4_final D
    (embed (paddedModelF S D d) adv (callerImage d)) k Q hk (embed_reads_F S D d adv k Q budget)
  have s1 := fun coins => (coupling_step_bad_F S hsub hrej D X d Bad' ContractNe ContractMap
    ContractAny ContractUnwrap ContractReserve ContractClone alloc conv adv k Q budget g B' hBad'
    coins).trans (add_le_add (embed_step_F S D d adv k g coins) le_rfl)
  unfold rustCampaignMassF
  rw [mean_comm, add_assoc]
  refine (FS.mean_mono s1).trans ((mean_add_const_le _ _ hconst).trans ?_)
  rw [comm_eq_F S D d adv k g]
  exact add_le_add d4 le_rfl

theorem coincide_run_covered_F (S : EntryContext → Bool)
    (hsub : ∀ c, S c = false → callerFilter c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModelF S D d) id adv H k [] [] ≤ Q)
    (H : Bytes → State) (r : Submission Bytes State EntryContext Bool)
    (hr : r ∈ (eval H (simulate (paddedModelF S D d) id adv k [] [] [])).2)
    (hS : S r.context = false) (hrep : r.reply = true)
    (hcoinc : AspisBlitzRustBad.CirclePointsCoincide H (callerImage d r.context)) :
    BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) ∨
      R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
          (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1 := by
  obtain ⟨hruns, _⟩ := camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) adv
    (callerImage d) H (paddedModelF_log S D d H) k
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  have hcamp : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
      (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2[i]? =
        some (toRun D AspisR33.dV_aspisR33 (callerImage d) H r) := by
    simp [hruns, hi]
  have hik : i < k := by
    by_contra hge
    have hle : (eval H (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
        (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).2.length ≤ i := by
      rw [AspisRR.RoundKS2.camp_length]; omega
    rw [List.getElem?_eq_none hle] at hcamp
    cases hcamp
  have heq := Option.some.inj (hcamp.symm.trans (AspisRR.RoundKS2.camp_get D AspisR33.dV_aspisR33
    (embed (paddedModelF S D d) adv (callerImage d)) H k [] [] i hik))
  let P := AspisRR.RoundKS2.pre D AspisR33.dV_aspisR33
    (embed (paddedModelF S D d) adv (callerImage d)) i [] []
  have hlog : r.log = (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1 := by
    have h1 := congrArg Prod.fst heq
    simpa only [toRun, List.nil_append, P] using h1
  have himgP : callerImage d r.context = (eval H P).2 := by
    have h1 := congrArg (fun v : RunView => v.2.1) heq
    simpa only [toRun, AspisR33.HitMass.original_eval, P] using h1
  have hq : ∀ H' : Bytes → State, (eval H' P).1.length ≤ Q + i*1111 := by
    intro H'
    have h1 := AspisBlitzRustCampW3.model_prefix_reads D
      (embed (paddedModelF S D d) adv (callerImage d)) H' k [] [] i hik
    rw [AspisBlitzRustCamp.separatedDecision_eq_transportDecision] at h1
    have h2 := (camp_embed_zero D AspisR33.dV_aspisR33 (paddedModelF S D d) adv
      (callerImage d) H' (paddedModelF_log S D d H') k).2
    have h3 := budget H'
    dsimp only [P]
    omega
  have spec := callerImage_spec d r.context (hsub r.context hS)
  rw [himgP] at spec hcoinc
  have hreply := submission_reply (paddedModelF S D d) adv H k [] [] [] r hr
  rw [paddedModelF_admitted S D d r.context hS] at hreply
  unfold modelOnImage at hreply
  rw [himgP] at hreply
  have hm : Transport.ModelAccepts D H (eval H P).2 := by
    unfold Transport.ModelAccepts
    rw [← hreply, hrep]
  have ha : (eval H (AspisR33.FailureBound.expE D P)).2.2 = true :=
    (Transport.experiment_acceptance D P H).mpr hm
  have hit := coincide_gives_hitFrom D X P r.context H spec hm hcoinc
  by_cases hc : RecordedBinaryExperimentBin.binaryCollision ((Q + i*1111) + 1111)
      (eval H (AspisR33.FailureBound.expE D P))
  · left
    change hitsBad _ emptyTable (eval H (AspisR33.exp D P)).1 at hc
    rw [AspisRR.Round190.exp_log, AspisRR.Round224.verifier_canonInput,
      AspisR33.HitMass.original_eval] at hc
    have hc' : BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv
        ((Q + i*1111) + 1111) (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)) := by
      change hitsBad _ emptyTable (eval H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P)).1
      rw [AspisR33.HitMass.original_eval]
      exact AspisRR.RoundKS3.hitsBad_dup _ _ _ _ hc
    rw [hlog]
    exact coll_mono _ (by omega) _ _ hc'
  · right
    have hpf : AspisR33.HitMass.prefixHit (AspisCharge40.classifier40 AspisOneTx.decodePairS)
        D P (eval H (AspisR33.exp D P)) :=
      (AspisR33.CleanJoin.no_third_route D P (Q + i*1111) hq).1 H ha hc hit
    exact AspisRR.RoundKS3.hit_transport D (embed (paddedModelF S D d) adv (callerImage d)) k H i hik hpf

theorem circlePointsCoincide_campaign_mass_F (S : EntryContext → Bool)
    (hsub : ∀ c, S c = false → callerFilter c = false)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    badEventMassF S D d (circlePointsCoincideCtx d) adv k g ≤
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 +
      BinCombinedMerkleCollision.kappa (Q + k*1111) := by
  have hcoll : mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
      indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
        (eval (extendWith (embDomainF S D d adv k) h g)
          (simulate (paddedModelF S D d) id adv k [] [] [])).2)) ≤
      BinCombinedMerkleCollision.kappa (Q+k*1111) := by
    have hsup : support (simulate (paddedModelF S D d) id adv k [] [] []) ⊆
        embDomainF S D d adv k := by
      simpa only [filtered_none] using support_sim_sub_F S D d adv k
    rw [finite_support_extension_law _ _ hsup g
      (fun v => indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111) v.2))]
    exact shared_collision_mass (paddedModelF S D d) id adv k Q 1111
      SelectedTranscriptParams.params.iv (paddedModelF_reads S D d) (fun H => budget H _)
  have hhit : mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
      indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
        (eval (extendWith (embDomainF S D d adv k) h g)
          (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
            (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1)) ≤
      (Q : ℚ) * AspisPerStep.RowStarts.capMax +
      (k : ℚ) * AspisRowStarts40.verifierCharge40 := by
    rw [finite_support_extension_law _ _ (support_camp_sub_F S D d adv k) g
      (fun v => indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
        (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable v.1))]
    rw [← AspisBlitzRustCamp.separatedDecision_eq_transportDecision]
    exact AspisRR.RoundKS16.nodeC_hit_mass D (embed (paddedModelF S D d) adv (callerImage d)) k Q
      (embed_reads_F S D d adv k Q budget)
  have hstep : badEventMassF S D d (circlePointsCoincideCtx d) adv k g ≤
      mean (fun h : {q // q ∈ embDomainF S D d adv k} → State =>
        indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
          (eval (extendWith (embDomainF S D d adv k) h g)
            (simulate (paddedModelF S D d) id adv k [] [] [])).2) +
        indicator (R0C.V3.hitsChain3 AspisRows40.FinalStarts.decFinal
          (AspisCharge40.classifier40 AspisOneTx.decodePairS) emptyTable
          (eval (extendWith (embDomainF S D d adv k) h g)
            (AspisRR.RoundKS2.camp D AspisR33.dV_aspisR33
              (embed (paddedModelF S D d) adv (callerImage d)) k [] [])).1)) := by
    unfold badEventMassF
    apply mean_mono
    intro h
    refine (indicator_mono ?_).trans (indicator_or_le _ _)
    rintro ⟨r, hr, hS, hrep, hcoinc⟩
    rcases coincide_run_covered_F S hsub D X d adv k Q (fun H => budget H _)
        (extendWith (embDomainF S D d adv k) h g) r hr hS hrep hcoinc with hc | hh
    · exact Or.inl ⟨r, hr, hc⟩
    · exact Or.inr hh
  rw [mean_add] at hstep
  linarith

end AspisBlitzRustFinal
end
