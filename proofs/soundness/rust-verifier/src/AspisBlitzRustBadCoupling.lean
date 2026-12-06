import AspisBlitzRustEmbFinal

/-! Generalisation of `rust_campaign_soundness_conditional` to an arbitrary
reverse-converse bad event `Bad' : EntryContext → (Bytes → State) → Prop`. -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustBad
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleFiniteSupport AspisRefine.Extension AspisV8PairedCommitment
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Disagreement coverage with an arbitrary reverse-converse bad event `Bad'`:
every disagreement between the Rust verdict and the padded model verdict on a
simulated submission is either a prefix collision in `r.log` or an admitted,
model-accepted submission satisfying `Bad'`. -/
theorem disagreement_covered_bad (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X callerFilter (callerImage d) Bad')
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ H, ownReads (paddedModel D d) id adv H k [] [] ≤ Q) :
    ∀ H r, r ∈ (eval H (simulate (paddedModel D d) id adv k [] [] [])).2 →
      rustVerdict H r.context ≠ r.reply →
        BinCombinedMerkleCollision.Coll SelectedTranscriptParams.params.iv (Q+k*1111) (r.log, ()) ∨
          (callerFilter r.context = false ∧ r.reply = true ∧ Bad' r.context H) := by
  intro H r hr ne
  have reply := submission_reply (paddedModel D d) adv H k [] [] [] r hr
  cases hS : callerFilter r.context
  · have spec := callerImage_spec d r.context hS
    rw [paddedModel_admitted D d r.context hS] at reply
    by_cases hb : Bad D X r.context H (callerImage d r.context)
    · left
      refine run_cov D X d ContractNe ContractMap ContractAny ContractUnwrap ContractClone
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
        have veq := rust_model_verdict_eq_off_of_converse D X callerFilter (callerImage d)
          Bad' ContractNe ContractMap ContractAny ContractUnwrap ContractReserve
          ContractClone alloc conv r.context H hS spec hb hb'
        exact ne (veq.trans reply.symm)
  · exfalso
    apply ne
    rw [callerFilter_verdict_false r.context hS H, reply, paddedModel_filtered D d H r.context hS]

/-- Pointwise campaign containment with an extra bad event: the Rust-feedback
shadow run agrees with the padded model simulation until the first disagreeing
submission, which is either a prefix collision or `Bad'` on an admitted,
model-accepted submission. -/
theorem logged_event_containment_bad (D : LiteralByteProtocol.Decoder) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State) (k N : Nat) (iv : State)
    (covered : ∀ r ∈ (eval H (simulate (paddedModel D d) id adv k [] [] [])).2,
      rustVerdict H r.context ≠ r.reply →
        BinCombinedMerkleCollision.Coll iv N (r.log, ()) ∨
          (callerFilter r.context = false ∧ r.reply = true ∧ Bad' r.context H))
    (event : List (Submission Bytes State EntryContext Bool) → Prop)
    (hit : event (shadow (paddedModel D d) (rustVerdict H) adv H k [] [] [])) :
    event (eval H (simulate (paddedModel D d) id adv k [] [] [])).2 ∨
      prefixCollision iv N (eval H (simulate (paddedModel D d) id adv k [] [] [])).2 ∨
      ∃ r ∈ (eval H (simulate (paddedModel D d) id adv k [] [] [])).2,
        callerFilter r.context = false ∧ r.reply = true ∧ Bad' r.context H := by
  rcases views_eq_or_model_disagreement (paddedModel D d) (rustVerdict H) adv H k [] [] with
    same | ⟨c, b, mem, ne⟩
  · exact Or.inl (shadow_eq_model_of_view_eq (paddedModel D d) (rustVerdict H) adv H k [] [] []
      same ▸ hit)
  · rw [← simulation_view (paddedModel D d) id adv H k [] [] []] at mem
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp mem
    have hc : r.context = c := congrArg Prod.fst eq
    have hb : r.reply = b := congrArg Prod.snd eq
    rcases covered r hr (by simpa only [hc, hb] using ne) with hcoll | hbad
    · exact Or.inr (Or.inl ⟨r, hr, hcoll⟩)
    · exact Or.inr (Or.inr ⟨r, hr, hbad⟩)

/-- Campaign mass of the event that some admitted, model-accepted submission of
the padded model-feedback simulation satisfies `Bad'`. -/
def badEventMass (D : LiteralByteProtocol.Decoder) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) : ℚ :=
  mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
    indicator (∃ r ∈ (eval (extendWith (embDomain D d adv k) h g)
      (simulate (paddedModel D d) id adv k [] [] [])).2,
      callerFilter r.context = false ∧ r.reply = true ∧
        Bad' r.context (extendWith (embDomain D d adv k) h g)))

private theorem indicator_nonneg (P : Prop) : (0 : ℚ) ≤ indicator P := by
  unfold indicator
  split_ifs <;> norm_num

private theorem badEventMass_nonneg (D : LiteralByteProtocol.Decoder) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (g : Bytes → State) :
    (0 : ℚ) ≤ badEventMass D d Bad' adv k g := by
  unfold badEventMass
  have h0 : mean (fun _ : {q // q ∈ embDomain D d adv k} → State => (0 : ℚ)) = 0 := mean_const 0
  rw [← h0]
  exact mean_mono (fun _ => indicator_nonneg _)

/-- Coupling step with an arbitrary reverse-converse bad event `Bad'` bounded
by `B'`. -/
theorem coupling_step_bad (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X callerFilter (callerImage d) Bad')
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) (B' : ℚ)
    (hBad' : badEventMass D d Bad' adv k g ≤ B')
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        indicator (rustFails D d (shadow (paddedModel D d)
          (rustVerdict (extendWith (embDomain D d adv k) h g)) adv
          (extendWith (embDomain D d adv k) h g) k [] [] []) coins)) ≤
      mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        indicator (rustFails D d (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2 coins)) +
        (BinCombinedMerkleCollision.kappa (Q+k*1111) + B') := by
  have cov := disagreement_covered_bad D X d Bad' ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone alloc conv adv k Q (fun H => budget H _)
  have coll : mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
      indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
        (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2)) ≤
      BinCombinedMerkleCollision.kappa (Q+k*1111) := by
    have hsup : support (simulate (paddedModel D d) id adv k [] [] []) ⊆ embDomain D d adv k := by
      simpa only [filtered_none] using support_sim_sub D d adv k
    rw [finite_support_extension_law _ _ hsup g
      (fun v => indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111) v.2))]
    exact shared_collision_mass (paddedModel D d) id adv k Q 1111
      SelectedTranscriptParams.params.iv (paddedModel_reads D d) (fun H => budget H _)
  have hstep : mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
      indicator (rustFails D d (shadow (paddedModel D d)
        (rustVerdict (extendWith (embDomain D d adv k) h g)) adv
        (extendWith (embDomain D d adv k) h g) k [] [] []) coins)) ≤
      mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
        indicator (rustFails D d (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2 coins) +
        (indicator (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
          (eval (extendWith (embDomain D d adv k) h g)
            (simulate (paddedModel D d) id adv k [] [] [])).2) +
         indicator (∃ r ∈ (eval (extendWith (embDomain D d adv k) h g)
            (simulate (paddedModel D d) id adv k [] [] [])).2,
            callerFilter r.context = false ∧ r.reply = true ∧
              Bad' r.context (extendWith (embDomain D d adv k) h g)))) := by
    apply mean_mono
    intro h
    have h1 := indicator_mono (logged_event_containment_bad D d Bad' adv
      (extendWith (embDomain D d adv k) h g) k (Q+k*1111) SelectedTranscriptParams.params.iv
      (cov (extendWith (embDomain D d adv k) h g)) (fun runs => rustFails D d runs coins))
    have h2 := indicator_or_le
      (rustFails D d (eval (extendWith (embDomain D d adv k) h g)
        (simulate (paddedModel D d) id adv k [] [] [])).2 coins)
      (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
          (eval (extendWith (embDomain D d adv k) h g)
            (simulate (paddedModel D d) id adv k [] [] [])).2 ∨
       ∃ r ∈ (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2,
          callerFilter r.context = false ∧ r.reply = true ∧
            Bad' r.context (extendWith (embDomain D d adv k) h g))
    have h3 := indicator_or_le
      (prefixCollision SelectedTranscriptParams.params.iv (Q+k*1111)
        (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2)
      (∃ r ∈ (eval (extendWith (embDomain D d adv k) h g)
          (simulate (paddedModel D d) id adv k [] [] [])).2,
          callerFilter r.context = false ∧ r.reply = true ∧
            Bad' r.context (extendWith (embDomain D d adv k) h g))
    linarith
  rw [mean_add, mean_add] at hstep
  have hb : mean (fun h : {q // q ∈ embDomain D d adv k} → State =>
      indicator (∃ r ∈ (eval (extendWith (embDomain D d adv k) h g)
        (simulate (paddedModel D d) id adv k [] [] [])).2,
        callerFilter r.context = false ∧ r.reply = true ∧
          Bad' r.context (extendWith (embDomain D d adv k) h g))) ≤ B' := hBad'
  linarith

/-- THE GENERALISED THEOREM (conditional on `ConverseOffFilter` with `Bad'`).
For any reverse-converse bad event `Bad'` whose campaign mass on admitted,
model-accepted submissions is at most `B'`, the Rust campaign soundness error
is at most `(Q+k)/2^100 + kappa(Q+1111k) + B'`. -/
theorem rust_campaign_soundness_conditional_bad
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor) (d : Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (box : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success)
    (conv : AspisBlitzRustConvW6.ProposedClaimsBoxArray3Success →
      ConverseOffFilter D X callerFilter (callerImage d) Bad')
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) (B' : ℚ)
    (hBad' : badEventMass D d Bad' adv k g ≤ B') :
    rustCampaignMass D d adv k g ≤
      ((Q:ℚ) + (k:ℚ))/(2:ℚ)^100 + BinCombinedMerkleCollision.kappa (Q+k*1111) + B' := by
  have hkap : (0:ℚ) ≤ BinCombinedMerkleCollision.kappa (Q+k*1111) := by
    unfold BinCombinedMerkleCollision.kappa
    positivity
  have hB' : (0:ℚ) ≤ B' := (badEventMass_nonneg D d Bad' adv k g).trans hBad'
  have hconst : (0:ℚ) ≤ BinCombinedMerkleCollision.kappa (Q+k*1111) + B' := by linarith
  have d4 := AspisRR.RoundKSC5.campaign_D4_final D
    (embed (paddedModel D d) adv (callerImage d)) k Q hk (embed_reads D d adv k Q budget)
  have s1 := fun coins => (coupling_step_bad D X d Bad' ContractNe ContractMap ContractAny
    ContractUnwrap ContractReserve ContractClone alloc (conv box) adv k Q budget g B' hBad'
    coins).trans (add_le_add (embed_step D d adv k g coins) le_rfl)
  unfold rustCampaignMass
  rw [mean_comm, add_assoc]
  refine (FS.mean_mono s1).trans ((mean_add_const_le _ _ hconst).trans ?_)
  rw [comm_eq D d adv k g]
  exact add_le_add d4 le_rfl

#check @disagreement_covered_bad
#print axioms disagreement_covered_bad
#check @logged_event_containment_bad
#print axioms logged_event_containment_bad
#check @coupling_step_bad
#print axioms coupling_step_bad
#check @rust_campaign_soundness_conditional_bad
#print axioms rust_campaign_soundness_conditional_bad

end AspisBlitzRustBad
end
