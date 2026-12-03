import RplPremB2aExact
import RplPremBridge

/-! DeliveredPatchGrammar (copied identically from archive aspis/blitz-split-20261202
at 1b54764bd28, lean/refine/AspisRRSplitAProv.lean:471) for ManySpend.Rpl.provider
and the route-(b) boundary map `toInput parse`.

1. Counterexample first: `DeliveredPatchGrammar (RP exposed) (toInput parse)` is
   FALSE as an unguarded universal over `x : AspisRR.Public` whenever `RP` can
   publish on any `x` with `x.tag ≠ 2` (using a transcript tape whose answer 81
   has byte 2 ≠ 18, e.g. 0), because `transcriptLogX` emits `OpeningFrame5.start 2`
   (reseed tag 2) while `TranscriptFrame40 x` requires `reseed x.tag`.
2. Positive theorem: `DeliveredPatchGrammar` holds for `ManySpend.Rpl.provider`
   under `x.tag = 2` (which holds for every real `SelectedTranscriptParams.publicStatement`
   by `source_public_tag`), with NO hypothesis on `parse` or `exposed`.
-/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.Grammar
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 ManySpend.RplPrem ManySpend.RplPrem.B2a
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

abbrev Pub := AspisRR.Public
abbrev Input := AspisR1.OraclePortStoredExperimentC4.Input

/-- Copied identically from archive `aspis/blitz-split-20261202` at `1b54764bd28`,
`lean/refine/AspisRRSplitAProv.lean:471`. -/
def DeliveredPatchGrammar
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}
    (RP : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (toIn : Publication → Input) : Prop :=
  ∀ (i : Nat) (c : Ctx) (r : Request) (x : Pub) (m : SimSample) (ss : SimStore) (cc : Seed),
    AllOut (fun w : (HonestCall.Reply Publication × Patch Bytes State) × SimStore =>
      match w.1.1 with
      | some pub => ∀ qa ∈ w.1.2,
          TranscriptFrame40 (toIn pub).statement qa.1 ∨
          HeadShape BindingShape qa.1 ∨
          RootShape qa.1
      | none => True)
      (RP.simulateP.code i c r x m ss cc)

/-! ### 1. Counterexample: false without `x.tag = 2` -/

private theorem opening_domain_eq :
    RawTranscriptFrameBytes.openingDomain =
      PVSim.Prelude.ascii "UNPROVED:R1:PRIVATE-SALTED:P3" := by
  decide +kernel

private theorem opening_domain_len :
    RawTranscriptFrameBytes.openingDomain.length = 29 := by
  rw [opening_domain_eq]; decide +kernel

private theorem opening_domain_head :
    RawTranscriptFrameBytes.openingDomain[0]? = some (85 : Fin 256) := by
  rw [opening_domain_eq]; decide +kernel

theorem opening_start_2_not_grammar (x : AspisRR.Public) (htag : x.tag ≠ 2)
    (s : State) (hs : s 2 ≠ 0) :
    ¬ (TranscriptFrame40 x (OpeningFrame5.start 2 s).address ∨
       HeadShape BindingShape (OpeningFrame5.start 2 s).address ∨
       RootShape (OpeningFrame5.start 2 s).address) := by
  intro h
  have haddr : (OpeningFrame5.start 2 s).address = RawTranscriptFrameBytes.reseed 2 s := by
    simp only [OpeningFrame5.address, RawTranscriptFrameBytes.reseed, opening_domain_eq]
  rw [haddr] at h
  have hlen : (RawTranscriptFrameBytes.reseed 2 s).length = 62 := by
    simp [RawTranscriptFrameBytes.reseed, opening_domain_len, bytes_length]
  rcases h with ht | hh | hr
  · rcases ht with ⟨root, he⟩ | ⟨s', row, pay, hrow, he⟩ | ⟨s', he⟩ | ⟨s', he⟩ | ⟨s', he⟩
    · have hh := congrArg List.length he
      rw [hlen] at hh
      simp only [AspisRR.Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit,
        List.length_append, bytes_length, List.length_singleton] at hh
      have hd : RawTranscriptFrameBytes.semanticDomain.length = 42 := rfl
      have hb : (RawTranscriptFrameBytes.lengthBytes x.pubBytes.length).length = 4 := by
        simp [RawTranscriptFrameBytes.lengthBytes]
      rw [hd, hb] at hh
      omega
    · have hh := congrArg (fun q : Bytes => q[32]?) he
      have hl1 : (RawTranscriptFrameBytes.reseed 2 s)[32]? = some (s 2) := by
        unfold RawTranscriptFrameBytes.reseed
        rw [List.append_assoc, List.getElem?_append_right (by rw [opening_domain_len]; omega)]
        rw [opening_domain_len]
        simp [bytes_length, bytes]
      have hl2 : (RawTranscriptFrameBytes.absorb s' row pay)[32]? = some (0 : Fin 256) := by
        unfold RawTranscriptFrameBytes.absorb
        rw [List.append_assoc, List.getElem?_append_right (by rw [bytes_length])]
        simp [bytes_length]
      rw [hl1, hl2] at hh
      exact hs (Option.some.inj hh)
    · have hh := congrArg List.length he
      rw [hlen] at hh
      simp [AspisRR.Fixed.challengeInput, bytes_length] at hh
    · have hh := congrArg List.length he
      rw [hlen] at hh
      simp [AspisRR.Fixed.advanceInput, bytes_length] at hh
    · have hh := congrArg (fun q : Bytes => q[29]?) he
      have hl1 : (RawTranscriptFrameBytes.reseed 2 s)[29]? = some (2 : Fin 256) := by
        unfold RawTranscriptFrameBytes.reseed
        rw [List.append_assoc, List.getElem?_append_right (by rw [opening_domain_len])]
        rw [opening_domain_len]
        simp
      have hl2 : (RawTranscriptFrameBytes.reseed x.tag s')[29]? = some x.tag := by
        unfold RawTranscriptFrameBytes.reseed
        rw [List.append_assoc, List.getElem?_append_right (by rw [opening_domain_len])]
        rw [opening_domain_len]
        simp
      rw [hl1, hl2] at hh
      exact htag (Option.some.inj hh).symm
  · rcases hh with ⟨x', v, dg, n, he⟩ | ⟨p, dg, n, he⟩
    · have hh := congrArg List.length he
      rw [hlen] at hh
      simp only [AspisRR.Fixed.precommitAddress, AspisRR.Fixed.contextBytes,
        List.length_append, bytes_length, List.length_singleton, List.length_cons,
        List.length_nil] at hh
      omega
    · have hh := congrArg (fun q : Bytes => q[0]?) he
      have h85 : (RawTranscriptFrameBytes.reseed 2 s)[0]? = some (85 : Fin 256) := by
        unfold RawTranscriptFrameBytes.reseed
        rw [List.append_assoc, List.getElem?_append_left (by rw [opening_domain_len]; omega)]
        exact opening_domain_head
      have hb_head : (AspisRR.Round121.ascii "aspis:state-only:pool-v1:private-attempt-binding:v1").length = 51 := by
        unfold AspisRR.Round121.ascii; decide +kernel
      have hb_0 : (AspisRR.Round121.ascii "aspis:state-only:pool-v1:private-attempt-binding:v1")[0]? =
          some (97 : Fin 256) := by
        unfold AspisRR.Round121.ascii; decide +kernel
      have h97 : (AspisRR.Round121.bindingFrame p dg n)[0]? = some (97 : Fin 256) := by
        unfold AspisRR.Round121.bindingFrame
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by rw [hb_head]; omega)]
        exact hb_0
      rw [h85, h97] at hh
      have hv := congrArg Fin.val (Option.some.inj hh)
      omega
  · rcases hr with ⟨l, r, he⟩
    have hh := congrArg List.length he
    rw [hlen] at hh
    simp [AspisRR.Fixed.nodeAddress, bytes_length] at hh

private theorem allOut_exists_returns {R : Type} (p : Program Bytes State R) (P : R → Prop)
    (h : AllOut P p) : ∃ r, AspisRR.RealDelivered.returns p r ∧ P r := by
  induction p with
  | done r => exact ⟨r, rfl, h⟩
  | ask q next ih =>
    obtain ⟨r, hr, hp⟩ := ih (fun _ => 0) (h (fun _ => 0))
    exact ⟨r, ⟨fun _ => 0, hr⟩, hp⟩

open ManySpend.PublicSampler
attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Provider
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

set_option hygiene false in
local notation "RP" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

open ManySpend.PublicProvider PTOP.ComposeFactor33P ManySpend.Rpl

/-- Counterexample schema: if `RP` can publish on any `x` with `x.tag ≠ 2` and a
transcript tape whose answer 81 byte 2 ≠ 18, `DeliveredPatchGrammar` fails. -/
theorem deliveredPatchGrammar_false_when_publishes_off_tag2
    (exposed : Wire → List Bytes) (parse : ManySpend2.AspisPublication.FullProofParser)
    (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public) (htag : x.tag ≠ 2)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (ss : WalletStore) (cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (k : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (trs : List (Bytes × State))
    (hobs : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x ss) pc dig id tape =
      .inr (some (k, pub, trs)))
    (hans : ({ pub := pub, transcriptAnswers := transcriptAnswersX (publicTCReader (tape k).tc) : GamePublication }.answer10 81) 2 ≠ 0) :
    ¬ DeliveredPatchGrammar (RP exposed) (toInput parse) := by
  intro hgram
  have hcode := hgram i c r x (pc, tape) ss cc dig
  unfold adapterProgram at hcode
  dsimp only at hcode
  rw [hobs] at hcode
  obtain ⟨w, hw, hwP⟩ := allOut_exists_returns _ _ hcode
  have ⟨tr', htr'⟩ := returns_readTasks_bind _ _
    (fun z => ∃ tr', z = ((some (ManySpend2.AspisPublication.wire serialize x (replacePublication tr' pub) (publicCoins pc k.val).1),
      transcriptLogX x (replacePublication tr' pub) (publicTCReader (tape k).tc) ++
        headReadsX x (adapterView variant available x ss).variant dig (publicCoins pc k.val).1 tr' ++
        topPatches tr'),
      (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available serialize x ss pc tape dig).2))
    (fun tr' z hz => by cases hz; exact ⟨tr', rfl⟩) _ w hw
  subst htr'
  dsimp only [toInput_statement] at hwP
  let tc := publicTCReader (tape k).tc
  let gp : GamePublication := ⟨replacePublication tr' pub, transcriptAnswersX tc⟩
  let qa0 : Bytes × State := ((OpeningFrame5.start 2 (gp.answer10 81)).address, gp.answer10 82)
  have hmem_log : qa0 ∈ transcriptLogX x (replacePublication tr' pub) tc := by
    change qa0 ∈ transcriptReads10 x gp
    simp only [transcriptReads10, List.mem_append, List.mem_singleton]
    left; left; left; right; rfl
  have hmem : qa0 ∈ transcriptLogX x (replacePublication tr' pub) tc ++
      headReadsX x (adapterView variant available x ss).variant dig (publicCoins pc k.val).1 tr' ++
      topPatches tr' :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hmem_log)))
  exact opening_start_2_not_grammar x htag _ hans (hwP qa0 hmem)

/-! ### 2. Positive theorem under `x.tag = 2` (no parser or exposure hypothesis) -/

theorem adapter_grammar (x : AspisRR.Public) (htag : x.tag = 2) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (result : (Reply Wire × Patch Bytes State) × WalletStore)
    (h : AspisRR.RealDelivered.returns
      (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x st pc tape dig) result) :
    match result.1.1 with
    | some pub => ∀ qa ∈ result.1.2,
        TranscriptFrame40 (toInput parse pub).statement qa.1 ∨
        HeadShape BindingShape qa.1 ∨
        RootShape qa.1
    | none => True := by
  unfold adapterProgram at h
  dsimp only at h
  split at h
  · exact returns_readTasks_bind _ _ (fun z =>
      match z.1.1 with
      | some pubw => ∀ qa ∈ z.1.2,
          TranscriptFrame40 (toInput parse pubw).statement qa.1 ∨
          HeadShape BindingShape qa.1 ∨
          RootShape qa.1
      | none => True) (by
        intro tr z hz
        cases hz
        dsimp only [toInput_statement]
        intro qa hqa
        rcases List.mem_append.mp hqa with h1 | hr
        · rcases List.mem_append.mp h1 with ht | hh
          · exact Or.inl (transcript_frame40 x htag _ _ qa ht)
          · exact Or.inr (Or.inl (head_classified x _ dig _ tr qa hh))
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
          exact Or.inr (Or.inr ⟨_, _, rfl⟩)) _ result h
  · rename_i hobs
    cases h
    simp only [adapterResult]
    cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape with
    | inl tag => simp [wireReply]
    | inr op =>
      cases op with
      | none => simp [wireReply]
      | some z => exact False.elim (hobs z.1 z.2.1 z.2.2 ho)

theorem deliveredPatchGrammar_at_x
    (exposed : Wire → List Bytes) (parse : ManySpend2.AspisPublication.FullProofParser)
    (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public) (htag : x.tag = 2)
    (m : SS pivot g base words layout tower ext terminal queryPoint foldPoint)
    (ss : WalletStore) (cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    AllOut (fun w : (HonestCall.Reply Wire × Patch Bytes State) × WalletStore =>
      match w.1.1 with
      | some pub => ∀ qa ∈ w.1.2,
          TranscriptFrame40 (toInput parse pub).statement qa.1 ∨
          HeadShape BindingShape qa.1 ∨
          RootShape qa.1
      | none => True)
      ((RP exposed).simulateP.code i c r x m ss cc) := by
  intro dig
  apply allOut_of_returns
  intro result hret
  exact adapter_grammar pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 serialize variant available x htag ss m.1 m.2 dig parse result hret

theorem deliveredPatchGrammar_of_tag2
    (exposed : Wire → List Bytes) (parse : ManySpend2.AspisPublication.FullProofParser)
    (htag : ∀ x : AspisRR.Public, x.tag = 2) :
    DeliveredPatchGrammar (RP exposed) (toInput parse) := by
  intro i c r x m ss cc
  convert deliveredPatchGrammar_at_x pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges
      exposed parse i c r x (htag x) m ss cc
  rename_i w
  cases w.1.1 <;> exact Iff.rfl

theorem deliveredPatchGrammar_on_source_statements
    (exposed : Wire → List Bytes) (parse : ManySpend2.AspisPublication.FullProofParser)
    (i : Nat) (c : Unit) (r : Request)
    (bytes : List AspisR1.SemanticPublicWire.Byte)
    (ppub : ParsedPublic)
    (hparse : AspisR1.SemanticPublicWire.parsePublic bytes = some ppub)
    (m : SS pivot g base words layout tower ext terminal queryPoint foldPoint)
    (ss : WalletStore) (cc : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    AllOut (fun w : (HonestCall.Reply Wire × Patch Bytes State) × WalletStore =>
      match w.1.1 with
      | some pub => ∀ qa ∈ w.1.2,
          TranscriptFrame40 (toInput parse pub).statement qa.1 ∨
          HeadShape BindingShape qa.1 ∨
          RootShape qa.1
      | none => True)
      ((RP exposed).simulateP.code i c r
        (AspisR1.SelectedTranscriptParams.publicStatement bytes ppub hparse) m ss cc) :=
  deliveredPatchGrammar_at_x pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges
    exposed parse i c r _ (source_public_tag bytes ppub hparse) m ss cc

/-- Exact 120-entry partition of a publishing call's patch via `patched_transcript_prefix`
and `transcript_addresses`: 115 `TranscriptFrame40` prefix + 2 `HeadShape BindingShape` + 3 `RootShape`. -/
theorem published_patch_partition (x : AspisRR.Public) (htag : x.tag = 2)
    (pub : PVSim.Causal.Publication) (tc : Reader40) (tr : TreeReader)
    (variant : Fin 256) (dig nonce : State) :
    let patch := transcriptLogX x (replacePublication tr pub) tc ++
      headReadsX x variant dig nonce tr ++ topPatches tr
    patch.length = 120 ∧
    (patch.take 115).map Prod.fst = (transcriptReads10 x ⟨pub, transcriptAnswersX tc⟩).map Prod.fst ∧
    (∀ qa ∈ patch.take 115, TranscriptFrame40 x qa.1) ∧
    (∀ qa ∈ headReadsX x variant dig nonce tr, HeadShape BindingShape qa.1) ∧
    (∀ qa ∈ topPatches tr, RootShape qa.1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact published_patch_length _ _ _ _ _ _ _
  · rw [patched_transcript_prefix, ← transcript_addresses _ _ _ tr]
  · intro qa hqa
    rw [List.append_assoc, ← transcriptLogX_length x (replacePublication tr pub) tc, List.take_left] at hqa
    exact transcript_frame40 x htag (replacePublication tr pub) tc qa hqa
  · exact head_classified x variant dig nonce tr
  · intro qa hqa
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hqa
    exact ⟨_, _, rfl⟩

end Provider
end ManySpend.RplPrem.Grammar
end
#print axioms ManySpend.RplPrem.Grammar.opening_start_2_not_grammar
#print axioms ManySpend.RplPrem.Grammar.deliveredPatchGrammar_false_when_publishes_off_tag2
#print axioms ManySpend.RplPrem.Grammar.adapter_grammar
#print axioms ManySpend.RplPrem.Grammar.deliveredPatchGrammar_at_x
#print axioms ManySpend.RplPrem.Grammar.deliveredPatchGrammar_of_tag2
#print axioms ManySpend.RplPrem.Grammar.deliveredPatchGrammar_on_source_statements
#print axioms ManySpend.RplPrem.Grammar.published_patch_partition
