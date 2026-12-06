import RplPremFixBDefs

/-! Pure transcript-chain predecessor lemma for FixB `DeliveredTranscriptPred`:
- `recordsOf50_len_ge32`: every record in `recordsOf50` has payload length `≥ 32`.
- `transcriptLogX_duplexPred`: for any non-start entry of `transcriptLogX x pub tc`
  (= `transcriptReads10 x ⟨pub, transcriptAnswersX tc⟩`), when `pub.records` has
  widths `≥ 32` and `accepted40 tc = true`, `duplexPred qa.1 = some s` implies
  `s ∈ transcriptAnswersX tc`. -/
noncomputable section
open Classical HonestCall HonestCall.Rev2
namespace ManySpend.RplPrem.FixB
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
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisR1
open ManySpend.RplPrem ManySpend.RplPrem.B2a ManySpend.RplPrem.Grammar
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

theorem recordsOf50_len_ge32 {F E : Type} [Field F] [Field E]
    (gq : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (Dd : Full F E 10 64 22) (root : State) :
    ∀ rec ∈ recordsOf50 gq rep ext Dd root, 32 ≤ rec.payload.length := by
  intro rec hr
  simp only [recordsOf50, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn] at hr
  rcases hr with (rfl | ⟨i, rfl⟩) | hr
  · rw [(encodeQ23 _).property]
  · change 32 ≤ (encodeQ23 _).val.length
    rw [(encodeQ23 _).property]; omega
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [(encodeQ23 _).property]; omega
    · rw [(encodeQ23 _).property]; omega
    · rw [(encodeE23 _).property]; omega
    · rw [(encodeE23 _).property]
    · rw [(encodeE23 _).property]; omega
    · change 32 ≤ (bytes root ++ (encodeE23 _).val).length
      rw [List.length_append, bytes_length]; omega
    · rw [(encodeE23 _).property]; omega

private theorem payload10_zero_or_ge32 (gp : GamePublication)
    (hrec : ∀ rec ∈ gp.pub.records, 32 ≤ rec.payload.length) (r : Nat) :
    (gp.payload10 r).length = 0 ∨ 32 ≤ (gp.payload10 r).length := by
  unfold GamePublication.payload10
  cases hf : gp.pub.records.find? (fun p => p.row = r) with
  | none => left; rfl
  | some rec => right; exact hrec rec (List.mem_of_find?_eq_some hf)

private theorem semanticPayload10_zero_or_ge32 (gp : GamePublication)
    (hrec : ∀ rec ∈ gp.pub.records, 32 ≤ rec.payload.length) (r : Nat) :
    (semanticPayload10 gp r).2.length = 0 ∨ 32 ≤ (semanticPayload10 gp r).2.length := by
  unfold semanticPayload10
  split_ifs
  · right; simp [bytes_length]
  · exact payload10_zero_or_ge32 gp hrec r
  · exact payload10_zero_or_ge32 gp hrec r
  · exact payload10_zero_or_ge32 gp hrec r
  · exact payload10_zero_or_ge32 gp hrec r
  · left; rfl

private theorem le_length (n k : Nat) : (PVSim.Prelude.le n k).length = k := by
  simp [PVSim.Prelude.le]

private theorem duplexPred_semantic_absorb (x : AspisRR.Public) (s : State) (row : Nat)
    (tag : Fin 256) (payload : Bytes)
    (hlen : payload.length = 0 ∨ 32 ≤ payload.length) :
    duplexPred (AspisRR.Repaired.frameAddress x (.semantic s row tag payload)) = some s := by
  apply duplexPred_absorb_of_len_ne62
  simp only [RawTranscriptFrameBytes.absorb, List.length_append, bytes_length,
    List.length_cons, List.length_nil, RawTranscriptFrameBytes.lengthBytes, List.length_ofFn]
  omega

private theorem duplexPred_opening_absorb (s : State) (row : Nat) (payload : Bytes)
    (hlen : payload.length = 0 ∨ 32 ≤ payload.length) :
    duplexPred (OpeningFrame5.absorb s row payload).address = some s := by
  change duplexPred (bytes s ++ ([0, ⟨(0xa0 + row) % 256, by omega⟩] ++
    PVSim.Prelude.le payload.length 4 ++ payload)) = some s
  apply duplexPred_of_prefix_ne62
  simp only [List.length_append, bytes_length, List.length_cons, List.length_nil, le_length]
  omega

private theorem answer10_mem_transcriptAnswersX (p : PVSim.Causal.Publication) (tc : Reader40)
    (k : Nat) (hk : k < 115) :
    (⟨p, transcriptAnswersX tc⟩ : GamePublication).answer10 k ∈ transcriptAnswersX tc := by
  have hlen : (transcriptAnswersX tc).length = 115 := by simp [transcriptAnswersX]
  unfold GamePublication.answer10
  dsimp only
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem (by omega)

private theorem opening_domain_eq' :
    PVSim.Prelude.ascii "UNPROVED:R1:PRIVATE-SALTED:P3" =
      RawTranscriptFrameBytes.openingDomain := by
  decide +kernel

theorem transcriptLogX_duplexPred (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : Reader40)
    (hrec : ∀ rec ∈ pub.records, 32 ≤ rec.payload.length)
    (hacc : accepted40 tc = true)
    {qa : Bytes × State} (hqa : qa ∈ transcriptLogX x pub tc)
    (hnostart : ¬ (∃ root, qa.1 = AspisRR.Fixed.semanticStartAddress x root))
    {s : State} (hs : duplexPred qa.1 = some s) :
    s ∈ transcriptAnswersX tc := by
  let gp : GamePublication := ⟨pub, transcriptAnswersX tc⟩
  have hans : ∀ k < 115, gp.answer10 k ∈ transcriptAnswersX tc :=
    fun k hk => answer10_mem_transcriptAnswersX pub tc k hk
  change qa ∈ transcriptReads10 x gp at hqa
  simp only [transcriptReads10, List.mem_append, List.mem_singleton] at hqa
  rcases hqa with ((((rfl | hsem) | hopen0) | hopen) | hscan) | hrho
  · exact False.elim (hnostart ⟨gp.pub.roots.1, rfl⟩)
  · obtain ⟨r, hr, hqa⟩ := List.mem_flatMap.mp hsem
    have hr27 : r < 27 := List.mem_range.mp hr
    simp only [Row4.reads, List.mem_cons, List.not_mem_nil, or_false] at hqa
    rcases hqa with rfl | rfl | rfl
    · change duplexPred (AspisRR.Repaired.frameAddress x (.semantic (gp.answer10 (3 * r)) r
        (semanticPayload10 gp r).1 (semanticPayload10 gp r).2)) = some s at hs
      rw [duplexPred_semantic_absorb x _ _ _ _ (semanticPayload10_zero_or_ge32 gp hrec r)] at hs
      exact Option.some.inj hs ▸ hans (3 * r) (by omega)
    · change duplexPred (AspisRR.Fixed.challengeInput _) = some s at hs
      rw [duplexPred_challenge] at hs
      exact Option.some.inj hs ▸ hans (1 + 3 * r) (by omega)
    · change duplexPred (AspisRR.Fixed.advanceInput _) = some s at hs
      rw [duplexPred_advance] at hs
      exact Option.some.inj hs ▸ hans (1 + 3 * r) (by omega)
  · subst hopen0
    have haddr : (OpeningFrame5.start 2 (gp.answer10 81)).address =
        RawTranscriptFrameBytes.reseed 2 (gp.answer10 81) := by
      simp only [OpeningFrame5.address, RawTranscriptFrameBytes.reseed, opening_domain_eq']
    rw [haddr, duplexPred_reseed] at hs
    exact Option.some.inj hs ▸ hans 81 (by omega)
  · obtain ⟨r, hr, hqa⟩ := List.mem_flatMap.mp hopen
    have hr' := List.mem_range'.mp hr
    simp only [Block5.reads, List.mem_cons, List.not_mem_nil, or_false] at hqa
    rcases hqa with rfl | rfl | rfl
    · change duplexPred (OpeningFrame5.absorb (gp.answer10 (if r = 27 then 82 else 3 * r + 1)) r
        (gp.payload10 r)).address = some s at hs
      rw [duplexPred_opening_absorb _ _ _ (payload10_zero_or_ge32 gp hrec r)] at hs
      split_ifs at hs
      · exact Option.some.inj hs ▸ hans 82 (by omega)
      · exact Option.some.inj hs ▸ hans (3 * r + 1) (by omega)
    · change duplexPred (AspisRR.Fixed.challengeInput _) = some s at hs
      rw [duplexPred_challenge] at hs
      exact Option.some.inj hs ▸ hans (3 * r + 2) (by omega)
    · change duplexPred (AspisRR.Fixed.advanceInput _) = some s at hs
      rw [duplexPred_advance] at hs
      exact Option.some.inj hs ▸ hans (3 * r + 2) (by omega)
  · change qa ∈ _ :: _ at hscan
    rcases List.mem_cons.mp hscan with rfl | hpairs
    · change duplexPred (OpeningFrame5.absorb (gp.answer10 94) 31 (gp.payload10 31)).address = some s at hs
      rw [duplexPred_opening_absorb (gp.answer10 94) 31 (gp.payload10 31)
        (payload10_zero_or_ge32 gp hrec 31)] at hs
      exact Option.some.inj hs ▸ hans 94 (by omega)
    · obtain ⟨pr, hpr, hqa⟩ := List.mem_flatMap.mp hpairs
      simp only [scanner10, List.mem_map, List.mem_range] at hpr
      obtain ⟨b, hb, rfl⟩ := hpr
      simp only [Pair5.reads, List.mem_cons, List.not_mem_nil, or_false] at hqa
      rcases hqa with rfl | rfl
      · change duplexPred (AspisRR.Fixed.challengeInput _) = some s at hs
        rw [duplexPred_challenge] at hs
        exact Option.some.inj hs ▸ hans (95 + 2 * b) (by omega)
      · change duplexPred (AspisRR.Fixed.advanceInput _) = some s at hs
        rw [duplexPred_advance] at hs
        exact Option.some.inj hs ▸ hans (95 + 2 * b) (by omega)
  · obtain ⟨ps, s0, hs0⟩ := SimFresh.accepted_some tc hacc
    have hout : (scanner10 gp).outcome = .accepted ps s0 := by
      rw [SimFresh.scanner_outcome pub tc, hs0]
    have hs0_mem : s0 ∈ transcriptAnswersX tc := by
      have h' := hout
      unfold QueryReceipt5.outcome at h'
      rcases SimFresh.scan_state _ _ _ _ _ h' with rfl | ⟨pr, hpr, rfl⟩
      · exact hans 95 (by omega)
      · simp only [scanner10, List.mem_map, List.mem_range] at hpr
        obtain ⟨b, hb, rfl⟩ := hpr
        exact hans (97 + 2 * b) (by omega)
    have hrho_eq : rhoRow10 gp = ⟨s0, 32, [], gp.answer10 112, gp.answer10 113, gp.answer10 114⟩ := by
      simp only [rhoRow10, hout]
    rw [hrho_eq] at hrho
    simp only [Block5.reads, List.mem_cons, List.not_mem_nil, or_false] at hrho
    rcases hrho with rfl | rfl | rfl
    · rw [duplexPred_opening_absorb _ _ _ (Or.inl rfl)] at hs
      exact Option.some.inj hs ▸ hs0_mem
    · change duplexPred (AspisRR.Fixed.challengeInput _) = some s at hs
      rw [duplexPred_challenge] at hs
      exact Option.some.inj hs ▸ hans 112 (by omega)
    · change duplexPred (AspisRR.Fixed.advanceInput _) = some s at hs
      rw [duplexPred_advance] at hs
      exact Option.some.inj hs ▸ hans 112 (by omega)

end ManySpend.RplPrem.FixB
end
#print axioms ManySpend.RplPrem.FixB.recordsOf50_len_ge32
#print axioms ManySpend.RplPrem.FixB.transcriptLogX_duplexPred
