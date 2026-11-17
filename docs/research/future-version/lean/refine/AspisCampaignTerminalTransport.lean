import AspisCampaignTerminalDensity

/-! Terminal address geometry is retained through parsed contexts and literal
restoration. No restriction on oracle answers, pending answers, or prefixes. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.Terminal
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open LiteralDecoderEnrichment CanonicalCutEnrichedTranscript RawLiteralDecoderDensity
attribute [local instance] Classical.propDecidable

/-- Geometry of the three terminal address widths, including the domain byte. -/
def TerminalAddress (a : Bytes) : Prop :=
  (a.length = 65 ∨ a.length = 514 ∨ a.length = 162) ∧
    (a.head? = some 18 ∨ a.head? = some 16)

theorem terminal_init_none (a : Addr SelectedTranscriptParams.L)
    (ha : TerminalAddress a.toBytes) (pub : Bytes) : PublicInitParse.parse pub a = none := by
  cases h : PublicInitParse.parse pub a with
  | none => rfl
  | some c =>
    have he := (PublicInitParse.parse_sound pub a c h).2
    have hh := congrArg List.head? he
    simp [PublicInitFrame.domain] at hh
    rcases ha.2 with hn | hn <;> rw [hh] at hn <;> cases hn

theorem terminal_payload (a : Addr SelectedTranscriptParams.L)
    (ha : TerminalAddress a.toBytes) (s : State)
    (label : AspisV8R19.DuplexFrames.Byte) (data : Bytes)
    (hp : parseAbsorb a = some (s,label,data)) : MerklePayloadLength data.length := by
  unfold parseAbsorb at hp
  dsimp only at hp
  split at hp
  · have hd := congrArg (fun x => x.2.2) (Option.some.inj hp)
    change a.toBytes.drop 34 = data at hd
    rw [← hd, List.length_drop]
    rcases ha.1 with h | h | h <;> simp [h, MerklePayloadLength]
  · simp at hp

theorem indexed_payload (i : Nat) (label : AspisV8R19.DuplexFrames.Byte)
    (data : Bytes) (m : SelectedTranscriptParams.Message)
    (hr : IndexedMessage.read SelectedTranscriptParams.params i label data = some m) :
    m.val = data := by
  exact (IndexedMessage.read_sound SelectedTranscriptParams.params i label data m hr).2.2

theorem semantic_message (pub : Bytes) (a : Addr SelectedTranscriptParams.L)
    (T : Table (Addr SelectedTranscriptParams.L) State)
    (ctx : UnifiedSemanticContext.Context SelectedTranscriptParams.Message)
    (ha : TerminalAddress a.toBytes)
    (hp : UnifiedSemanticContext.parse SelectedTranscriptParams.params pub a T = some ctx) :
    MerklePayloadLength ctx.message.val.length := by
  obtain ⟨s,l,d,hd,_,hr⟩ := UnifiedSemanticContext.parse_sound _ _ _ _ _ hp
  rw [indexed_payload _ _ _ _ hr]
  exact terminal_payload a ha s l d hd

theorem opening_message (pub : LiteralTranscript.Public) (a : Addr SelectedTranscriptParams.L)
    (T : Table (Addr SelectedTranscriptParams.L) State)
    (ctx : UnifiedSemanticContext.Context SelectedTranscriptParams.Message)
    (ha : TerminalAddress a.toBytes)
    (hp : UnifiedOpeningDecoder.parse SelectedTranscriptParams.params pub a T = some ctx) :
    MerklePayloadLength ctx.message.val.length := by
  obtain ⟨s,l,d,hd,_,hr⟩ := UnifiedOpeningDecoder.parse_sound _ _ _ _ _ hp
  rw [indexed_payload _ _ _ _ hr]
  exact terminal_payload a ha s l d hd

theorem joint_message (pub : Bytes) (tag : AspisV8R19.DuplexFrames.Byte)
    (a : Addr SelectedTranscriptParams.L) (T : Table (Addr SelectedTranscriptParams.L) State)
    (ctx : JointContext.Context SelectedTranscriptParams.Message SelectedTranscriptParams.L)
    (ha : TerminalAddress a.toBytes)
    (hp : JointContext.parse SelectedTranscriptParams.params pub tag 27 4 a T = some ctx) :
    MerklePayloadLength ctx.nextMessage.val.length := by
  unfold JointContext.parse at hp
  obtain ⟨⟨s,l,d⟩, hd, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨walk, _, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨previous, _, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨recovered, _, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨qm, _, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨nm, hr, hp⟩ := Option.bind_eq_some_iff.mp hp
  cases hp
  rw [indexed_payload _ _ _ _ hr]
  exact terminal_payload a ha s l d hd

/-- Literal restoration changes metadata but preserves the payload bytes. -/
theorem restored_message (w : Words) (i : Nat) (m : SelectedTranscriptParams.Message)
    (hm : MerklePayloadLength m.val.length) : MerkleMessage (message w i (.payload m)) :=
  ⟨m, erase_message w i (.payload m), hm⟩

theorem restored_row_bound (w : Words) (P : ErasedPrefix)
    (m : SelectedTranscriptParams.Message) (hm : MerklePayloadLength m.val.length) :
    independentMean (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) P.round P
      (.payload m)).toProgram
      (fun v => indicator (AspisAcceptance.bad AspisOneTx.decodePairS
        (restorePrefix w P) (message w P.round (.payload m)) v.2)) ≤ rowAtomCap P.round := by
  have h := independent_row_bound (restorePrefix w P) (message w P.round (.payload m))
    (restored_message w P.round m hm)
  simpa only [LiteralTranscript.samp, prefix_round, erase_prefix, erase_message] using h

#print axioms terminal_init_none
#print axioms terminal_payload
#print axioms semantic_message
#print axioms opening_message
#print axioms joint_message
#print axioms restored_row_bound
end AspisCampaign.Terminal
end
