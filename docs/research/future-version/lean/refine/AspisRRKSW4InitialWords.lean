import AspisRRKSW4Initial
import AspisRRKS97Words

/-! Node-parameterised restoration at the initial commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 CanonicalCutEnrichedTranscript

 theorem NodeDecOf_of_r1 (node : BinMerkle32Path.Children → Bytes)
    (a : Bytes) (T : Table Bytes State) (own : BS Bytes State (List State))
    (pend : List (Bytes × Option State))
    (g : List State → List State → RawLiteralDecoderDensity.LiteralOutput)
    (hd : decR1 node a T = some (own, pend, g)) :
    NodeDecOf node a T = some (own, pend, g) := by
  unfold NodeDecOf
  rw [hd]

 theorem choose_initial_c1 {O : Type} (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (v : View Bytes State O)
    (iv : State) (Q : Nat) (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (outside : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (rv : RawCutProverCompiler.RunView) (trace : rv.1 = v.1)
    (pub : LiteralTranscript.Public) (a : Bytes) (root : State)
    (frame : RawCutWordsFromView.frameFromView D rv 0 = a)
    (root_eq : RawCutWordsFromView.rootFrom 8 a = root) :
    (AspisRR.RoundKS95.choose node a (tableBefore emptyTable v.1 a)
      (FS.emptyPrefix pub) (.initial root)).c1 =
      (AspisRR.RoundKS79.wordsFromRun node D rv).c1 := by
  have eq := (AspisRR.RoundKS97.words_or_collision node iv Q H v consistent budget
    a a a root root root).resolve_right outside
  have eq1 := congrArg (fun w : Words => w.c1) eq
  simpa only [AspisRR.RoundKS95.choose, AspisRR.RoundKS95.words,
    wordsFromMaps, AspisRR.RoundKS79.wordsFromRun, trace, frame, root_eq,
    LiteralTableWordChoice.c1Root, LiteralTableWordChoice.messageAt,
    FS.emptyPrefix, FS.Prefix.round, List.length_nil, ↓reduceIte,
    Option.bind_some, Option.getD_some] using eq1

 theorem initial_node_decodes (node : BinMerkle32Path.Children → Bytes)
    (pub : LiteralTranscript.Public) (htag : pub.tag = 2)
    (root iv : State) (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (budget : firstReads emptyTable tr ≤ Q)
    (outside : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      emptyTable tr)
    (reads :
      let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
      let a := PublicInitFrame.row0 SelectedTranscriptParams.params
        (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (H init.toBytes)
      Read tr init.toBytes ∧ Read tr a.toBytes ∧
        Read tr (squeezeA SelectedTranscriptParams.params (H a.toBytes)).toBytes ∧
        Read tr (advanceA SelectedTranscriptParams.params (H a.toBytes)).toBytes)
    (W : Words)
    (words :
      let raw := (PublicInitFrame.addr pub.pubBytes pub.initFits root).toBytes
      (AspisRR.RoundKS95.choose node raw (tableBefore emptyTable tr raw)
        (FS.emptyPrefix pub) (.initial root)).c1 = W.c1) :
    let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
    let a := PublicInitFrame.row0 SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (H init.toBytes)
    ∃ own pend g,
      NodeDecOf node init.toBytes (tableBefore emptyTable tr init.toBytes) = some (own, pend, g) ∧
      bfollow g (traceFrom tr init.toBytes) own pend (tableBefore emptyTable tr init.toBytes) =
        some (FS.emptyPrefix pub, LiteralTranscript.Message.initial root W.c1,
          TranscriptView.liftChallenge
            (SelectedTranscriptParams.params.σ 0
              (H (squeezeA SelectedTranscriptParams.params (H a.toBytes)).toBytes),
              H (advanceA SelectedTranscriptParams.params (H a.toBytes)).toBytes)) := by
  dsimp only at words ⊢
  let p := SelectedTranscriptParams.params
  have hD : 5 ≤ p.D := by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  have hlen : pub.pubBytes.length < 2^32 := by
    have h := pub.initFits
    change 75 + pub.pubBytes.length ≤ 131072 at h
    omega
  let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
  let T := tableBefore emptyTable tr init.toBytes
  have can : CanonicalByteAddress.Canonical init := CanonicalByteAddress.canonical_ofBytes _ _
  have hs : RawFullPublicSelection.select init.toBytes T = some pub := by
    unfold RawFullPublicSelection.select
    change RawPublicSelectionLift.select SelectedTranscriptParams.L
      (FullPublicSelection.select p)
      (CanonicalAddressEmbedding.toBytes ⟨init, can⟩) T = some pub
    rw [RawPublicSelectionLift.of_canonical _ _ ⟨init, can⟩]
    exact FullPublicSelection.initial p pub root hlen htag _
  obtain ⟨own, pend, g, hd, hf⟩ :=
    initial_erased_decodes p hD pub hlen root iv H tr Q consistent budget outside reads
  let f := RawLiteralDecoderDensity.restore (AspisRR.RoundKS95.choose node init.toBytes T)
  have hdec : decR1 node init.toBytes T = some (own, pend, fun x xs => f (g x xs)) := by
    unfold decR1 RawAdaptiveLiteralDecoder.decode
    rw [hs, Option.bind_some]
    unfold RawLiteralDecoderDensity.decode
    rw [hd]
    rfl
  refine ⟨own, pend, fun x xs => f (g x xs), NodeDecOf_of_r1 node _ T _ _ _ hdec, ?_⟩
  rw [BackgroundOutputMap.bfollow_map, hf]
  apply congrArg some
  change (FS.emptyPrefix pub, LiteralTranscript.Message.initial root
    (AspisRR.RoundKS95.choose node init.toBytes T (FS.emptyPrefix pub) (.initial root)).c1, _) = _
  rw [words]

#print axioms NodeDecOf_of_r1
#print axioms choose_initial_c1
#print axioms initial_node_decodes
end AspisRR.RoundKSW4
end
