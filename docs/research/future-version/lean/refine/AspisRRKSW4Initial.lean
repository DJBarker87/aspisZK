import AspisRRKSW4Statement
import RWireRawBoundedCollision

/-! Initial-row completion with an arbitrary collision-event IV. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSW4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

/-- The initial decoder does not use the collision event's IV. -/
theorem initial_erased_decodes {M Cv : Type} {L : Nat}
    (p : Params M Cv L) (hD : 5 ≤ p.D) (pub : UnifiedSampler.Public L)
    (hlen : pub.pubBytes.length < 2^32) (root iv : State)
    (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (budget : firstReads emptyTable tr ≤ Q)
    (outside : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q)
      emptyTable tr)
    (reads :
      let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
      let a := PublicInitFrame.row0 p hD (H init.toBytes)
      Read tr init.toBytes ∧ Read tr a.toBytes ∧
        Read tr (squeezeA p (H a.toBytes)).toBytes ∧
        Read tr (advanceA p (H a.toBytes)).toBytes) :
    let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
    let a := PublicInitFrame.row0 p hD (H init.toBytes)
    ∃ own pend g,
      RawUnifiedDecoder.decode p hD pub init.toBytes (tableBefore emptyTable tr init.toBytes) =
        some (own, pend, g) ∧
      bfollow g (traceFrom tr init.toBytes) own pend (tableBefore emptyTable tr init.toBytes) =
        some (FS.emptyPrefix pub, TranscriptView.Message.initial root,
          TranscriptView.liftChallenge
            (p.σ 0 (H (squeezeA p (H a.toBytes)).toBytes),
              H (advanceA p (H a.toBytes)).toBytes)) := by
  dsimp only at reads ⊢
  let init := PublicInitFrame.addr pub.pubBytes pub.initFits root
  let Hb : Addr L → State := fun a => H a.toBytes
  let p' : Params M Cv L := { p with iv := iv }
  let bt := RawBoundedTrace.trace L tr
  have clean : ¬ hitsBad (badColl p' Q) emptyTable bt :=
    RWireRawBoundedCollision.no_duplex_collision p' H tr Q consistent budget outside
  have can : CanonicalByteAddress.Canonical init := CanonicalByteAddress.canonical_ofBytes _ _
  have liftRead (a : Addr L) (hc : CanonicalByteAddress.Canonical a)
      (hr : Read tr a.toBytes) : Read bt a :=
    (RawBoundedCollision.read_trace L tr a).mpr ⟨hc, hr⟩
  have hi := liftRead init can reads.1
  let a := PublicInitFrame.row0 p hD (Hb init)
  have ca : CanonicalByteAddress.Canonical a := by
    dsimp only [a, PublicInitFrame.row0]
    exact CanonicalByteAddress.canonical_ofBytes _ _
  have cs : CanonicalByteAddress.Canonical (squeezeA p (Hb a)) := by
    exact CanonicalByteAddress.canonical_ofBytes _ _
  have cd : CanonicalByteAddress.Canonical (advanceA p (Hb a)) := by
    exact CanonicalByteAddress.canonical_ofBytes _ _
  have ha := liftRead a ca reads.2.1
  have hs := liftRead (squeezeA p (Hb a)) cs reads.2.2.1
  have hd := liftRead (advanceA p (Hb a)) cd reads.2.2.2
  have hf := InitialTrace.follows p' hD Hb bt Q
    (RawBoundedTrace.trace_consistent L H tr consistent)
    ((RawBoundedTrace.firstReads_trace_le L tr).trans budget) clean init hi ha hs hd 0
  have hp := PublicInitParse.parse_addr pub.pubBytes hlen pub.initFits root
  let T := RawBoundedTrace.table L (tableBefore emptyTable tr init.toBytes)
  have tab : tableBefore emptyTable bt init = T := by
    have h := RawBoundedTrace.tableBefore_trace L emptyTable tr ⟨init, can⟩
    rw [RawBoundedTrace.table_empty] at h
    exact h
  rw [tab] at hf
  let own := InitialSamplerLaw.own p init (PublicInitFrame.row0 p hD)
  let g := fun x bs => UnifiedInitialDecoder.output p pub root x bs
  change bfollow (fun x bs => (p.σ 0 (bs.headD default), x))
    (traceFrom bt init) own [] T =
    some (p.σ 0 (Hb (squeezeA p (Hb a))), Hb (advanceA p (Hb a))) at hf
  have hdi : UnifiedInitialDecoder.decode p hD pub init T = some (own, [], g) :=
    UnifiedInitialDecoder.decode_of_parse p hD pub init T root hp
  have hfi : bfollow g (traceFrom bt init) own [] T =
      some (FS.emptyPrefix pub, TranscriptView.Message.initial root,
        TranscriptView.liftChallenge
          (p.σ 0 (Hb (squeezeA p (Hb a))), Hb (advanceA p (Hb a)))) := by
    have hm := BackgroundOutputMap.bfollow_map
      (fun ch => ((FS.emptyPrefix pub, TranscriptView.Message.initial root,
        TranscriptView.liftChallenge ch) : JointTranscriptView.Output M Cv L))
      (fun x bs => (p.σ 0 (bs.headD default), x)) (traceFrom bt init) own [] T
    rw [hf] at hm
    exact hm
  have hdu : UnifiedDecoder.decode p hD pub init T =
      DecoderStateList.lift (UnifiedInitialDecoder.decode p hD pub) init T := by
    rw [UnifiedDecoder.decode_of_init_parse p hD pub init T root hp,
      UnifiedDecoder.component_initial]
  apply RawUnifiedDecoder.decodes_and_follows_of_legacy p hD pub ⟨init, can⟩
    (tableBefore emptyTable tr init.toBytes) (traceFrom tr init.toBytes)
  refine ⟨_, [], _, hdu.trans (DecoderStateList.lift_of_decode _ init T own [] g hdi), ?_⟩
  rw [DecoderStateList.lifted_follow]
  have ht := RawBoundedTrace.traceFrom_trace L tr (⟨init, can⟩ : CanonicalAddressEmbedding.AddrC L)
  change traceFrom bt init = RawBoundedTrace.trace L (traceFrom tr init.toBytes) at ht
  rw [ht] at hfi
  exact hfi

#print axioms initial_erased_decodes
end AspisRR.RoundKSW4
end
