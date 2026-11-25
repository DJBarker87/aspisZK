import AspisRRKSC4Ordinary
import RWireRawBoundedCollision
import RawUnifiedDecoder

/-! Lift ordinary containing-trace completion to unrestricted byte addresses. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.TranscriptView

 theorem ordinary_raw_completion {M Cv : Type} {L : Nat}
    (p : Params M Cv L) (hD : 5 ≤ p.D) (iv : State)
    (pub : UnifiedSampler.Public L) (hlen : pub.pubBytes.length < 2^32) (htag : pub.tag = 2)
    (root : State) (payload : Nat → M) (hl : p.lbl 0 = 160)
    (he : p.enc (payload 0) = PublicInitFrame.emptyRecord)
    (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ e ∈ tr, e.2 = H e.1) (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv BinRawByteCollisionTargets.pred Q) emptyTable tr)
    (n : Nat) (hlo : 0 < n) (hhi : n < 26) (hlabel : p.lbl n = UnifiedLabels.label n)
    (initRead : Read tr (PublicInitFrame.addr pub.pubBytes pub.initFits root).toBytes)
    (reads : ∀ j, j ≤ n →
      let a := UnifiedSteps.address p hD (fun a => H a.toBytes) pub root payload j
      Read tr a.toBytes ∧ Read tr (squeezeA p (H a.toBytes)).toBytes ∧
        Read tr (advanceA p (H a.toBytes)).toBytes) :
    let a := UnifiedSteps.address p hD (fun a => H a.toBytes) pub root payload n
    let T := tableBefore emptyTable tr a.toBytes
    RawPublicSelectionLift.select L (FullPublicSelection.select p) a.toBytes T = some pub ∧
    ∃ own pend g, RawUnifiedDecoder.decode p hD pub a.toBytes T = some (own, pend, g) ∧
      bfollow g (traceFrom tr a.toBytes) own pend T =
        some (UnifiedRun.transcript p hD (fun a => H a.toBytes) pub root payload n,
          UnifiedRun.message root payload n,
          UnifiedRun.challenge p hD (fun a => H a.toBytes) pub root payload n) := by
  dsimp only
  let Hb : Addr L → State := fun a => H a.toBytes
  let bt := RawBoundedTrace.trace L tr
  let a := UnifiedSteps.address p hD Hb pub root payload n
  have canAbs (j : Nat) : CanonicalByteAddress.Canonical (UnifiedSteps.address p hD Hb pub root payload j) := by
    dsimp only [UnifiedSteps.address, absorbA]
    exact CanonicalByteAddress.canonical_ofBytes _ _
  have can : CanonicalByteAddress.Canonical a := canAbs n
  have liftRead (b : Addr L) (hc : CanonicalByteAddress.Canonical b)
      (hr : Read tr b.toBytes) : Read bt b := (RawBoundedCollision.read_trace L tr b).mpr ⟨hc, hr⟩
  have binit := liftRead _ (CanonicalByteAddress.canonical_ofBytes _ _) initRead
  have bread : ∀ j, j ≤ n →
      let b := UnifiedSteps.address p hD Hb pub root payload j
      Read bt b ∧ Read bt (squeezeA p (Hb b)) ∧ Read bt (advanceA p (Hb b)) := by
    intro j hj
    have hr := reads j hj
    exact ⟨liftRead _ (canAbs j) hr.1,
      liftRead _ (CanonicalByteAddress.canonical_ofBytes _ _) hr.2.1,
      liftRead _ (CanonicalByteAddress.canonical_ofBytes _ _) hr.2.2⟩
  have bounded := ordinary_bounded_completion p hD iv pub hlen htag root payload hl he Hb bt Q
    (RawBoundedTrace.trace_consistent L H tr consistent)
    ((RawBoundedTrace.firstReads_trace_le L tr).trans budget)
    (RWireRawBoundedCollision.no_duplex_collision {p with iv := iv} H tr Q consistent budget clean)
    n hlo hhi hlabel binit bread
  dsimp only at bounded
  have tab : tableBefore emptyTable bt a = RawBoundedTrace.table L (tableBefore emptyTable tr a.toBytes) := by
    have h := RawBoundedTrace.tableBefore_trace L emptyTable tr ⟨a, can⟩
    rw [RawBoundedTrace.table_empty] at h
    exact h
  have suffix := RawBoundedTrace.traceFrom_trace L tr (⟨a, can⟩ : CanonicalAddressEmbedding.AddrC L)
  change traceFrom bt a = RawBoundedTrace.trace L (traceFrom tr a.toBytes) at suffix
  obtain ⟨sel, own, pend, g, hd, hf⟩ := bounded
  change FullPublicSelection.select p a (tableBefore emptyTable bt a) = some pub at sel
  change UnifiedDecoder.decode p hD pub a (tableBefore emptyTable bt a) = some (own, pend, g) at hd
  change bfollow g (traceFrom bt a) own pend (tableBefore emptyTable bt a) = _ at hf
  rw [tab] at sel hd hf
  rw [suffix] at hf
  constructor
  · change RawPublicSelectionLift.select L (FullPublicSelection.select p)
      (CanonicalAddressEmbedding.toBytes ⟨a, can⟩) (tableBefore emptyTable tr a.toBytes) = _
    rw [RawPublicSelectionLift.of_canonical]
    exact sel
  · exact RawUnifiedDecoder.decodes_and_follows_of_legacy p hD pub ⟨a, can⟩
      (tableBefore emptyTable tr a.toBytes) (traceFrom tr a.toBytes) _ ⟨own, pend, g, hd, hf⟩

#print axioms ordinary_raw_completion
end AspisRR.RoundKSC4
end
