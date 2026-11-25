import AspisRRKSW4Statement
import AspisRRKSC4IV
import InitialPublicWalkTrace
import R1UnifiedSemanticInjection
import R1UnifiedSemanticActualView

/-! Ordinary-row completion in any consistent containing trace, at any event IV. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.TranscriptView

 theorem ordinary_bounded_completion {M Cv : Type} {L : Nat}
    (p : Params M Cv L) (hD : 5 ≤ p.D) (iv : State)
    (pub : UnifiedSampler.Public L) (hlen : pub.pubBytes.length < 2^32) (htag : pub.tag = 2)
    (root : State) (payload : Nat → M) (hl : p.lbl 0 = 160)
    (he : p.enc (payload 0) = PublicInitFrame.emptyRecord)
    (H : Addr L → State) (tr : List (Addr L × State)) (Q : Nat)
    (consistent : ∀ e ∈ tr, e.2 = H e.1) (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (badColl {p with iv := iv} Q) emptyTable tr)
    (n : Nat) (hlo : 0 < n) (hhi : n < 26) (hlabel : p.lbl n = UnifiedLabels.label n)
    (initRead : Read tr (PublicInitFrame.addr pub.pubBytes pub.initFits root))
    (reads : ∀ j, j ≤ n →
      let a := UnifiedSteps.address p hD H pub root payload j
      Read tr a ∧ Read tr (squeezeA p (H a)) ∧ Read tr (advanceA p (H a))) :
    let a := UnifiedSteps.address p hD H pub root payload n
    let T := tableBefore emptyTable tr a
    FullPublicSelection.select p a T = some pub ∧
    ∃ own pend g, UnifiedDecoder.decode p hD pub a T = some (own, pend, g) ∧
      bfollow g (traceFrom tr a) own pend T =
        some (UnifiedRun.transcript p hD H pub root payload n,
          UnifiedRun.message root payload n, UnifiedRun.challenge p hD H pub root payload n) := by
  dsimp only
  let p' : Params M Cv L := {p with iv := iv}
  let s := UnifiedRecords.previous p hD H pub root payload
  let absorbed := UnifiedRecords.absorbed p hD H pub root payload
  let a := UnifiedSteps.address p hD H pub root payload n
  let T := tableBefore emptyTable tr a
  let rs := UnifiedRecords.records p hD H pub root payload n
  have hroot : s 0 = H (PublicInitFrame.addr pub.pubBytes pub.initFits root) := rfl
  have habs : ∀ j < n, absorbed j = H (absorbA p' (s j) (p.lbl j)
      (p.enc (payload j)) (p.encLen (payload j))) := by intro j _; rfl
  have hstep : ∀ j < n, s (j+1) = H (advanceA p' (absorbed j)) := by
    intro j hj
    dsimp only [s]
    rw [UnifiedPhases.previous_state p hD H pub root payload (j+1) (by omega)]
    exact UnifiedSteps.state_step p hD H pub root payload hl he j (by omega) (by omega)
  have har : ∀ j < n, Read tr (absorbA p' (s j) (p.lbl j)
      (p.enc (payload j)) (p.encLen (payload j))) := by
    intro j hj
    exact (reads j (by omega)).1
  have hdr : ∀ j < n, Read tr (advanceA p' (absorbed j)) := by
    intro j hj
    exact (reads j (by omega)).2.2
  have ha : Read tr a := (reads n (by omega)).1
  have hp : a.toBytes.take 32 = bytes (s n) := toBytes_absorbA p _ _ _ _
  have walk := InitialPublicWalkTrace.walk_before_next p' pub hlen htag root H tr Q
    consistent budget clean 27 n hlo (by omega) s absorbed p.lbl
    (fun j => p.enc (payload j)) (fun j => p.encLen (payload j)) hroot initRead habs hstep har hdr a ha hp
  rw [initial_public_walk_iv] at walk
  have selected : FullPublicSelection.select p a T = some pub := by
    change FullPublicSelection.select p (absorbA p (s n) (p.lbl n)
      (p.enc (payload n)) (p.encLen (payload n))) T = _
    rw [FullPublicSelection.early p _ _ _ _ n (by omega) hlabel]
    change SemanticPublicSelection.select p T (s n) = _
    unfold SemanticPublicSelection.select
    change (InitialPublicWalk.walk p T 27 (s n)).map (fun r => r.1.1) = _
    rw [walk]
    rfl
  have typedWalk := InitialWalkTrace.walk_before_next p' pub.pubBytes hlen pub.initFits root H tr Q
    consistent budget clean 27 n hlo (by omega) s absorbed p.lbl
    (fun j => p.enc (payload j)) (fun j => p.encLen (payload j)) hroot initRead habs hstep har hdr a ha hp
  rw [initial_walk_iv] at typedWalk
  have typed : UnifiedSemanticRecovery.typed p pub.pubBytes T 27 (s n) = some (root, rs) := by
    unfold UnifiedSemanticRecovery.typed
    change (InitialWalk.walk p pub.pubBytes T 27 (s n)).bind _ = _
    rw [typedWalk]
    simp only [Option.bind_some]
    rw [RawRoundCompletion.decode_records, UnifiedSemanticRecords.records_eq]
    rfl
  have cells := DuplexRecordPrefix.table_cells p' H tr Q consistent budget clean s absorbed p.lbl
    (fun j => p.enc (payload j)) (fun j => p.encLen (payload j))
    (PublicInitFrame.addr pub.pubBytes pub.initFits root) hroot initRead n habs hstep har hdr a ha hp
  have known : ∀ r ∈ rs, ∃ b, T b = some r.2.1 := by
    intro r hr
    change r ∈ (List.range n).map
      (fun j => (s j, absorbed j, payload j, UnifiedRun.state p hD H pub root payload (j+1))) at hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact ⟨UnifiedSteps.address p hD H pub root payload j, (cells.2 j (List.mem_range.mp hj)).1⟩
  have prefixReads : ∀ r ∈ rs, Read tr (squeezeA p' r.2.1) := by
    intro r hr
    change r ∈ (List.range n).map
      (fun j => (s j, absorbed j, payload j, UnifiedRun.state p hD H pub root payload (j+1))) at hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    exact (reads j (Nat.le_of_lt (List.mem_range.mp hj))).2.1
  let ctx : UnifiedSemanticContext.Context M := ⟨root, rs, payload n⟩
  have length : rs.length = n := UnifiedRecords.records_length p hD H pub root payload n
  have parse : UnifiedSemanticContext.parse p pub.pubBytes a T = some ctx :=
    UnifiedSemanticContext.parse_of_checks p pub.pubBytes a T (s n) (p.lbl n) (p.enc (payload n))
      root rs (payload n) (parseAbsorb_absorbA p _ _ _ _) typed
      (by rw [length]; exact IndexedMessage.read_encoded p n (payload n))
  have absorbParse : parseAbsorb a = some (s n, p.lbl n, p.enc (payload n)) :=
    parseAbsorb_absorbA p _ _ _ _
  have follow := PrefixNextTrace.follows_after_prefix p' H tr Q consistent budget clean a ha
    (by rw [absorbParse]; rfl) (reads n (by omega)).2.1
    (reads n (by omega)).2.2 rs known prefixReads
  rw [prefix_output_iv, complete_rounds_iv] at follow
  have decoded := UnifiedSemanticDecoder.decode_of_parse p pub a T ctx parse
    (by change 0 < rs.length; omega) (by change rs.length < 26; omega)
  have mapped := UnifiedSemanticDecoder.follows_map pub ctx (PrefixNextLaw.output p T rs)
    (traceFrom tr a) (QueryNextLaw.own p a)
    ((PrefixAnswers.missing p T rs).map fun b => (b, none)) T _ follow
  rw [length] at mapped
  have actual := mapped.trans (congrArg some
    (UnifiedSemanticActualView.actual_output p hD H pub root payload hl he n hlo hhi))
  refine ⟨selected, BackgroundOwnMap.map (fun x => [x]) (QueryNextLaw.own p a),
    (PrefixAnswers.missing p T rs).map (fun b => (b, none)),
    (fun xs bs => UnifiedSemanticDecoder.output p pub T ctx (xs.headD default) bs), ?_, ?_⟩
  · change UnifiedDecoder.decode p hD pub (absorbA p (s n) (p.lbl n)
      (p.enc (payload n)) (p.encLen (payload n))) T = _
    rw [UnifiedDecoder.decode_of_absorb p hD pub T _ n _ _ (by omega) hlabel,
      UnifiedDecoder.component_semantic p hD pub n hlo hhi]
    exact DecoderStateList.lift_of_decode _ a T _ _ _ decoded
  · rw [DecoderStateList.lifted_follow]
    exact actual

#print axioms ordinary_bounded_completion
end AspisRR.RoundKSC4
end
