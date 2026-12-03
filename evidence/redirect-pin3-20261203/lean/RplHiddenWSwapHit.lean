import RplEffectiveReadback
import RplAdapterReadback
import RplPublicationRestore
import RplSelectedTapeSwap
import RplHiddenWTreeDistinct
import RplHiddenWCleanRun

/-! Post-swap to pre-swap reduction for withheld calls (JOB gm-hidden2):
Shows that if a post-`selectedTapeSwap` draw hits `forbiddenList cr` on either
`adapterProgram`'s installed patch or `readTasks`'s queries, then the pre-swap
`(pc, tape)` satisfies either `¬ DistinctAt` or the `rpl_patch_and_tasks_fresh`
hit event against `forbiddenList cr`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.Rpl ManySpend.RplCoupling
open ManySpend.RplOrdered ManySpend.FiniteTree ManySpend.TraceFold
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

/-! ### 1. `progQueryList` of `readTasks` under triangular reconstruction -/

theorem setLabel_curryReader (f : Slot → State) (c : Slot) (v : State) :
    setLabel (curryReader f) c v = curryReader (Function.update f c v) := by
  funext t i
  simp only [setLabel, curryReader, Function.update]
  by_cases h : (t, i) = c
  · subst h; simp
  · simp [h]

theorem progQueryList_readTasks_reconstruct (H : Bytes → State) (tasks : List Task)
    (original current : Slot → State)
    (ordered : Triangular Task.target taskAddress tasks)
    (outside : AgreesOutside Task.target tasks current original)
    (installed : ∀ a ∈ tasks, H (taskAddress a original) = original a.target) :
    progQueryList H (readTasks tasks (curryReader current)) =
      tasks.map (fun a => a.address (curryReader original)) := by
  induction tasks generalizing current with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨hhead, hrest⟩ := ordered
    have haddr : a.address (curryReader current) = a.address (curryReader original) :=
      hhead current original outside
    have hval : H (a.address (curryReader original)) = original a.target :=
      installed a List.mem_cons_self
    simp only [readTasks, progQueryList, List.map_cons]
    rw [haddr, hval, setLabel_curryReader]
    congr 1
    apply ih (Function.update current a.target (original a.target)) hrest
    · intro c hc
      by_cases hca : c = a.target
      · subst hca; simp [Function.update]
      · simp only [Function.update, hca, ite_false]
        exact outside c (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hmr
          · exact hca rfl
          · exact hc hmr)
    · intro b hb
      exact installed b (List.mem_cons_of_mem a hb)

theorem finiteTaskSwap_progQueryList_effective
    (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (outside : Bytes → State) (s : OracleState Bytes State)
    (patchCover : ∀ q : ↥D, ∀ b owner, (q.val, b, owner) ∈ s.patches → q ∈ blocked)
    (t : FiniteTable D C) (ordered : Triangular Task.target taskAddress tasks)
    (coherent : TargetCoherent tasks)
    (distinct : (tasks.dedup.map (fun a => taskAddress a (finiteSeed C (seedPart t)))).Nodup)
    (fresh : ∀ a ∈ tasks, taskAddress a (finiteSeed C (seedPart t)) ∉ blocked.image Subtype.val) :
    let m := finiteTaskSwap D C blocked tasks.dedup
      (fun a ha => targets a (List.mem_dedup.mp ha))
      (fun a ha => cover a (List.mem_dedup.mp ha)) t
    progQueryList (effective s.patches (extendTable D outside (oraclePart m)))
      (readTasks tasks (curryReader (finiteSeed C (seedPart m)))) =
        tasks.map (fun a => a.address (curryReader (finiteSeed C (seedPart t)))) := by
  have unique : (tasks.dedup.map Task.target).Nodup := by
    apply (List.nodup_map_iff_inj_on (List.nodup_dedup tasks)).2
    intro a ha b hb heq
    exact coherent a (List.mem_dedup.mp ha) b (List.mem_dedup.mp hb) heq
  apply progQueryList_readTasks_reconstruct _ tasks _ _ ordered
  · have ho := finiteTaskSwap_outside D C blocked tasks.dedup
      (fun a ha => targets a (List.mem_dedup.mp ha))
      (fun a ha => cover a (List.mem_dedup.mp ha)) t
    intro c hc
    exact ho c (fun hm => hc (by
      obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨a, List.mem_dedup.mp ha, heq⟩))
  · intro a ha
    have hp : findPatch s.patches (taskAddress a (finiteSeed C (seedPart t))) = none := by
      apply (HonestCall.RevPublic.patch_none s.patches _).mpr
      rintro ⟨q, b, owner⟩ hz heq
      dsimp only at heq
      subst q
      exact fresh a ha (Finset.mem_image.mpr
        ⟨⟨_, cover a ha (seedPart t)⟩, patchCover _ b owner hz, rfl⟩)
    simp only [effective, hp]
    exact finiteTaskSwap_install D C blocked tasks.dedup
      (fun a ha => targets a (List.mem_dedup.mp ha))
      (fun a ha => cover a (List.mem_dedup.mp ha)) outside t
      (ordered.sublist (List.dedup_sublist tasks)) unique distinct
      (fun a ha => fresh a (List.mem_dedup.mp ha)) a (List.mem_dedup.mpr ha)

/-! ### 2. `selectedTapeSwap` anchor preservation and post-swap → pre-swap hit reduction -/

section SwapHit

attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader Finset.univ attemptAddressCarrier
attribute [-instance] Subtype.instDecidableEq

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)

theorem anchorKeep_of_mem_reads
    (D : Finset Bytes) (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)
    (outside : Bytes → State) (cr : CleanRec) (s_k : OracleState Bytes State) (q0 : Bytes)
    (hq0 : q0 ∈ cr.reads)
    (j : Fin PTOP.CallLawPivot.K) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :
    effective s_k.patches
      (extendTable D outside
        (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          D (blockedOf D cr) cover j H tape).1) q0 =
    effective s_k.patches (extendTable D outside H) q0 := by
  apply effective_eq_of_eq
  unfold extendTable
  by_cases hmem : q0 ∈ D
  · simp only [dif_pos hmem]
    have hb : ⟨q0, hmem⟩ ∈ blockedOf D cr := by
      simp only [blockedOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl hq0
    exact fixedAttemptSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
      D (blockedOf D cr) cover j H tape ⟨q0, hmem⟩ hb
  · simp only [dif_neg hmem]

private theorem callDraw_of_selectedIndex_some
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K)
    (hsel : selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape = some j) :
    ∃ pub replay,
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) := by
  unfold selectedIndex at hsel
  unfold callDraw
  cases ho : callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape with
  | none => rw [ho] at hsel; simp [publicationChoice] at hsel
  | some p =>
    obtain ⟨i, out⟩ := p
    rw [ho] at hsel
    cases out with
    | inl tag => simp [ManySpend.GuardIndep.tagOf, publicationChoice] at hsel
    | inr opt =>
      cases opt with
      | none => simp [ManySpend.GuardIndep.tagOf, publicationChoice] at hsel
      | some pr =>
        have hi : i = j := Option.some.inj hsel
        subst hi
        exact ⟨pr.1, pr.2, rfl⟩

private theorem callDraw_not_pub_of_selectedIndex_none
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (hsel : selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig tape = none)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State)) :
    callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape ≠ .inr (some (j, pub, replay)) := by
  intro h
  unfold selectedIndex at hsel
  unfold callDraw at h
  cases ho : callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some p =>
    obtain ⟨i, out⟩ := p
    rw [ho] at h hsel
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr opt =>
      cases opt with
      | none => simp [modelOutput31] at h
      | some pr => simp [ManySpend.GuardIndep.tagOf, publicationChoice] at hsel

private theorem attemptDraw_of_callDraw_w (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id j.val (tape j) = .inr (some (pub, replay)) := by
  unfold callDraw callOutcome at h
  cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some r =>
    obtain ⟨i, out⟩ := r
    rw [ho] at h
    have hs := ManySpend.SimFresh.runRetry_at _ _ _ _ _ i out ho
    rw [Nat.zero_add] at hs
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr opt =>
      cases opt with
      | none => simp [modelOutput31] at h
      | some o =>
        simp only [modelOutput31] at h
        have hpair : (i, o) = (j, (pub, replay)) := Option.some.inj (Sum.inr.inj h)
        have hi : i = j := congrArg Prod.fst hpair
        have ho' : o = (pub, replay) := congrArg Prod.snd hpair
        subst hi ho'
        exact hs

private theorem fixedAttemptSwap_callDraw_eq_j
    (D : Finset Bytes) (blocked : Finset ↥D)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)
    (v : PublicView) (pc : PC50) (dig : State) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j j' : Fin PTOP.CallLawPivot.K) (pub pub' : PVSim.Causal.Publication)
    (replay replay' : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)))
    (h' : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id
      (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        D blocked cover j H tape).2 = .inr (some (j', pub', replay'))) :
    j' = j := by
  have hshape := fixedAttemptSwap_shape pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v pc dig id tape j H
  unfold callDraw at h h'
  cases ho : callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape with
  | none => rw [ho] at h; simp [modelOutput31] at h
  | some p =>
    obtain ⟨i, out⟩ := p
    rw [ho] at h hshape
    cases out with
    | inl tag => simp [modelOutput31] at h
    | inr opt =>
      cases opt with
      | none => simp [modelOutput31] at h
      | some pr =>
        simp only [modelOutput31] at h
        have hi : i = j := congrArg Prod.fst (Option.some.inj (Sum.inr.inj h))
        subst hi
        cases ho2 : callOutcome pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 v pc dig id
            (fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
              D blocked cover i H tape).2 with
        | none => rw [ho2] at h'; simp [modelOutput31] at h'
        | some p2 =>
          obtain ⟨i2, out2⟩ := p2
          rw [ho2] at h' hshape
          cases out2 with
          | inl tag => simp [modelOutput31] at h'
          | inr opt2 =>
            cases opt2 with
            | none => simp [modelOutput31] at h'
            | some pr2 =>
              simp only [modelOutput31] at h'
              have hi2 : i2 = j' := congrArg Prod.fst (Option.some.inj (Sum.inr.inj h'))
              subst hi2
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hshape
              exact hshape.1.symm

/-- Core post-swap to pre-swap hit reduction. -/
theorem selectedTapeSwap_hit_implies_bad
    (D : Finset Bytes) (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)
    (outside : Bytes → State) (cr : CleanRec)
    (x : AspisRR.Public) (ss_k : WalletStore) (s_k : OracleState Bytes State) (dig_k : State)
    (hinfo : cr.callKInfo = some (x, ss_k, s_k, dig_k))
    (hpatch : ∀ e ∈ s_k.patches, e.1 ∈ cr.patched)
    (hx_read : x.pubBytes ∈ cr.reads)
    (pc : PC50) (H : ↥D → State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (hdig : dig_k = effective s_k.patches (extendTable D outside H) x.pubBytes)
    (j_sel : Fin PTOP.CallLawPivot.K) (pub' : PVSim.Causal.Publication) (replay' : List (Bytes × State))
    (hdraw' : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k) pc dig_k id
      (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 D (blockedOf D cr) cover
        (adapterView variant (fun x _ => ready x) x ss_k) pc
        (fun H' => effective s_k.patches (extendTable D outside H') x.pubBytes) (H, tape)).2 =
      .inr (some (j_sel, pub', replay')))
    (hhit' : ∃ q ∈ forbiddenList cr,
      (∃ a, (q, a) ∈ (evalProgram (effective s_k.patches (extendTable D outside
        (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 D (blockedOf D cr) cover
          (adapterView variant (fun x _ => ready x) x ss_k) pc
          (fun H' => effective s_k.patches (extendTable D outside H') x.pubBytes) (H, tape)).1))
        (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x)
          x ss_k pc
          (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 D (blockedOf D cr) cover
            (adapterView variant (fun x _ => ready x) x ss_k) pc
            (fun H' => effective s_k.patches (extendTable D outside H') x.pubBytes) (H, tape)).2
          dig_k)).1.2) ∨
      q ∈ progQueryList (effective s_k.patches (extendTable D outside
        (selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 D (blockedOf D cr) cover
          (adapterView variant (fun x _ => ready x) x ss_k) pc
          (fun H' => effective s_k.patches (extendTable D outside H') x.pubBytes) (H, tape)).1))
        (readTasks (treeTasks pub')
          (finiteReader (publicTRPositions (decodePublic40 (publicTCReader
            ((selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 D (blockedOf D cr) cover
              (adapterView variant (fun x _ => ready x) x ss_k) pc
              (fun H' => effective s_k.patches (extendTable D outside H') x.pubBytes) (H, tape)).2 j_sel).tc)).queries)
            ((selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 D (blockedOf D cr) cover
              (adapterView variant (fun x _ => ready x) x ss_k) pc
              (fun H' => effective s_k.patches (extendTable D outside H') x.pubBytes) (H, tape)).2 j_sel).tr))) :
    (∃ j : Fin PTOP.CallLawPivot.K,
      let tc := publicTCReader (tape j).tc
      let qs := (decodePublic40 tc).queries
      let old := finiteReader (publicTRPositions qs) (tape j).tr
      let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
        (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint (tape j).tc (tape j).fields)
      ¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup) ∨
    (∃ j pub replay,
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k)
        pc dig_k id tape = .inr (some (j, pub, replay)) ∧
      let tc := publicTCReader (tape j).tc
      let old := finiteReader (publicTRPositions (decodePublic40 tc).queries) (tape j).tr
      ∃ a ∈ (transcriptLogX x pub tc ++
             headReadsX x (variant x) dig_k (publicCoins pc j.val).1 old ++
             topPatches old).map Prod.fst ++
            (treeTasks pub).map (fun t => t.address old),
        a ∈ forbiddenList cr) := by
  let v := adapterView variant (fun x _ => ready x) x ss_k
  let blocked := blockedOf D cr
  let let_m := selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D blocked cover v pc
    (fun H' => effective s_k.patches (extendTable D outside H') x.pubBytes) (H, tape)
  cases hsel : selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig_k tape with
  | none =>
    have hm_id : let_m = (H, tape) := by
      dsimp only [let_m, selectedTapeSwap, choiceTapeSwap]
      rw [← hdig, hsel]
      rfl
    change callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig_k id let_m.2 = .inr (some (j_sel, pub', replay')) at hdraw'
    rw [hm_id] at hdraw'
    exact (callDraw_not_pub_of_selectedIndex_none pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig_k tape hsel j_sel pub' replay' hdraw').elim
  | some j =>
    obtain ⟨pub, replay, hObs⟩ := callDraw_of_selectedIndex_some pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig_k tape j hsel
    have hm_eq : let_m = fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        D blocked cover j H tape := by
      dsimp only [let_m, selectedTapeSwap, choiceTapeSwap]
      rw [← hdig, hsel]
      rfl
    have hj_eq : j_sel = j := by
      change callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig_k id let_m.2 = .inr (some (j_sel, pub', replay')) at hdraw'
      rw [hm_eq] at hdraw'
      exact fixedAttemptSwap_callDraw_eq_j pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 D blocked cover v pc dig_k H tape j j_sel pub pub' replay replay' hObs hdraw'
    subst j_sel
    let tc := publicTCReader (tape j).tc
    let qs := (decodePublic40 tc).queries
    let C := publicTRPositions qs
    let old := finiteReader C (tape j).tr
    let full := seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint (tape j).tc (tape j).fields
    have hAtt := attemptDraw_of_callDraw_w pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig_k tape j pub replay hObs
    have hpub : pub = pubOf50 g (canonicalRep22 base words tower) ext qs old full := by
      have hAtt' := hAtt
      unfold attemptDraw at hAtt'
      obtain ⟨y, hys, hy⟩ := render_published_sampled _ _ _ _ _ _ _ (pub, replay) hAtt'
      have hyEq := attemptSample_fields pivot g base words layout tower ext terminal queryPoint foldPoint (tape j) y hys
      rw [hyEq] at hy
      have hp := congrArg Prod.fst hy
      dsimp only [publicPublication, publicPublish, id] at hp
      exact hp
    by_cases hDistinct : ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup
    · by_cases hFresh : ∀ a ∈ treeTasks pub, a.address old ∉ blocked.image Subtype.val
      · -- Both `distinct` and `fresh` hold! Rewrite post-swap patch and queries to pre-swap!
        right
        refine ⟨j, pub, replay, hObs, ?_⟩
        dsimp only [let_m] at hm_eq
        rw [hm_eq] at hdraw' hhit'
        let m := fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint D blocked cover j H tape
        have hAttV := attemptDraw_of_callDraw_w pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig_k m.2 j pub' replay' hdraw'
        have hMj : m.2 j = (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
            D blocked cover H (tape j)).2 := by
          simp only [m, fixedAttemptSwap, ManySpend.RplTape.liftOne, replaceSeed_at]
        have hM1 : m.1 = (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
            D blocked cover H (tape j)).1 := by
          simp only [m, fixedAttemptSwap, ManySpend.RplTape.liftOne]
        have htcV : (m.2 j).tc = (tape j).tc := by
          rw [hMj]; exact attemptSwap_tc _ _ _ _ _ _ _ _ _ _ D blocked cover H (tape j)
        let t0 : FiniteTable D C := Sum.elim H (tape j).tr
        let tSwap : FiniteTable D C := attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint
          D blocked cover (tape j).tc (tape j).joint (tape j).fields t0
        have hM1_eq : m.1 = oraclePart tSwap := by rw [hM1]; rfl
        have hTrV : finiteReader (publicTRPositions (decodePublic40 (publicTCReader (m.2 j).tc)).queries) (m.2 j).tr =
            finiteReader C (seedPart tSwap) := by rw [hMj]; rfl
        have hpub' : pub' = pubOf50 g (canonicalRep22 base words tower) ext qs
            (finiteReader C (seedPart tSwap)) full := by
          have hAttV' := hAttV
          unfold attemptDraw at hAttV'
          obtain ⟨y', hys', hy'⟩ := render_published_sampled _ _ _ _ _ _ _ (pub', replay') hAttV'
          have hyEq' := attemptSample_fields pivot g base words layout tower ext terminal queryPoint foldPoint (m.2 j) y' hys'
          rw [hyEq'] at hy'
          have hp' := congrArg Prod.fst hy'
          dsimp only [publicPublication, publicPublish, id] at hp'
          rw [hp', hMj]; rfl
        have hqsBnd : ∀ k, qs.getD k 0 < 2^18 := fun k => decoded_query_bounds tc k
        have hBnd0 : OpeningPositionsBounded (pubOf50 g (canonicalRep22 base words tower) ext qs old full) :=
          pubOf_positions_bounded g base words tower ext qs old full (fun i0 : Fin 22 => hqsBnd i0.val)
        have hBnd : OpeningPositionsBounded pub := hpub ▸ hBnd0
        have hCoh : TargetCoherent (treeTasks pub) :=
          treeTasks_targetCoherent pub hBnd
            (hpub ▸ sampled_pub_leaves_coherent pivot g base words tower ext terminal queryPoint foldPoint
              tc old (tape j).fields)
        have hOrd : Triangular Task.target taskAddress (treeTasks pub) := treeTasks_triangular pub hBnd
        have hCov0 : taskAddressCarrier C (treeTasks (pubOf50 g (canonicalRep22 base words tower) ext qs old full)).dedup ⊆ D :=
          (generatedAddressCarrier_cover g (canonicalRep22 base words tower) ext qs full (seedPart t0)).trans
            ((attemptAddressCarrier_cover pivot g base words tower ext terminal queryPoint foldPoint
              (tape j).tc (tape j).fields).trans cover)
        have hTasksEq : treeTasks pub' = treeTasks pub := by
          rw [hpub', hpub]
          exact generatedSwap_keeps_tasks g (canonicalRep22 base words tower) ext qs full D blocked t0 hCov0 hBnd0
        have hTargets : ∀ a ∈ treeTasks pub, a.target ∈ C := by
          intro a ha
          rw [hpub] at ha
          exact generated_targets g (canonicalRep22 base words tower) ext qs old full a (List.mem_dedup.mpr ha)
        have hCovTasks : ∀ a ∈ treeTasks pub, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D := by
          intro a ha tr
          have hmem : taskAddress a (finiteSeed C tr) ∈ taskAddressCarrier C (treeTasks pub).dedup :=
            taskAddressCarrier_cover C (treeTasks pub).dedup a (List.mem_dedup.mpr ha) tr
          rw [hpub] at hmem
          exact hCov0 hmem
        have hTswapEq : tSwap = finiteTaskSwap D C blocked (treeTasks pub).dedup
            (fun a ha => hTargets a (List.mem_dedup.mp ha))
            (fun a ha => hCovTasks a (List.mem_dedup.mp ha)) t0 := by
          have hcongr : ∀ {ts1 ts2 : List Task} (_ : ts1 = ts2)
              (tg1 : ∀ a ∈ ts1, a.target ∈ C) (cov1 : ∀ a ∈ ts1, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
              (tg2 : ∀ a ∈ ts2, a.target ∈ C) (cov2 : ∀ a ∈ ts2, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D),
              finiteTaskSwap D C blocked ts1 tg1 cov1 t0 = finiteTaskSwap D C blocked ts2 tg2 cov2 t0 := by
            intro ts1 ts2 heq _ _ _ _; subst heq; rfl
          unfold tSwap attemptTableMove adaptiveGeneratedSwap generatedSwap
          exact hcongr (congrArg (fun p => (treeTasks p).dedup) hpub.symm) _ _ _ _
        have hPatchCov : ∀ q : ↥D, ∀ b owner, (q.val, b, owner) ∈ s_k.patches → q ∈ blocked := by
          intro q b owner hmem
          simp only [blocked, blockedOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr (Or.inl (hpatch (q.val, b, owner) hmem))
        have hReadback : evalProgram (effective s_k.patches (extendTable D outside m.1))
            (readTasks (treeTasks pub') (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (m.2 j).tc)).queries) (m.2 j).tr)) =
            old := by
          rw [hTasksEq, hTrV, hM1_eq, hTswapEq]
          exact finiteTaskSwap_readTasks_effective D C blocked (treeTasks pub) hTargets hCovTasks
            outside s_k hPatchCov t0 hOrd hCoh hDistinct hFresh
        have hQueries : progQueryList (effective s_k.patches (extendTable D outside m.1))
            (readTasks (treeTasks pub') (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (m.2 j).tc)).queries) (m.2 j).tr)) =
            (treeTasks pub).map (fun a => a.address old) := by
          rw [hTasksEq, hTrV, hM1_eq, hTswapEq]
          exact finiteTaskSwap_progQueryList_effective D C blocked (treeTasks pub) hTargets hCovTasks
            outside s_k hPatchCov t0 hOrd hCoh hDistinct hFresh
        have hPubRest : replacePublication old pub' = pub := by
          rw [hpub', hpub]
          apply replacePublication_pubOf g (canonicalRep22 base words tower) ext qs old
          · intro u0
            exact generatedSwap_keeps_root g (canonicalRep22 base words tower) ext qs old full D blocked hCov0 hBnd0 t0 u0
          · intro i0
            refine ⟨?_, ?_, ?_⟩
            · exact generatedSwap_keeps_salt g (canonicalRep22 base words tower) ext qs old full D blocked
                hCov0 hBnd0 t0 0 (qs.getD i0.val 0) (hqsBnd i0.val)
            · exact generatedSwap_keeps_salt g (canonicalRep22 base words tower) ext qs old full D blocked
                hCov0 hBnd0 t0 1 (qs.getD i0.val 0) (hqsBnd i0.val)
            · exact generatedSwap_keeps_salt g (canonicalRep22 base words tower) ext qs old full D blocked
                hCov0 hBnd0 t0 2 (qs.getD i0.val 0 / 4) (lt_of_le_of_lt (Nat.div_le_self _ _) (hqsBnd i0.val))
        have hAdap := adapterProgram_readback pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x) x ss_k pc m.2 dig_k
          j pub' pub replay' (effective s_k.patches (extendTable D outside m.1)) old hdraw' hReadback hPubRest
        rw [htcV] at hAdap
        rcases hhit' with ⟨q, hq_forb, ⟨a, ha⟩ | hq_tr⟩
        · rw [hAdap] at ha
          exact ⟨q, List.mem_append_left _ (List.mem_map.mpr ⟨(q, a), ha, rfl⟩), hq_forb⟩
        · rw [hQueries] at hq_tr
          exact ⟨q, List.mem_append_right _ hq_tr, hq_forb⟩
      · -- `¬ hFresh`: some `treeTasks pub` address lies in `blocked.image Subtype.val ⊆ forbiddenList cr`!
        right
        push_neg at hFresh
        rcases hFresh with ⟨a, ha, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨q, hqb, hqeq⟩
        simp only [blocked, blockedOf, Finset.mem_filter, Finset.mem_univ, true_and, hinfo] at hqb
        have hqforb : q.val ∈ forbiddenList cr := by
          rcases hqb with h1 | h2 | ⟨b, owner, h3⟩
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ h2
          · exact List.mem_append_right _ (hpatch (q.val, b, owner) h3)
        rw [hqeq] at hqforb
        exact ⟨j, pub, replay, hObs, a.address old,
          List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩), hqforb⟩
    · -- `¬ hDistinct`
      left
      refine ⟨j, ?_⟩
      rw [hpub] at hDistinct
      exact hDistinct

end SwapHit
end ManySpend.RplHiddenW
end

#print axioms ManySpend.RplHiddenW.finiteTaskSwap_progQueryList_effective
#print axioms ManySpend.RplHiddenW.selectedTapeSwap_hit_implies_bad
