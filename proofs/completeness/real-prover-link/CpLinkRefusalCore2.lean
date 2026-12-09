import PlatformWord
import CpLinkRefusalCore

/-!
# Generic Model Refusal Link — Part 2 (`CpLinkRefusalCore2`)

Split from `CpLinkRefusalCore` to stay comfortably below the `-M7000` heap cap.
Proves `attemptCode21_refused_iff_generic` and `published_requires_circle_some`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

noncomputable section
namespace CpLink

open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.PreludeJoin
open PVSim.Semantic PVSim.Causal PVSim.SourceGuard
open ManySpend.Quick
open AspisG33.Generic AspisG34.Pin3
open FieldInstance54

attribute [local instance high] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.openingCode
  PVSim.Causal.circleMap4 PVSim.Causal.circleTry4 CpLink.circleSample4OfQ
  ManySpend.Quick.realModelGuard4 ManySpend.Quick.realModelTraceGuard
  ManySpend.Quick.realModelNonDegenerateCheck PVSim.Causal.treeCode

private theorem attemptCode21_success_iff {C D : Type} (s : CallInputs21 C D)
    (badPole : QM31 → Finset QM31)
    (hearly : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false ↔
        ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
        ¬ PTOP.GuardModel.early16 (realIssued (toRealPublicChallenges7 x)) ∨
        ¬ PTOP.GuardModel.earlySearch (realIssued (toRealPublicChallenges7 x)))
    (htg : s.traceGuard = realModelTraceGuard)
    (hg4 : s.guard4 = realModelGuard4)
    (hpc : s.publicCheck = realModelNonDegenerateCheck)
    (out : AttemptOutcome21) (sem : Semantic.Success) (q2 : Result6) (x : AttemptChallenge)
    (hnt : ¬ ∃ wt, out = .terminal wt)
    (hnot_pole : x.chi ∉ badPole x.lam)
    (hspec4 :
      (∀ r', q2.priorResult.cut = .sumcheck (.extraMask r') →
        ∃ sc, q2.priorResult.sumcheck = some sc ∧ r' = 9 ∧ sc.cursor.alpha.length = 10 ∧
          s.arith4.extraMaskOk sc.cursor.alpha = false) ∧
      (q2.priorResult.cut = .equalCirclePoints →
        ∃ sc circ, q2.priorResult.sumcheck = some sc ∧ q2.priorResult.circle = some circ ∧
          sc.cursor.alpha.length = 10 ∧ s.arith4.extraMaskOk sc.cursor.alpha = true ∧
          circ.z0 = circ.z1 ∧
          circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
          circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD zero)) ∧
      (q2.priorResult.cut = .success →
        ∃ sc circ, q2.priorResult.sumcheck = some sc ∧ q2.priorResult.circle = some circ ∧
          sc.cursor.alpha.length = 10 ∧ s.arith4.extraMaskOk sc.cursor.alpha = true ∧
          circ.z0 ≠ circ.z1 ∧
          circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
          circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD zero)))
    (hqr_acc : ∀ op qr, q2.opening = some op → op.cut = .success → op.queries = some qr →
      ∃ ps stq, qr.outcome = .accepted ps stq)
    (hx_alpha : ∀ sc, q2.priorResult.sumcheck = some sc →
      ∀ i : Fin 10, realRep.symm (x.alpha i) = sc.cursor.alpha.getD i.val Semantic.zero)
    (hx_circ : ∀ circ, q2.priorResult.circle = some circ →
      realRep.symm x.t0 = Semantic.sample (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
      realRep.symm x.t1 = Semantic.sample (((circ.rows[1]?).map Row4.squeezed).getD zero))
    (hx_open : ∀ op bg bk ba0 ba1 qr ps stq, q2.opening = some op →
      op.first[0]? = some bg → op.first[1]? = some bk → op.first[2]? = some ba0 →
      op.second = some ba1 → op.queries = some qr → qr.outcome = .accepted ps stq →
      x.gamma = PTOP.Satisfier.ext (gammaSample5 bg.squeezed) ∧
      x.kappa = PTOP.Satisfier.ext (ordinarySample5 bk.squeezed) ∧
      x.alpha0 = PTOP.Satisfier.ext (ordinarySample5 ba0.squeezed) ∧
      x.alpha1 = PTOP.Satisfier.ext (ordinarySample5 ba1.squeezed) ∧
      x.queries = queriesEmbOfList ps)
    (hout' : out =
      match q2.priorResult.cut with
      | .prefix => .terminal .helperPublic
      | .sumcheck (.boundary r') => .terminal (.boundary ⟨r' % 10, Nat.mod_lt _ (by omega)⟩)
      | .sumcheck .terminal => .terminal .terminal
      | .sumcheck (.extraMask _) => .refused .extraMask9
      | .equalCirclePoints => .refused .equalCirclePoints
      | .success => match q2.opening with
        | none => .terminal .helperPublic
        | some op => match op.cut with
          | .variant => .terminal .helperPublic
          | .weightsAllocation => .terminal .weightsAllocation
          | .evaluationAllocation => .terminal .evaluationAllocation
          | .queryExhausted => .refused .queryExhausted
          | .success => match q2.priorResult.sumcheck, q2.priorResult.circle with
            | some sc, some circ => match challenges7 sem sc circ op with
              | none => .terminal .helperPublic
              | some ch => postQuery21 s ch (assemble8 q2 op ch.queries)
            | _, _ => .terminal .helperPublic) :
    (∃ why, out = .refused why) ↔
      out = .refused .maskExhausted ∨
      out = .refused .dExhausted ∨
      out = .refused .queryExhausted ∨
      RefusedReal badPole x := by
  cases hcut4 : q2.priorResult.cut with
  | «prefix» => rw [hcut4] at hout'; exact absurd ⟨.helperPublic, hout'⟩ hnt
  | sumcheck why =>
      rw [hcut4] at hout'
      cases why with
      | boundary r' => exact absurd ⟨.boundary ⟨r' % 10, Nat.mod_lt _ (by omega)⟩, hout'⟩ hnt
      | terminal => exact absurd ⟨.terminal, hout'⟩ hnt
      | extraMask r' =>
          obtain ⟨sc, hsc_some, _, hsc_len, hsc_em⟩ := hspec4.1 r' hcut4
          have halpha_eq : List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i)) =
              sc.cursor.alpha := by
            simp_rw [hx_alpha sc hsc_some]
            exact list_ofFn_getD_eq 10 sc.cursor.alpha Semantic.zero hsc_len
          have hdisj := (hearly x).mp (by rw [halpha_eq]; exact hsc_em)
          constructor
          · intro _
            rcases hdisj with he | h16 | h3
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl he)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3)))))))
          · intro _; exact ⟨.extraMask9, hout'⟩
  | equalCirclePoints =>
      rw [hcut4] at hout'
      obtain ⟨sc, circ, _, hcirc_some, _, _, hz_eq, hz0, hz1⟩ := hspec4.2.1 hcut4
      obtain ⟨ht0, ht1⟩ := hx_circ circ hcirc_some
      have hrc_eq : realCircleOf false x.t0 = realCircleOf true x.t1 := by
        rw [realCircleOf_eq_iff_circleSample4OfQ, ht0, ht1,
            ← circleSample4_eq_ofQ, ← circleSample4_eq_ofQ, ← hz0, ← hz1]
        exact hz_eq
      exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hrc_eq)))),
        fun _ => ⟨.equalCirclePoints, hout'⟩⟩
  | success =>
      rw [hcut4] at hout'; dsimp only at hout'
      obtain ⟨sc, circ, hsc_some, hcirc_some, hsc_len, hsc_ok, hz_ne, hz0, hz1⟩ := hspec4.2.2 hcut4
      cases hop : q2.opening with
      | none => rw [hop] at hout'; exact absurd ⟨.helperPublic, hout'⟩ hnt
      | some op =>
          rw [hop] at hout'; dsimp only at hout'
          cases hcut6 : op.cut with
          | variant => rw [hcut6] at hout'; exact absurd ⟨.helperPublic, hout'⟩ hnt
          | weightsAllocation => rw [hcut6] at hout'; exact absurd ⟨.weightsAllocation, hout'⟩ hnt
          | evaluationAllocation => rw [hcut6] at hout'; exact absurd ⟨.evaluationAllocation, hout'⟩ hnt
          | queryExhausted =>
              rw [hcut6] at hout'
              exact ⟨fun _ => Or.inr (Or.inr (Or.inl hout')), fun _ => ⟨.queryExhausted, hout'⟩⟩
          | success =>
              rw [hcut6, hsc_some, hcirc_some] at hout'; dsimp only at hout'
              cases hch7 : challenges7 sem sc circ op with
              | none => rw [hch7] at hout'; exact absurd ⟨.helperPublic, hout'⟩ hnt
              | some ch =>
                  rw [hch7] at hout'; dsimp only at hout'
                  unfold challenges7 at hch7
                  cases hg0 : op.first[0]? with
                  | none => simp [hg0] at hch7
                  | some bg =>
                  cases hk0 : op.first[1]? with
                  | none => simp [hg0, hk0] at hch7
                  | some bk =>
                  cases ha0 : op.first[2]? with
                  | none => simp [hg0, hk0, ha0] at hch7
                  | some ba0 =>
                  cases ha1 : op.second with
                  | none => simp [hg0, hk0, ha0, ha1] at hch7
                  | some ba1 =>
                  cases hqr : op.queries with
                  | none => simp [hg0, hk0, ha0, ha1, hqr] at hch7
                  | some qr =>
                  cases hrho : op.rho with
                  | none => simp [hg0, hk0, ha0, ha1, hqr, hrho] at hch7
                  | some brho =>
                  simp only [hg0, hk0, ha0, ha1, hqr, hrho] at hch7
                  injection hch7 with hch7
                  obtain ⟨ps, stq, hqro⟩ := hqr_acc op qr hop hcut6 hqr
                  obtain ⟨ht0, ht1⟩ := hx_circ circ hcirc_some
                  obtain ⟨hxg, hxk, hxa0, hxa1, hxq⟩ :=
                    hx_open op bg bk ba0 ba1 qr ps stq hop hg0 hk0 ha0 ha1 hqr hqro
                  have halpha_eq : ch.alpha = (toRealPublicChallenges7 x).alpha := by
                    rw [← hch7]
                    change sc.cursor.alpha = List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))
                    symm
                    simp_rw [hx_alpha sc hsc_some]
                    exact list_ofFn_getD_eq 10 sc.cursor.alpha Semantic.zero hsc_len
                  have hz0_eq : ch.z0 = (toRealPublicChallenges7 x).z0 := by
                    rw [← hch7]
                    change circ.z0 = circleSample4OfQ false (realRep.symm x.t0)
                    rw [ht0, ← circleSample4_eq_ofQ]; exact hz0
                  have hz1_eq : ch.z1 = (toRealPublicChallenges7 x).z1 := by
                    rw [← hch7]
                    change circ.z1 = circleSample4OfQ true (realRep.symm x.t1)
                    rw [ht1, ← circleSample4_eq_ofQ]; exact hz1
                  have hgam_eq : ch.gamma = (toRealPublicChallenges7 x).gamma := by
                    rw [← hch7]
                    change gammaSample5 bg.squeezed = PTOP.Satisfier.ext.symm x.gamma
                    rw [hxg]; exact (PTOP.Satisfier.ext.symm_apply_apply _).symm
                  have hkap_eq : ch.kappa = (toRealPublicChallenges7 x).kappa := by
                    rw [← hch7]
                    change ordinarySample5 bk.squeezed = PTOP.Satisfier.ext.symm x.kappa
                    rw [hxk]; exact (PTOP.Satisfier.ext.symm_apply_apply _).symm
                  have ha0_eq : ch.alpha0 = (toRealPublicChallenges7 x).alpha0 := by
                    rw [← hch7]
                    change ordinarySample5 ba0.squeezed = PTOP.Satisfier.ext.symm x.alpha0
                    rw [hxa0]; exact (PTOP.Satisfier.ext.symm_apply_apply _).symm
                  have ha1_eq : ch.alpha1 = (toRealPublicChallenges7 x).alpha1 := by
                    rw [← hch7]
                    change ordinarySample5 ba1.squeezed = PTOP.Satisfier.ext.symm x.alpha1
                    rw [hxa1]; exact (PTOP.Satisfier.ext.symm_apply_apply _).symm
                  have hqs_eq : ch.queries = (toRealPublicChallenges7 x).queries := by
                    rw [← hch7]
                    change qr.outcome.positions = List.ofFn (fun i : Fin 22 => (x.queries i).val)
                    rw [hxq, hqro, list_ofFn_queriesEmbOfList ps (queryReceipt5_accepted_spec qr ps stq hqro)]
                    rfl
                  have hguards := realModelGuards_irrel_later_rho ch (toRealPublicChallenges7 x)
                    halpha_eq hz0_eq hz1_eq hgam_eq hkap_eq ha0_eq ha1_eq hqs_eq
                  have hnot_early :
                      ExtraFullRank (x.alpha 8) (x.alpha 9) ∧
                      PTOP.GuardModel.early16 (realIssued (toRealPublicChallenges7 x)) ∧
                      PTOP.GuardModel.earlySearch (realIssued (toRealPublicChallenges7 x)) := by
                    have hem_true : s.arith4.extraMaskOk
                        (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = true := by
                      change s.arith4.extraMaskOk (toRealPublicChallenges7 x).alpha = true
                      rw [← halpha_eq, ← hch7]
                      exact hsc_ok
                    have hnf : ¬ (s.arith4.extraMaskOk
                        (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false) := by
                      rw [hem_true]; decide
                    rw [hearly x] at hnf
                    refine ⟨by_contra fun h => hnf (Or.inl h),
                            by_contra fun h => hnf (Or.inr (Or.inl h)),
                            by_contra fun h => hnf (Or.inr (Or.inr h))⟩
                  have hnot_circ : realCircleOf false x.t0 ≠ realCircleOf true x.t1 := by
                    intro heq
                    have hcs := (realCircleOf_eq_iff_circleSample4OfQ x.t0 x.t1).mp heq
                    have hcs' : (toRealPublicChallenges7 x).z0 = (toRealPublicChallenges7 x).z1 := hcs
                    rw [← hz0_eq, ← hz1_eq, ← hch7] at hcs'
                    exact hz_ne hcs'
                  exact postQuery21_refused_iff s badPole htg hg4 hpc out ch
                    (assemble8 q2 op ch.queries) x hout' hnot_pole hnot_circ hnot_early hguards

private theorem finishAttempt21_rejected {C D : Type} (s : CallInputs21 C D)
    (d : AttemptData) (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (p : PVSim.Prelude.Result) (why : PVSim.Prelude.Rejection)
    (hpr : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = (p, none))
    (hp : p.outcome = .Rejected why) :
    (finishAttempt21 s d pad rs o).outcome = preludeFailure21 why := by
  unfold finishAttempt21
  dsimp only
  rw [hpr]
  dsimp only
  rw [hp]

private theorem finishAttempt21_stopped {C D : Type} (s : CallInputs21 C D)
    (d : AttemptData) (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (p : PVSim.Prelude.Result) (ready : Ready) (v : Semantic.Run) (why : Semantic.Stop)
    (hpr : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = (p, some v))
    (hp : p.outcome = .Accepted ready)
    (hv : v.outcome = .stopped why) :
    (finishAttempt21 s d pad rs o).outcome = semanticFailure21 why := by
  unfold finishAttempt21
  dsimp only
  rw [hpr]
  dsimp only
  rw [hp]
  dsimp only
  rw [hv]

private theorem finishAttempt21_success {C D : Type} (s : CallInputs21 C D)
    (d : AttemptData) (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (p : PVSim.Prelude.Result) (ready : Ready) (v : Semantic.Run) (sem : Semantic.Success)
    (hpr : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = (p, some v))
    (hp : p.outcome = .Accepted ready)
    (hv : v.outcome = .success sem) :
    (finishAttempt21 s d pad rs o).outcome =
      match o.priorResult.cut with
      | .prefix => .terminal .helperPublic
      | .sumcheck (.boundary r') => .terminal (.boundary ⟨r' % 10, Nat.mod_lt _ (by omega)⟩)
      | .sumcheck .terminal => .terminal .terminal
      | .sumcheck (.extraMask _) => .refused .extraMask9
      | .equalCirclePoints => .refused .equalCirclePoints
      | .success => match o.opening with
        | none => .terminal .helperPublic
        | some op => match op.cut with
          | .variant => .terminal .helperPublic
          | .weightsAllocation => .terminal .weightsAllocation
          | .evaluationAllocation => .terminal .evaluationAllocation
          | .queryExhausted => .refused .queryExhausted
          | .success => match o.priorResult.sumcheck, o.priorResult.circle with
            | some sc, some circ => match challenges7 sem sc circ op with
              | none => .terminal .helperPublic
              | some ch => postQuery21 s ch (assemble8 o op ch.queries)
            | _, _ => .terminal .helperPublic := by
  unfold finishAttempt21
  dsimp only
  rw [hpr]
  dsimp only
  rw [hp]
  dsimp only
  rw [hv]
  rfl

private theorem attemptCode21_accepted_iff {C D : Type} (s : CallInputs21 C D)
    (badPole : QM31 → Finset QM31)
    (hhelp_pole : ∀ l ch, s.helper l ch = .error .activePole → realRep ch ∈ badPole (realRep l))
    (hhelp_ok : ∀ l ch raw, s.helper l ch = .ok raw → realRep ch ∉ badPole (realRep l))
    (hearly : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false ↔
        ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
        ¬ PTOP.GuardModel.early16 (realIssued (toRealPublicChallenges7 x)) ∨
        ¬ PTOP.GuardModel.earlySearch (realIssued (toRealPublicChallenges7 x)))
    (htg : s.traceGuard = realModelTraceGuard)
    (hg4 : s.guard4 = realModelGuard4)
    (hpc : s.publicCheck = realModelNonDegenerateCheck)
    (_H : Hash) (d : AttemptData) (pad : Semantic.Padding) (rs : List (Bytes × State))
    (out : AttemptOutcome21) (q2 : Result6) (x : AttemptChallenge)
    (pe : PVSim.Prelude.Result × Option Semantic.Run)
    (p : PVSim.Prelude.Result) (ready : Ready) (z0v z1v : Q) (v : Semantic.Run)
    (hnt : ¬ ∃ wt, out = .terminal wt)
    (hout : out = (finishAttempt21 s d pad rs q2).outcome)
    (hpr : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = pe)
    (hpe : pe = (p, some v))
    (hp : p.outcome = .Accepted ready)
    (hv_spec :
      (∀ pw, v.outcome ≠ .stopped (.prelude pw)) ∧
      (v.outcome = .stopped (.helper .activePole) → s.helper z0v z1v = .error .activePole) ∧
      (∀ sem, v.outcome = .success sem →
        sem.lambda = z0v ∧ sem.chi = z1v ∧ ∃ raw, s.helper z0v z1v = .ok raw))
    (hx_lam : x.lam = realRep z0v)
    (hx_chi : x.chi = realRep z1v)
    (hspec4_fn : ∀ sem, v.outcome = .success sem →
      (∀ r', q2.priorResult.cut = .sumcheck (.extraMask r') →
        ∃ sc, q2.priorResult.sumcheck = some sc ∧ r' = 9 ∧ sc.cursor.alpha.length = 10 ∧
          s.arith4.extraMaskOk sc.cursor.alpha = false) ∧
      (q2.priorResult.cut = .equalCirclePoints →
        ∃ sc circ, q2.priorResult.sumcheck = some sc ∧ q2.priorResult.circle = some circ ∧
          sc.cursor.alpha.length = 10 ∧ s.arith4.extraMaskOk sc.cursor.alpha = true ∧
          circ.z0 = circ.z1 ∧
          circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
          circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD zero)) ∧
      (q2.priorResult.cut = .success →
        ∃ sc circ, q2.priorResult.sumcheck = some sc ∧ q2.priorResult.circle = some circ ∧
          sc.cursor.alpha.length = 10 ∧ s.arith4.extraMaskOk sc.cursor.alpha = true ∧
          circ.z0 ≠ circ.z1 ∧
          circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
          circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD zero)))
    (hqr_acc : ∀ op qr, q2.opening = some op → op.cut = .success → op.queries = some qr →
      ∃ ps stq, qr.outcome = .accepted ps stq)
    (hx_alpha : ∀ sc, q2.priorResult.sumcheck = some sc →
      ∀ i : Fin 10, realRep.symm (x.alpha i) = sc.cursor.alpha.getD i.val Semantic.zero)
    (hx_circ : ∀ circ, q2.priorResult.circle = some circ →
      realRep.symm x.t0 = Semantic.sample (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
      realRep.symm x.t1 = Semantic.sample (((circ.rows[1]?).map Row4.squeezed).getD zero))
    (hx_open : ∀ op bg bk ba0 ba1 qr ps stq, q2.opening = some op →
      op.first[0]? = some bg → op.first[1]? = some bk → op.first[2]? = some ba0 →
      op.second = some ba1 → op.queries = some qr → qr.outcome = .accepted ps stq →
      x.gamma = PTOP.Satisfier.ext (gammaSample5 bg.squeezed) ∧
      x.kappa = PTOP.Satisfier.ext (ordinarySample5 bk.squeezed) ∧
      x.alpha0 = PTOP.Satisfier.ext (ordinarySample5 ba0.squeezed) ∧
      x.alpha1 = PTOP.Satisfier.ext (ordinarySample5 ba1.squeezed) ∧
      x.queries = queriesEmbOfList ps) :
    (∃ why, out = .refused why) ↔
      out = .refused .maskExhausted ∨
      out = .refused .dExhausted ∨
      out = .refused .queryExhausted ∨
      RefusedReal badPole x := by
  cases hv : v.outcome with
  | stopped why =>
      have hout' : out = semanticFailure21 why :=
        hout.trans (finishAttempt21_stopped s d pad rs q2 p ready v why (hpr.trans hpe) hp hv)
      cases why with
      | prelude pw => exact absurd hv (hv_spec.1 pw)
      | helper hwhy =>
          cases hwhy with
          | activePole =>
              have hh := hhelp_pole _ _ (hv_spec.2.1 hv)
              have hmem : x.chi ∈ badPole x.lam := by
                rw [hx_lam, hx_chi]; exact hh
              exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl hmem))), fun _ => ⟨.helperPole, hout'⟩⟩
          | publicError => exact absurd ⟨.helperPublic, hout'⟩ hnt
      | padding => exact absurd ⟨.padding, hout'⟩ hnt
      | helperLength => exact absurd ⟨.helperLength, hout'⟩ hnt
      | helperSum => exact absurd ⟨.helperSum, hout'⟩ hnt
  | success sem =>
      have hout' := hout.trans
        (finishAttempt21_success s d pad rs q2 p ready v sem (hpr.trans hpe) hp hv)
      obtain ⟨_, _, raw, hok_raw⟩ := hv_spec.2.2 sem hv
      have hnot_pole : x.chi ∉ badPole x.lam := by
        rw [hx_lam, hx_chi]
        exact hhelp_ok _ _ raw hok_raw
      exact attemptCode21_success_iff s badPole hearly htg hg4 hpc
        out sem q2 x hnt hnot_pole (hspec4_fn sem hv)
        hqr_acc hx_alpha hx_circ hx_open hout'

private theorem challengeOfRunGen_alpha {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (sc : SumResult4)
    (hsc : (runResult6Gen s H store k).priorResult.sumcheck = some sc) (i : Fin 10) :
    realRep.symm ((challengeOfRunGen s H store k).alpha i) = sc.cursor.alpha.getD i.val Semantic.zero := by
  dsimp only [challengeOfRunGen]
  rw [hsc]
  exact realRep.symm_apply_apply _

private theorem challengeOfRunGen_circ {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (circ : CircleResult4)
    (hcirc : (runResult6Gen s H store k).priorResult.circle = some circ) :
    realRep.symm (challengeOfRunGen s H store k).t0 =
      Semantic.sample (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
    realRep.symm (challengeOfRunGen s H store k).t1 =
      Semantic.sample (((circ.rows[1]?).map Row4.squeezed).getD zero) := by
  constructor
  · dsimp only [challengeOfRunGen, runCircleParamsGen]
    rw [hcirc]; exact realRep.symm_apply_apply _
  · dsimp only [challengeOfRunGen, runCircleParamsGen]
    rw [hcirc]; exact realRep.symm_apply_apply _

private theorem challengeOfRunGen_open {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat)
    (op : OpeningResult6) (bg bk ba0 ba1 : Block5) (qr : QueryReceipt5)
    (ps : List Nat) (stq : State)
    (hop : (runResult6Gen s H store k).opening = some op)
    (hg0 : op.first[0]? = some bg) (hk0 : op.first[1]? = some bk)
    (ha0 : op.first[2]? = some ba0) (ha1 : op.second = some ba1)
    (hqr : op.queries = some qr) (hqro : qr.outcome = .accepted ps stq) :
    (challengeOfRunGen s H store k).gamma = PTOP.Satisfier.ext (gammaSample5 bg.squeezed) ∧
    (challengeOfRunGen s H store k).kappa = PTOP.Satisfier.ext (ordinarySample5 bk.squeezed) ∧
    (challengeOfRunGen s H store k).alpha0 = PTOP.Satisfier.ext (ordinarySample5 ba0.squeezed) ∧
    (challengeOfRunGen s H store k).alpha1 = PTOP.Satisfier.ext (ordinarySample5 ba1.squeezed) ∧
    (challengeOfRunGen s H store k).queries = queriesEmbOfList ps := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [challengeOfRunGen]; rw [hop]; dsimp only; rw [hg0]
  · dsimp only [challengeOfRunGen]; rw [hop]; dsimp only; rw [hk0]
  · dsimp only [challengeOfRunGen]; rw [hop]; dsimp only; rw [ha0]
  · dsimp only [challengeOfRunGen]; rw [hop]; dsimp only; rw [ha1]
  · dsimp only [challengeOfRunGen]; rw [hop]; dsimp only; rw [hqr]; dsimp only; rw [hqro]

private theorem afterPrefix4Gen_spec4 {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (ready : Ready) (sem : Semantic.Success) (v : Semantic.Run)
    (hr : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome = .Accepted ready)
    (hpe :
      let b := backbone21 s
      let d := attemptData7 (backbone21 s).data k store
      let p := (eval H (preludeProgram14m d s.publicInput)).2
      let pad := selectPadding14m s.fallbackPadding (padding21 s) p
      (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 = (p, some v))
    (hv : v.outcome = .success sem) :
    let q2 := runResult6Gen s H store k
    (∀ r', q2.priorResult.cut = .sumcheck (.extraMask r') →
      ∃ sc, q2.priorResult.sumcheck = some sc ∧ r' = 9 ∧ sc.cursor.alpha.length = 10 ∧
        s.arith4.extraMaskOk sc.cursor.alpha = false) ∧
    (q2.priorResult.cut = .equalCirclePoints →
      ∃ sc circ, q2.priorResult.sumcheck = some sc ∧ q2.priorResult.circle = some circ ∧
        sc.cursor.alpha.length = 10 ∧ s.arith4.extraMaskOk sc.cursor.alpha = true ∧
        circ.z0 = circ.z1 ∧
        circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
        circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD zero)) ∧
    (q2.priorResult.cut = .success →
      ∃ sc circ, q2.priorResult.sumcheck = some sc ∧ q2.priorResult.circle = some circ ∧
        sc.cursor.alpha.length = 10 ∧ s.arith4.extraMaskOk sc.cursor.alpha = true ∧
        circ.z0 ≠ circ.z1 ∧
        circ.z0 = circleSample4 false (((circ.rows[0]?).map Row4.squeezed).getD zero) ∧
        circ.z1 = circleSample4 true (((circ.rows[1]?).map Row4.squeezed).getD zero)) := by
  have hsuf := afterPrefix4Gen_eq_suffix s H store k ready sem v hr hpe hv
  dsimp only at hsuf ⊢
  let b := backbone21 s
  let d := attemptData7 (backbone21 s).data k store
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  let m : Material4 := restrictMaterial4 ⟨s.publicInput, d.variant, d.witness, ready, sem⟩
  let q3 := eval H (afterPrelude314m d s.publicInput s.history s.helper pad b.encodeC2 b.maskSum r)
  have hspec4 := suffixCode4_lift_spec s.arith4
    (b.arith4.columns (restrictMaterial4 m)) m.semantic s.publicInput H q3.2
  have hba : b.arith4 = liftArith421 s.arith4 := rfl
  rw [← hba] at hspec4
  rw [← hsuf] at hspec4
  exact hspec4

private theorem attemptCode21_outcome_and_prefix {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let r := eval H (preludeProgram14m d s.publicInput)
    let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
    ∃ rs,
      (eval H (attemptCode21 s k store)).2.outcome =
        (finishAttempt21 s d pad rs (runResult6Gen s H store k)).outcome ∧
      prefixRun7 d s.publicInput rs s.helper pad b.encodeC2 b.maskSum =
        (eval H (prefixExecution9 d s.publicInput s.helper pad b.encodeC2 b.maskSum)).2 := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  let q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r)
  refine ⟨r.1 ++ q.1, ?_, attemptRunGen_prefix_eq s H store k⟩
  unfold attemptCode21
  rw [eval_bind, record_eval]; dsimp only
  rw [eval_bind, record_eval]; dsimp only [eval]

private theorem runResult6Gen_queries_accepted {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (op : OpeningResult6) (qr : QueryReceipt5)
    (hop : (runResult6Gen s H store k).opening = some op)
    (hcut6 : op.cut = .success) (hqr : op.queries = some qr) :
    ∃ ps stq, qr.outcome = .accepted ps stq := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  exact afterPrelude614m_success_queries_accepted d s.publicInput s.history H
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5 r op qr hop hcut6 hqr

private theorem challengeOfRunGen_lam_chi_of_eq {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (ready : Ready) (st : State)
    (hr : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome =
      .Accepted ready)
    (hst : lastState3 (eval H (treeCode s.publicInput
      (PVSim.PreludeJoin.input (nonceId (attemptData7 (backbone21 s).data k store).coins.1) ready) 18)).2 = st) :
    let s0 := (eval H (stepCode3 s.publicInput st 0 0 [])).2
    let s1 := (eval H (stepCode3 s.publicInput s0.state 1 0 [])).2
    (challengeOfRunGen s H store k).lam = realRep s0.value ∧
    (challengeOfRunGen s H store k).chi = realRep s1.value := by
  constructor
  · change (runLamChiGen s H store k).1 = _
    unfold runLamChiGen; dsimp only; rw [hr]; dsimp only; rw [hst]
  · change (runLamChiGen s H store k).2 = _
    unfold runLamChiGen; dsimp only; rw [hr]; dsimp only; rw [hst]

/-- Generic exact refusal link for any `CallInputs21 C D` satisfying the helper-pole, round-9 early-guard,
and post-query guard equations. Avoids unfolding concrete `rowOf` inside the kernel. -/
theorem attemptCode21_refused_iff_generic {C D : Type} (s : CallInputs21 C D)
    (badPole : QM31 → Finset QM31)
    (hhelp_pole : ∀ l ch, s.helper l ch = .error .activePole → realRep ch ∈ badPole (realRep l))
    (hhelp_ok : ∀ l ch raw, s.helper l ch = .ok raw → realRep ch ∉ badPole (realRep l))
    (hearly : ∀ x : AttemptChallenge,
      s.arith4.extraMaskOk (List.ofFn (fun i : Fin 10 => realRep.symm (x.alpha i))) = false ↔
        ¬ ExtraFullRank (x.alpha 8) (x.alpha 9) ∨
        ¬ PTOP.GuardModel.early16 (realIssued (toRealPublicChallenges7 x)) ∨
        ¬ PTOP.GuardModel.earlySearch (realIssued (toRealPublicChallenges7 x)))
    (htg : s.traceGuard = realModelTraceGuard)
    (hg4 : s.guard4 = realModelGuard4)
    (hpc : s.publicCheck = realModelNonDegenerateCheck)
    (H : Hash) (store : Store) (k : Nat)
    (hnt : ¬ ∃ wt, (eval H (attemptCode21 s k store)).2.outcome = .terminal wt) :
    (∃ why, (eval H (attemptCode21 s k store)).2.outcome = .refused why) ↔
      (eval H (attemptCode21 s k store)).2.outcome = .refused .maskExhausted ∨
      (eval H (attemptCode21 s k store)).2.outcome = .refused .dExhausted ∨
      (eval H (attemptCode21 s k store)).2.outcome = .refused .queryExhausted ∨
      RefusedReal badPole (challengeOfRunGen s H store k) := by
  obtain ⟨rs, hout, hpr⟩ := attemptCode21_outcome_and_prefix s H store k
  cases hr : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2.outcome with
  | Rejected why =>
      have hpe := prefixExecution9_rejected (attemptData7 (backbone21 s).data k store)
        s.publicInput s.helper
        (selectPadding14m s.fallbackPadding (padding21 s)
          (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2)
        (backbone21 s).encodeC2 (backbone21 s).maskSum H why hr
      have hout' : (eval H (attemptCode21 s k store)).2.outcome = preludeFailure21 why :=
        hout.trans (finishAttempt21_rejected s _ _ rs (runResult6Gen s H store k) _ why (hpr.trans hpe) hr)
      cases why with
      | entropyOS => exact absurd ⟨.entropyOS, hout'⟩ hnt
      | entropyZero => exact absurd ⟨.entropyZero, hout'⟩ hnt
      | reservation => exact absurd ⟨.reservation, hout'⟩ hnt
      | maskExhausted => exact ⟨fun _ => Or.inl hout', fun _ => ⟨.maskExhausted, hout'⟩⟩
      | dExhausted => exact ⟨fun _ => Or.inr (Or.inl hout'), fun _ => ⟨.dExhausted, hout'⟩⟩
  | Accepted ready =>
      obtain ⟨st, v, hst, hpe, hv_spec⟩ :=
        prefixExecution9_accepted_bundle (attemptData7 (backbone21 s).data k store) s.publicInput s.helper
          (selectPadding14m s.fallbackPadding (padding21 s)
            (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k store) s.publicInput)).2)
          (backbone21 s).encodeC2 (backbone21 s).maskSum H ready hr
      obtain ⟨hx_lam, hx_chi⟩ := challengeOfRunGen_lam_chi_of_eq s H store k ready st hr hst
      exact attemptCode21_accepted_iff s badPole hhelp_pole hhelp_ok hearly htg hg4 hpc
        H _ _ rs (eval H (attemptCode21 s k store)).2.outcome
        (runResult6Gen s H store k) (challengeOfRunGen s H store k)
        _ _ ready _ _ v hnt hout hpr hpe hr hv_spec hx_lam hx_chi
        (fun sem hv => afterPrefix4Gen_spec4 s H store k ready sem v hr hpe hv)
        (fun op qr hop hcut6 hqr => runResult6Gen_queries_accepted s H store k op qr hop hcut6 hqr)
        (fun sc hsc i => challengeOfRunGen_alpha s H store k sc hsc i)
        (fun circ hcirc => challengeOfRunGen_circ s H store k circ hcirc)
        (fun op bg bk ba0 ba1 qr ps stq hop hg0 hk0 ha0 ha1 hqr hqro =>
          challengeOfRunGen_open s H store k op bg bk ba0 ba1 qr ps stq hop hg0 hk0 ha0 ha1 hqr hqro)

theorem published_requires_circle_some {C D : Type} (s : CallInputs21 C D)
    (H : Hash) (store : Store) (k : Nat) (p : Publication)
    (hp : (eval H (attemptCode21 s k store)).2.outcome = .published p) :
    (runResult6Gen s H store k).priorResult.circle.isSome = true := by
  let b := backbone21 s
  let d := attemptData7 (backbone21 s).data k store
  let r := runPreludeGen s H store k
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
  let q := eval H (afterPrelude614m d s.publicInput s.history s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5 r)
  have hp' : (finishAttempt21 s d pad (r.1 ++ q.1) q.2).outcome = .published p := by
    unfold attemptCode21 at hp
    rw [eval_bind, record_eval] at hp; dsimp only at hp
    rw [eval_bind, record_eval] at hp; dsimp only [eval] at hp
    exact hp
  unfold finishAttempt21 at hp'
  dsimp only at hp'
  generalize hpr1 : prefixRun7 d s.publicInput (r.1 ++ q.1) s.helper pad b.encodeC2 b.maskSum = pr at hp'
  rcases pr with ⟨pr1, pr2⟩
  cases h1 : pr1.outcome with
  | Rejected why => rw [h1] at hp'; dsimp only at hp'; cases why <;> cases hp'
  | Accepted ready =>
      rw [h1] at hp'; dsimp only at hp'
      cases h2 : pr2 with
      | none => rw [h2] at hp'; cases hp'
      | some run =>
          rw [h2] at hp'; dsimp only at hp'
          cases h3 : run.outcome with
          | stopped why =>
              rw [h3] at hp'; dsimp only at hp'
              cases why with
              | prelude pw => cases pw <;> cases hp'
              | helper hw => cases hw <;> cases hp'
              | padding | helperLength | helperSum => cases hp'
          | success sem =>
              rw [h3] at hp'; dsimp only at hp'
              cases h4 : q.2.priorResult.cut with
              | «prefix» | equalCirclePoints => rw [h4] at hp'; cases hp'
              | sumcheck sw => rw [h4] at hp'; cases sw <;> cases hp'
              | success =>
                  rw [h4] at hp'; dsimp only at hp'
                  cases h5 : q.2.opening with
                  | none => rw [h5] at hp'; cases hp'
                  | some op =>
                      rw [h5] at hp'; dsimp only at hp'
                      cases h6 : op.cut with
                      | variant | weightsAllocation | evaluationAllocation | queryExhausted =>
                          rw [h6] at hp'; cases hp'
                      | success =>
                          rw [h6] at hp'; dsimp only at hp'
                          cases h7 : q.2.priorResult.circle with
                          | none =>
                              rw [h7] at hp'
                              cases hs : q.2.priorResult.sumcheck <;> rw [hs] at hp' <;> cases hp'
                          | some circ =>
                              simp


#print axioms attemptCode21_refused_iff_generic
#print axioms published_requires_circle_some

end CpLink
end
