import E2EHarvestRichTerminal
import E2EHarvestRichClaims
import E2EHarvestRichPassed
import E2EHarvestRichSemanticReject
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut




open AspisRefine.SemanticTranscript AspisRefine.Messages AspisRefine.Join
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open AspisBlitzRustConvW13

theorem caller_pre (c : EntryContext) (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (hci : callerInputs c = .ok (.Ok (s,pub,proof))) : PublicPre pub := by
  obtain ⟨s', pub', proof', hvalid, hsem_pub, hpair⟩ :=
    entry_success (fun s pub proof => .ok (.Ok (s, pub, proof)))
      c.program_id c.accounts c.data c.current_slot (s, pub, proof) hci
  have heq : (s', pub', proof') = (s, pub, proof) := core.result.Result.Ok.inj (Result.ok_injective hpair)
  have hs_eq : s' = s := (Prod.mk.inj heq).1
  have hpub_eq : pub' = pub := (Prod.mk.inj (Prod.mk.inj heq).2).1
  rw [hs_eq] at hvalid hsem_pub
  rw [hpub_eq] at hsem_pub

  exact ⟨s,hvalid,hsem_pub⟩

def terminalPassed (K : Oracle) (pub : Join.Public) (p : r1_wire.Prefix) (t : T)
    (chs : aspis_core.state_only_prefix.r0.Challenges) : Prop :=
  ValidateTransitionOfPublicPre pub ∧ CanonQM31 chs.eta ∧
  ∃ value alpha out claims terminal,
    r1_semantic.semantic_rounds (dig K) p t = .ok (.Ok (value,alpha,out)) ∧
    r1_semantic.claims p = .ok (.Ok claims) ∧
    r0.Public.terminal_qm31 pub claims alpha chs = .ok (.Ok terminal) ∧ CanonQM31 terminal

theorem terminal_required (K : Oracle) (pub : Join.Public) (p : r1_wire.Prefix) (init t : T)
    (chs : aspis_core.state_only_prefix.r0.Challenges)
    (pre : PublicPre pub) (start : r1_wire.begin (dig K) p init = .ok (.Ok chs,t))
    (rounds : sumcheckPassed K p t) (ready : claimsReady p)
    (continued : ¬ ∃ err, r1_semantic.verify_finish_unobserved (dig K) pub p t chs = .ok (.Err err)) :
    terminalPassed K pub p t chs := by
  obtain ⟨value,alpha,out,run,_,_,cp⟩ := rounds
  obtain ⟨claims,extra,last,read,cc,_⟩ := ready
  obtain ⟨cl,ci,ct,cz,cm,ce⟩ := begin_challenge_canonical K p init t chs start
  rcases Semantic.TransitionReturn.terminal_returns pub pre claims alpha chs cc cp cl ci ct cz cm with
    ⟨err,rejected⟩ | ⟨terminal,ok,canon,valid⟩
  · apply False.elim
    apply continued
    unfold r1_semantic.verify_finish_unobserved
    simp only [run,read,rejected,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,bind_tc_eq,lift,core.result.Result.map_err,
      r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]
    exact ⟨_,rfl⟩
  exact ⟨valid,ce,value,alpha,out,claims,terminal,run,read,ok,canon⟩

#print axioms caller_pre
#print axioms terminal_required
end AspisE2E.PortH.G1.Labelled
