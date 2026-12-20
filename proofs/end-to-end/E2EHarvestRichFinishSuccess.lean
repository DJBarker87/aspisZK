import E2EHarvestRichMasked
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


theorem finish_success (K : Oracle) (pub : Join.Public) (p : r1_wire.Prefix) (t : T)
    (chs : aspis_core.state_only_prefix.r0.Challenges)
    (valid : StrictFrames p) (rounds : sumcheckPassed K p t) (ready : claimsReady p)
    (term : terminalPassed K pub p t chs)
    (continued : ¬ ∃ err, r1_semantic.verify_finish_unobserved (dig K) pub p t chs = .ok (.Err err)) :
    ∃ sem, r1_semantic.verify_finish_unobserved (dig K) pub p t chs = .ok (.Ok sem) := by
  have h2 := valid 2#u8 (by decide)
  simp only [StrictRecord,show (2#u8).val = 2 from rfl,dite_eq_left (by decide : 2 < 25)] at h2
  obtain ⟨⟨val,hval⟩,h2_dec⟩ := h2
  have hlen2 : (recordAt p 2#u8).val.length = 37 := by
    have hb := (SemanticRecordCodec.encode_of_decode 2 _ _ h2_dec).symm
    cases val with
    | c2Root r =>
      have hl := congrArg List.length hb
      simpa only [codecModelBytes, List.length_map, SemanticRecordCodec.encode,
        SemanticRecordCodec.payloadBytes, RecordFrameCodec.frame, RecordFrameCodec.header,
        List.length_append, List.length_cons, List.length_nil,
        PublicInitFrame.lengthBytes_length, bytes, List.length_ofFn] using hl
    | _ => simp [SemanticRecordCodec.validRow] at hval
  obtain ⟨payload, root2, hpay2, htry⟩ := row2_payload_converse p hlen2

  obtain ⟨value,alpha,out,run,at25,cv,cp⟩ := rounds
  obtain ⟨claims,extra,last,read,cc,de,ce,dl,_⟩ := ready
  obtain ⟨_,eta,v',a',o',c',terminal,run',read',ok,canon⟩ := term
  cases core.result.Result.Ok.inj (Result.ok_injective (run'.symm.trans run))
  cases core.result.Result.Ok.inj (Result.ok_injective (read'.symm.trans read))
  obtain ⟨r,ret⟩ := masked_returns K pub p t chs value alpha out run cv cp
    (by apply UScalar.val_eq_imp; exact at25) claims read cc terminal ok canon eta
    _ (validated_record_in_bounds p 25#u8 (by decide)) rfl extra de ce
    _ (validated_record_in_bounds p 26#u8 (by decide)) rfl last dl payload hpay2 root2 htry
  cases r with
  | Ok sem => exact ⟨sem,ret⟩
  | Err e => exact False.elim (continued ⟨e,ret⟩)

#print axioms finish_success
end AspisE2E.PortH.G1.Labelled
