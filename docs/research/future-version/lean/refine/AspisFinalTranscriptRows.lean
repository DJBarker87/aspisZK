import AspisDigSchedule
import AspisDigMsgsAlignment
import AspisJoinInterface
import AspisCodecDecodePair

/-! Final-row access on the actual msgsOf transcript. These are construction
and codec facts; they do not assume or establish the pending native saved-state
identification. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.FinalRows
open Aeneas Aeneas.Std AspisX1
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4

/-- Exact challenge as well as message at every causal transcript entry. -/
theorem transcript_entry_exact (pr : AspisR33.ProtocolR33) (b : Bytes) (H : Oracle)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n j : Nat) (hj : j < n) :
    (AspisR33.transcriptR33 pr b H pub pf n).rounds[j]? =
      some (pr.msg b pf j (AspisR33.transcriptR33 pr b H pub pf j),
        (eval H (pr.samp j (AspisR33.transcriptR33 pr b H pub pf j)
          (pr.msg b pf j (AspisR33.transcriptR33 pr b H pub pf j))).toProgram).2) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j < n
    · change ((_ ++ [_])[j]?) = _
      rw [List.getElem?_append_left (by rw [AspisR33.transcript_length]; exact h)]
      exact ih h
    · have he : j = n := by omega
      subst j
      change ((_ ++ [_])[n]?) = _
      rw [List.getElem?_append_right (by rw [AspisR33.transcript_length])]
      simp only [AspisR33.transcript_length,Nat.sub_self,List.getElem?_cons_zero]

/-- Restoring opening words changes only rows 0, 2 and 30. In particular it
preserves every final row's literal payload, challenge and continuation state. -/
theorem typedRows_final_entry (parsed : Parsed) (q : Fin 22 → Fin 262144)
    (tr : RawCutTranscriptRun.ErasedPrefix) (j : Nat) (lo : 33 ≤ j)
    (m : SelectedTranscriptParams.Message) (c : LiteralTranscript.Challenge)
    (h : tr.rounds[j]? = some (.payload m,c)) :
    (typedRows parsed q tr)[j]? = some (.payload m,c) := by
  simp only [typedRows,List.getElem?_mapIdx,h,Option.map_some]
  simp only [restore,if_neg (by omega : j ≠ 2),if_neg (by omega : j ≠ 30)]

/-- Access to the same complete final-row challenge after erasure and word
restoration. No Context, public validity or arithmetic acceptance is required. -/
theorem final_entry_exact (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Oracle)
    (q : Fin 22 → Fin 262144) (j : Nat) (lo : 33 ≤ j) (hi : j < 40)
    (m : SelectedTranscriptParams.Message)
    (hm : (AspisR33.protocolR33 D X).msg b (Messages.msgsOf D X pub b parsed H) j
      (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) b H pub
        (Messages.msgsOf D X pub b parsed H) j) = .payload m) :
    (typedRows parsed q (Messages.transcript D X pub b parsed H 40))[j]? =
      some (.payload m,
        (eval H (LiteralByteSampler.samp j
          (AspisR33.transcriptR33 (AspisR33.protocolR33 D X) b H pub
            (Messages.msgsOf D X pub b parsed H) j) (.payload m)).toProgram).2) := by
  have he := transcript_entry_exact (AspisR33.protocolR33 D X) b H pub
    (Messages.msgsOf D X pub b parsed H) 40 j hi
  rw [hm] at he
  apply typedRows_final_entry parsed q _ j lo
  simpa only [Messages.transcript,LiteralTranscript.erasePrefix,List.getElem?_map,
    he,Option.map_some,LiteralTranscript.erase,AspisR33.protocolR33] using
    (congrArg (Option.map (fun mc : LiteralTranscript.Message × LiteralTranscript.Challenge =>
      (LiteralTranscript.erase mc.1,mc.2))) he)

/-- Native canonical claims serialization decodes at the unchanged model
codec; this is the row-33 codec component, independent of sampler alignment. -/
theorem claims_payload_decode (claim rhs : aspis_core.field.wide_exact.WideExact)
    (cc : CanonE claim) (cr : CanonE rhs) (payload : Array U8 64#usize)
    (hp : aspis_r1_cost_probe.verifier.candidate.one_tx.claims_bytes claim rhs = .ok payload) :
    AspisOneTx.decodePairS (.payload (AspisRows40.Protocol.finalMessage
      (codecModelBytes (Array.to_slice payload))
      (by have := payload.property; simp [codecModelBytes,Array.to_slice]))) =
        some (absE claim,absE rhs) := by
  obtain ⟨payload',hp',hd⟩ := claims_bytes_decodePairS claim rhs cc cr
  have he : payload' = payload := Result.ok_injective (hp'.symm.trans hp)
  subst payload'
  exact hd

#print axioms transcript_entry_exact
#print axioms typedRows_final_entry
#print axioms final_entry_exact
#print axioms claims_payload_decode
end AspisRefine.FinalRows
end
