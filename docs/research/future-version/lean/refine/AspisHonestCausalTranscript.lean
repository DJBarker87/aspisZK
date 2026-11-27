import AspisHonestCausalSchedule

/-! Exact chosen challenges on the actual R33 transcript, not an independently
assigned list. The row-33 reader is executed on its preceding prefix. This
module makes no parsing or terminal acceptance claim. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCausalTranscript
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw FS FS2 AspisR1
open HonestCausalSchedule
attribute [local instance] Classical.propDecidable

/-- Prefix extension preserves every completed entry, by symbolic induction. -/
theorem transcript_entry (pr : AspisR33.ProtocolR33) (b : Bytes) (oracle : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (n i : Nat) (hi : i < n) :
    let P := AspisR33.transcriptR33 pr b oracle pub pf i
    (AspisR33.transcriptR33 pr b oracle pub pf n).rounds[i]? =
      some (pr.msg b pf i P,(eval oracle (pr.samp i P (pr.msg b pf i P)).toProgram).2) := by
  dsimp only
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · change ((_ ++ [_])[i]?) = _
      rw [List.getElem?_append_left (by rw [AspisR33.transcript_length]; exact h)]
      exact ih h
    · have he : i = n := by omega
      subst i
      change ((_ ++ [_])[n]?) = _
      rw [List.getElem?_append_right (by rw [AspisR33.transcript_length])]
      simp only [AspisR33.transcript_length,Nat.sub_self,List.getElem?_cons_zero]

variable (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (stored : Bytes) (pub : LiteralTranscript.Public) (p : SemanticPrefixCodec.Full)
    (root : State) (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (v : LiteralTranscript.VWord) (tail : Nat → SelectedTranscriptParams.Message)

abbrev transcript (n : Nat) : LiteralTranscript.Prefix :=
  AspisR33.transcriptR33 (AspisR33.protocolR33 D E) stored H pub
    (proof p root c1 c2 v tail) n

abbrev message (i : Nat) : LiteralTranscript.Message :=
  (AspisR33.protocolR33 D E).msg stored (proof p root c1 c2 v tail) i
    (transcript D E stored pub p root c1 c2 v tail i)

theorem sampler_challenge (i : Nat) (hi : i < 40) :
    (eval H (LiteralByteSampler.samp i
      (transcript D E stored pub p root c1 c2 v tail i)
      (message D E stored pub p root c1 c2 v tail i)).toProgram).2 = challenge pub i := by
  by_cases h0 : i = 0
  · subst i
    rw [message, AspisR33.message_off33 D E stored _ 0 _ (by omega), proof_zero,
      HonestOracleSchedule.initial_literal]
    rfl
  · obtain ⟨m,hm⟩ : ∃ m, LiteralTranscript.erase
        (message D E stored pub p root c1 c2 v tail i) = .payload m := by
      by_cases h33 : i = 33
      · subst i
        rw [message, AspisR33.message_33]
        obtain ⟨m,hm⟩ := derived_payload stored
          (transcript D E stored pub p root c1 c2 v tail 33)
        exact ⟨m,congrArg LiteralTranscript.erase hm⟩
      · rw [message, AspisR33.message_off33 D E stored _ i _ h33]
        exact proof_payload p root c1 c2 v tail i h0
    exact payload_challenge pub i hi h0 _ (AspisR33.transcript_statement ..) _ m hm

/-- Every reached entry, including chi at 1, eta at 14 and the causal
row-33 message, with its actual continuation state. -/
theorem entry (n i : Nat) (hin : i < n) (hi : i < 40) :
    (transcript D E stored pub p root c1 c2 v tail n).rounds[i]? =
      some (message D E stored pub p root c1 c2 v tail i, challenge pub i) := by
  have h := transcript_entry (AspisR33.protocolR33 D E) stored H pub
    (proof p root c1 c2 v tail) n i hin
  dsimp only at h
  rw [show (eval H ((AspisR33.protocolR33 D E).samp i
    (transcript D E stored pub p root c1 c2 v tail i)
    (message D E stored pub p root c1 c2 v tail i)).toProgram).2 = challenge pub i from
    sampler_challenge D E stored pub p root c1 c2 v tail i hi] at h
  exact h

/-- The operational runner binds the samplers in chronological order and
returns this same mathematical forty-row transcript. No future oracle
answer is used to construct an earlier message. -/
theorem program_result :
    (eval H (AspisR33.rowsR33 (AspisR33.protocolR33 D E) stored
      (proof p root c1 c2 v tail) 40 0 ⟨pub,[]⟩)).2 =
      transcript D E stored pub p root c1 c2 v tail 40 := by
  exact congrArg Prod.snd (AspisR33.rows_eval (AspisR33.protocolR33 D E) stored H pub
    (proof p root c1 c2 v tail) 40 0)

/-- Finite chronological transcript description; no 40-step kernel replay. -/
theorem forty_rows :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds =
      List.ofFn (fun i : Fin 40 =>
        (message D E stored pub p root c1 c2 v tail i.val, challenge pub i.val)) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 40
  · rw [entry D E stored pub p root c1 c2 v tail 40 i hi hi,
      List.getElem?_ofFn]
    simp only [hi, dite_eq_left]
  · rw [List.getElem?_eq_none (by rw [AspisR33.transcript_length]; omega),
      List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]

/-- All first-25 selected semantic values, including chi/theta/mu/eta,
are zero on the reached prefixes, with their actual zero continuations. -/
theorem semantic_entry (i : Fin 25) :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds[i.val]? =
      some (HonestSemanticReader.rowMessage p root c1 c2 i,
        ((.ordinary 0 : TranscriptView.Value AspisWideTower.WideExact),0)) := by
  have hi := i.isLt
  rw [entry D E stored pub p root c1 c2 v tail 40 i.val (by omega) (by omega)]
  rw [message, AspisR33.message_off33 D E stored _ i.val _ (by omega)]
  simp only [proof, dite_eq_left hi, Fin.eta]
  simp only [challenge, ite_eq_right (by omega : i.val ≠ 26),
    ite_eq_right (by omega : i.val ≠ 31), ite_eq_right (by omega : i.val ≠ 27)]

/-- The actual sampled query vector at the completed transcript. -/
theorem query_entry :
    (transcript D E stored pub p root c1 c2 v tail 40).rounds[31]? =
      some (.payload (tail 31),queryChallenge) ∧
    queryChallenge.1 = .queries (.ok (HonestQueryScan.queryPrefix 22)) := by
  constructor
  · rw [entry D E stored pub p root c1 c2 v tail 40 31 (by omega) (by omega)]
    rw [message, AspisR33.message_off33 D E stored _ 31 _ (by omega)]
    simp only [proof, dite_eq_right (by omega : ¬ (31 < 25)),
      ite_eq_right (by omega : (31:Nat) ≠ 30)]
    rfl
  · exact query_value ⟨pub,[]⟩ (tail 31)

#print axioms transcript_entry
#print axioms sampler_challenge
#print axioms entry
#print axioms program_result
#print axioms forty_rows
#print axioms semantic_entry
#print axioms query_entry
end AspisRefine.HonestCausalTranscript
