import AspisRRBlitzB2aIterate

/-! Attach generic row provenance to the model verifier at separatedNode.
The result concerns its actual 40 sampler-row logs, not an EMPTY fixture. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4

abbrev params := SelectedTranscriptParams.params
abbrev fits : 5 ≤ params.D := by norm_num [params, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
abbrev modelPrefix (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) (n : Nat) :=
  LiteralTranscript.erasePrefix (AspisR33.transcriptR33 (AspisR33.pr D) i.stored H i.statement i.proof n)
abbrev modelMessage (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) (n : Nat) :=
  LiteralTranscript.erase ((AspisR33.pr D).msg i.stored i.proof n
    (AspisR33.transcriptR33 (AspisR33.pr D) i.stored H i.statement i.proof n))
abbrev rowProgram (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) (n : Nat) :=
  (AspisR33.chainR33 (AspisR33.pr D) i.stored H i.statement i.proof n).toProgram
abbrev verifierLog (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) :=
  (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).1

/-- Pure constructor schedule; no collision or reuse conclusion is embedded. -/
def ModelValidRows (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) : Prop :=
  ∀ n, n < 40 → UnifiedSampler.messageValid n (modelMessage D H i n)

theorem model_row_eval (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) (n : Nat) :
    eval H (rowProgram D H i n) = mapView Addr.toBytes
      (eval (fun q => H q.toBytes)
        (UnifiedSampler.samp params fits n (modelPrefix D H i n) (modelMessage D H i n)).toProgram) := by
  exact LiteralByteSampler.eval_eq H n _ _

theorem model_prefix_next (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) (n : Nat) :
    modelPrefix D H i (n+1) = (modelPrefix D H i n).ext (modelMessage D H i n)
      (eval (fun q => H q.toBytes)
        (UnifiedSampler.samp params fits n (modelPrefix D H i n) (modelMessage D H i n)).toProgram).2 := by
  change LiteralTranscript.erasePrefix
    ((AspisR33.transcriptR33 (AspisR33.pr D) i.stored H i.statement i.proof n).ext
      ((AspisR33.pr D).msg i.stored i.proof n
        (AspisR33.transcriptR33 (AspisR33.pr D) i.stored H i.statement i.proof n))
      (eval H (rowProgram D H i n)).2) = _
  rw [LiteralTranscript.erasePrefix_ext, model_row_eval]
  rfl

theorem model_row_read (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input)
    (n : Nat) (hn : n < 40) (q : Bytes) (hq : q ∈ (eval H (rowProgram D H i n)).1.map Prod.fst) :
    q ∈ (verifierLog D H i).map Prod.fst := by
  obtain ⟨av, hav, he⟩ := List.mem_map.mp hq
  unfold verifierLog AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  refine List.mem_map.mpr ⟨av, List.mem_append_left _ ?_, he⟩
  exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨n, List.mem_range.mpr hn, rfl⟩, hav⟩

/-- All forty rows inherit the generic step. Every non-initial frame carries
an answer from a read of this verifier. This is provenance, not yet a claim
that this answer was unpatched in a programmed campaign. -/
theorem model_rows_provenance (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input)
    (valid : ModelValidRows D H i) (n : Nat) (hn : n < 40) (q : Bytes)
    (hq : q ∈ (eval H (rowProgram D H i n)).1.map Prod.fst) :
    (∃ root, q = AspisRR.Fixed.semanticStartAddress i.statement root) ∨
      ∃ a ∈ (verifierLog D H i).map Prod.fst, ∃ j : Fin 5,
        AspisRR.RoundKS60.nodeCTarget j q = some (H a) := by
  let seen : Addr SelectedTranscriptParams.L → Prop := fun a => a.toBytes ∈ (verifierLog D H i).map Prod.fst
  have reads (j : Nat) (hj : j < 40) (a : Addr SelectedTranscriptParams.L)
      (ha : a ∈ (eval (fun b => H b.toBytes)
        (UnifiedSampler.samp params fits j (modelPrefix D H i j) (modelMessage D H i j)).toProgram).1.map Prod.fst) :
      seen a := by
    apply model_row_read D H i j hj a.toBytes
    rw [model_row_eval]
    obtain ⟨av, hav, he⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨(a.toBytes, av.2), List.mem_map.mpr
      ⟨av, hav, Prod.ext (congrArg Addr.toBytes he) rfl⟩, rfl⟩
  have all := iterate_rows params fits (fun a => H a.toBytes) seen
    (modelPrefix D H i) (modelMessage D H i) (model_prefix_next D H i) 40 valid reads
  rw [model_row_eval] at hq
  obtain ⟨pair, hpair, he⟩ := List.mem_map.mp hq
  obtain ⟨av, hav, havpair⟩ := List.mem_map.mp hpair
  have eq : av.1.toBytes = q := (congrArg Prod.fst havpair).trans he
  have ha := all.1 n hn av.1 (List.mem_map.mpr ⟨av, hav, rfl⟩)
  rcases ha with ⟨root, hr⟩ | ⟨a, ha, j, ht⟩
  · left
    refine ⟨root, ?_⟩
    rw [← eq, hr]
    exact (RawTranscriptFrameBytes.publicInit_eq i.statement.pubBytes i.statement.initFits root).symm
  · right
    exact ⟨a.toBytes, ha, j, eq ▸ ht⟩

/-- A finite address-parser cover, independent of the verifier and its success.
The provider must justify an oracle-independent list before the lazy bound. -/
def ParsedTargetCover (points : Bytes → Prop) (T : List State) : Prop :=
  ∀ q, points q → ∀ (j : Fin 5) s,
    AspisRR.RoundKS60.nodeCTarget j q = some s → s ∈ T

/-- After the row proof, only initial-frame contact can escape the raw target
event. This is the smaller geometric case, not a hidden assumption of binding. -/
theorem model_row_contact (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input)
    (valid : ModelValidRows D H i) (points : Bytes → Prop) (T : List State)
    (cover : ParsedTargetCover points T) (n : Nat) (hn : n < 40) (q : Bytes)
    (hq : q ∈ (eval H (rowProgram D H i n)).1.map Prod.fst) (hit : points q) :
    (∃ root, q = AspisRR.Fixed.semanticStartAddress i.statement root) ∨
      AspisRR.RealReuseKS.TargetHit T (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)) := by
  rcases model_rows_provenance D H i valid n hn q hq with initial | ⟨a, ha, j, hj⟩
  · exact Or.inl initial
  · right
    obtain ⟨av, hav, he⟩ := List.mem_map.mp ha
    refine ⟨av, hav, ?_⟩
    have cons := FS.eval_consistent H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i) av hav
    rw [cons, he]
    exact cover q hit j _ hj

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.model_row_eval
#print axioms AspisRR.BlitzB2a.model_row_eval
#check AspisRR.BlitzB2a.model_prefix_next
#print axioms AspisRR.BlitzB2a.model_prefix_next
#check AspisRR.BlitzB2a.model_row_read
#print axioms AspisRR.BlitzB2a.model_row_read
#check AspisRR.BlitzB2a.model_rows_provenance
#print axioms AspisRR.BlitzB2a.model_rows_provenance
#check AspisRR.BlitzB2a.model_row_contact
#print axioms AspisRR.BlitzB2a.model_row_contact
