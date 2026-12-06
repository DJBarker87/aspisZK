import AspisRRBlitzB2dShapes

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2d
open FS FS2 FS2.Duplex AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.RealReuse AspisRR.RealReuseKS AspisRR.RealKSBridge
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft AspisR1.OraclePortFrozenOrder

/-- Includes malformed stored leaf slices: those still start with leaf tag 16. -/
def VerifierShape (q : Bytes) : Prop := ReadShape q ∨ q.head? = some 16
abbrev Reads {O : Type} (p : Program Bytes State O) := AllAsk VerifierShape (toHC p)

 theorem verifierShape_head_absorb (q : Bytes) (hq : VerifierShape q)
    (hh : HeadShape BindingShape q) : AbsorbShape q := by
  rcases hq with hq | hq
  · exact read_head_is_absorb q hq hh
  · rcases hh with ⟨x,v,dg,n,e⟩ | ⟨p,dg,n,e⟩
    · subst q; simp [Fixed.precommitAddress] at hq
    · subst q; simp [Round121.bindingFrame, binding_domain] at hq

 theorem reads_bind {O R : Type} (p : Program Bytes State O) (f : O → Program Bytes State R)
    (hp : Reads p) (hf : ∀ o, Reads (f o)) : Reads (bind p f) := by
  induction p with
  | done o => exact hf o
  | ask q next ih => exact ⟨hp.1, fun a => ih a (hp.2 a)⟩

private theorem squeeze_shape (s : State) :
    VerifierShape (squeezeA SelectedTranscriptParams.params s).toBytes := by
  rw [squeezeA, Addr.toBytes_ofBytes]
  exact Or.inl (.challenge s)
private theorem advance_shape (s : State) :
    VerifierShape (advanceA SelectedTranscriptParams.params s).toBytes := by
  rw [advanceA, Addr.toBytes_ofBytes]
  exact Or.inl (.advance s)
private theorem absorb_shape (s : State) (row : Nat) (payload : SelectedTranscriptParams.Message) :
    VerifierShape (absorbA SelectedTranscriptParams.params s
      (SelectedTranscriptParams.params.lbl row) (SelectedTranscriptParams.params.enc payload)
      (SelectedTranscriptParams.params.encLen payload)).toBytes := by
  rw [← RawTranscriptFrameBytes.absorb_eq]
  exact Or.inl (.absorb s row payload.val)

 theorem query_chain_reads {O : Type} (out : List State → List State → O)
    (n : Nat) (s : State) (bs xs : List State) :
    Reads (rename Addr.toBytes (QuerySampler.chain SelectedTranscriptParams.params out n s bs xs).toProgram) := by
  induction n generalizing s bs xs with
  | zero => trivial
  | succ n ih =>
    exact ⟨squeeze_shape s, fun b => ⟨advance_shape s, fun x => ih x _ _⟩⟩

 theorem sampler_reads (row : Nat) (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    Reads (LiteralByteSampler.samp row P m).toProgram := by
  unfold LiteralByteSampler.samp ProgramSamplerMap.map
  rw [ProgramSamplerMap.toProgram_fromProgram]
  unfold LiteralTranscript.samp
  cases row with
  | zero =>
    cases m with
    | initial root word =>
      refine ⟨?_, fun s => ⟨?_, fun a => ⟨squeeze_shape a, fun _ => ⟨advance_shape a, fun _ => trivial⟩⟩⟩⟩
      · rw [← RawTranscriptFrameBytes.publicInit_eq]
        exact Or.inl (.start P.statement root)
      · rw [← RawTranscriptFrameBytes.rowZero_eq]
        exact Or.inl (.absorb s 0 [0,0,0,0,0])
    | payload b => exact ⟨squeeze_shape _, fun _ => trivial⟩
    | c2 b w => exact ⟨squeeze_shape _, fun _ => trivial⟩
    | second b w => exact ⟨squeeze_shape _, fun _ => trivial⟩
  | succ row =>
    have payload (b : SelectedTranscriptParams.Message) :
        Reads (rename Addr.toBytes (UnifiedSampler.samp SelectedTranscriptParams.params
          (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D]) (row+1)
          (LiteralTranscript.erasePrefix P) (.payload b)).toProgram) := by
      simp only [UnifiedSampler.samp]
      split
      · refine ⟨absorb_shape _ _ b, fun s => ⟨squeeze_shape s, fun _ => ⟨advance_shape s, fun x => ⟨?_, fun _ => trivial⟩⟩⟩⟩
        rw [← RawTranscriptFrameBytes.reseed_eq]
        exact Or.inl (.reseed _ x)
      · split
        · exact ⟨absorb_shape _ _ b, fun s => query_chain_reads _ 8 s [] []⟩
        · exact ⟨absorb_shape _ _ b, fun s => ⟨squeeze_shape s, fun _ => ⟨advance_shape s, fun _ => trivial⟩⟩⟩
    cases m with
    | initial root word => exact ⟨squeeze_shape _, fun _ => trivial⟩
    | payload b => exact payload b
    | c2 b w => exact payload b
    | second b w => exact payload b

 theorem rows_reads (D : Decoder) (stored : Bytes) (pf : LiteralByteProtocol.Proof)
    (n row : Nat) (P : LiteralTranscript.Prefix) :
    Reads (AspisR33.rowsR33 (AspisR33.pr D) stored pf n row P) := by
  induction n generalizing row P with
  | zero => trivial
  | succ n ih =>
    exact reads_bind _ _ (sampler_reads _ _ _) (fun c => ih _ _)

private theorem selected_leaf_shape (p : Parsed) (kind pos : Nat) :
    VerifierShape (leaf p kind pos) := by
  right
  dsimp only [leaf]
  split_ifs <;> rfl

 theorem leaves_reads (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat)
    (ps : List Nat) (rev : Live) : Reads (hashLeaves p q kind ps rev) := by
  induction ps generalizing rev with
  | nil => trivial
  | cons pos rest ih =>
    refine ⟨selected_leaf_shape p kind pos, fun d => ?_⟩
    cases rev with
    | nil => exact ih _
    | cons e tail =>
      simp only [hashLeaves]
      split
      · split
        · exact ih _
        · trivial
      · exact ih _

private theorem node_shape (c : Fin 2 → State) :
    VerifierShape (AspisRR.RoundKS14.separatedNode c) :=
  Or.inl (.node (c 0) (c 1))

 theorem level_reads (fuel : Nat) (live : Live) (nodes : Bytes) :
    Reads (AspisRR.RoundKS14.level AspisRR.RoundKS14.separatedNode fuel live nodes) := by
  induction fuel generalizing live nodes with
  | zero => trivial
  | succ fuel ih =>
    cases live with
    | nil => trivial
    | cons e rest =>
      rcases e with ⟨i,v⟩
      dsimp only [AspisRR.RoundKS14.level]
      split_ifs
      · exact ⟨node_shape _, fun _ => reads_bind _ _ (ih _ _) (fun _ => trivial)⟩
      all_goals
        split
        · trivial
        · exact ⟨node_shape _, fun _ => reads_bind _ _ (ih _ _) (fun _ => trivial)⟩

 theorem levels_reads (height : Nat) (live : Live) (nodes : Bytes) :
    Reads (AspisRR.RoundKS14.levels AspisRR.RoundKS14.separatedNode height live nodes) := by
  induction height generalizing live nodes with
  | zero => trivial
  | succ height ih =>
    apply reads_bind _ _ (level_reads _ _ _)
    intro out
    cases out with
    | none => trivial
    | some pair => exact ih _ _

 theorem merged_reads (p : Parsed) (q : Fin 22 → Fin 262144) (kind : Nat) :
    Reads (AspisRR.RoundKS14.merged AspisRR.RoundKS14.separatedNode p q kind) := by
  apply reads_bind _ _ (leaves_reads _ _ _ _ _)
  intro out
  cases out with
  | none => trivial
  | some live =>
    simp only [AspisRR.RoundKS14.tail]
    split
    · split
      · simp only [AspisRR.RoundKS14.inPlace]
        split
        · exact reads_bind _ _ (levels_reads _ _ _) (fun _ => trivial)
        · trivial
      · trivial
    · trivial

 theorem short_reads (ps : List (Program Bytes State Bool)) (hp : ∀ p ∈ ps, Reads p) :
    Reads (OraclePortShortCircuit.short ps) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    apply reads_bind _ _ (hp p (by simp))
    intro b
    cases b with
    | false => trivial
    | true => exact ih (fun p hm => hp p (List.mem_cons_of_mem _ hm))

 theorem decision_reads (stored : Bytes) (tr : RawCutTranscriptRun.ErasedPrefix)
    (m : RawCutTranscriptRun.ErasedMessage) : Reads (dsep stored tr m) := by
  unfold dsep AspisRR.RoundKS14.decision
  split
  · split
    · apply reads_bind
      · apply short_reads
        intro p hp
        rcases List.mem_map.1 hp with ⟨kind, _, rfl⟩
        exact merged_reads _ _ _
      · intro _; trivial
    · trivial
  · trivial

/-- Full causal R33 verifier, including derived row 33, Q22 and all tree reads. -/
 theorem verifier_reads (D : Decoder) (i : OraclePortStoredExperimentC4.Input) :
    AllAsk VerifierShape (verifyI D i) := by
  exact reads_bind _ _ (rows_reads D i.stored i.proof 40 0 _) (fun _ => decision_reads _ _ _)

#check verifierShape_head_absorb
#print axioms verifierShape_head_absorb
#check reads_bind
#print axioms reads_bind
#check query_chain_reads
#print axioms query_chain_reads
#check sampler_reads
#print axioms sampler_reads
#check rows_reads
#print axioms rows_reads
#check leaves_reads
#print axioms leaves_reads
#check level_reads
#print axioms level_reads
#check levels_reads
#print axioms levels_reads
#check merged_reads
#print axioms merged_reads
#check short_reads
#print axioms short_reads
#check decision_reads
#print axioms decision_reads
#check verifier_reads
#print axioms verifier_reads
end AspisRR.BlitzB2d
