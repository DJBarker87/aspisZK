import AspisRRRealReuseKS

/-! Syntactic counterexample only; no accepted-payment or collision-free claim. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2d
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 FS FS2 FS2.Duplex
open AspisRR.RealReuse AspisRR.RealReuseKS AspisRR.RealKSBridge

 def preDomain : Bytes :=
  [85,78,80,82,79,86,69,68,58,82,49,58,80,51,58,80,82,73,86,65,84,69,45,65,84,84,69,77,80,84]

def aliasBytes : Bytes := preDomain ++ [0,0]
def aliasState : State := fun i => aliasBytes.get ⟨i.val, by have := i.isLt; simpa [aliasBytes, preDomain] using this⟩

theorem aliasState_bytes : bytes aliasState = aliasBytes := by
  exact List.ofFn_get aliasBytes

def aliasPublic : AspisRR.Public := ⟨[0,0,0,161], by decide, 2⟩
def aliasPayload (dg nonce : State) : SelectedTranscriptParams.Message :=
  ⟨[0] ++ AspisRR.Fixed.contextBytes dg nonce, by
    simp only [List.length_append, List.length_singleton, AspisRR.Fixed.contextBytes_length]
    decide⟩

/-- The 116-byte overlap: 30-byte domain, two state bytes, marker/label,
variant, and the complete 81-byte context suffix. -/
theorem absorb_precommit (dg nonce : State) :
    RawTranscriptFrameBytes.absorb aliasState 1 (aliasPayload dg nonce).val =
      AspisRR.Fixed.precommitAddress aliasPublic 0 dg nonce := by
  rw [RawTranscriptFrameBytes.absorb, aliasState_bytes]
  simp only [aliasBytes, aliasPayload, aliasPublic, AspisRR.Fixed.precommitAddress,
    preDomain, RawTranscriptFrameBytes.label, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- Sharing the first byte does not identify the two domain-separated starts. -/
theorem start_ne_precommit (x y : AspisRR.Public) (root dg nonce : State) (v : Fin 256) :
    AspisRR.Fixed.semanticStartAddress x root ≠ AspisRR.Fixed.precommitAddress y v dg nonce := by
  intro e
  have h := congrArg (fun q : Bytes => q[13]?) e
  simp [AspisRR.Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit,
    RawTranscriptFrameBytes.semanticDomain, AspisRR.Fixed.precommitAddress] at h

/-- Follow an actual branch of a bound program; no reduction of the remaining 40 rows. -/
theorem allAsk_bind_cont {O R : Type} (P : Bytes → Prop) (H : Bytes → State)
    (p : Program Bytes State O) (f : O → Program Bytes State R)
    (h : AllAsk P (toHC (bind p f))) : AllAsk P (toHC (f (eval H p).2)) := by
  induction p with
  | done o => exact h
  | ask q next ih => exact ih (H q) (((allAsk_ask_iff _ _ _).1 h).2 (H q))

theorem allAsk_bind_left {O R : Type} (P : Bytes → Prop)
    (p : Program Bytes State O) (f : O → Program Bytes State R)
    (h : AllAsk P (toHC (bind p f))) : AllAsk P (toHC p) := by
  induction p with
  | done o => trivial
  | ask q next ih =>
    exact ⟨h.1, fun a => ih a (h.2 a)⟩

def aliasProof (word : LiteralTranscript.C1Word) (dg nonce : State) : LiteralByteProtocol.Proof :=
  fun i => if i = 0 then .initial (fun _ => 0) word else .payload (aliasPayload dg nonce)
def aliasInput (word : LiteralTranscript.C1Word) (dg nonce : State) : OraclePortStoredExperimentC4.Input :=
  ⟨aliasPublic, aliasProof word dg nonce, []⟩

/-- A verifier path really asks this address, expressed using its universal
ask predicate. The honest-statement carrier here is arbitrary raw bytes,
not a parsed real payment. Acceptance is not asserted or needed. -/
theorem verifier_asks_alias (D : Decoder) (word : LiteralTranscript.C1Word) (dg nonce : State)
    (P : Bytes → Prop) (h : AllAsk P (verifyI D (aliasInput word dg nonce))) :
    P (AspisRR.Fixed.precommitAddress aliasPublic 0 dg nonce) := by
  unfold verifyI AspisR33.HitMass.verifier AspisR33.Decision.verifier at h
  have hrows := allAsk_bind_left P _ _ h
  rw [AspisR33.rowsR33] at hrows
  change AllAsk P (toHC (bind (LiteralByteSampler.samp 0 (FS.emptyPrefix aliasPublic)
    (.initial (fun _ => 0) word)).toProgram (fun c =>
      AspisR33.rowsR33 (AspisR33.pr D) [] (aliasProof word dg nonce) 39 1
        ((FS.emptyPrefix aliasPublic).ext (.initial (fun _ => 0) word) c)))) at hrows
  have h1 := allAsk_bind_cont P (fun _ => aliasState) _ _ hrows
  have ev : (eval (fun _ => aliasState)
      (LiteralByteSampler.samp 0 (FS.emptyPrefix aliasPublic)
        (.initial (fun _ => 0) word)).toProgram).2 =
      TranscriptView.liftChallenge (SelectedTranscriptParams.params.σ 0 aliasState, aliasState) := by
    rw [LiteralByteSampler.eval_eq]
    rfl
  rw [ev] at h1
  rw [AspisR33.rowsR33] at h1
  have hsam := allAsk_bind_left P _ _ h1
  change P ((absorbA SelectedTranscriptParams.params aliasState
    (SelectedTranscriptParams.params.lbl 1)
    (SelectedTranscriptParams.params.enc (aliasPayload dg nonce))
    (SelectedTranscriptParams.params.encLen (aliasPayload dg nonce))).toBytes) ∧ _ at hsam
  have hp := hsam.1
  rw [← RawTranscriptFrameBytes.absorb_eq, absorb_precommit] at hp
  exact hp

theorem headUnread_false (D : Decoder) (isT ab : Bytes → Prop)
    (word : LiteralTranscript.C1Word) : ¬ HeadUnread D (clsL isT ab) := by
  intro h
  have hn := verifier_asks_alias D word (fun _ => 0) (fun _ => 0) _
    (h (aliasInput word (fun _ => 0) (fun _ => 0)))
  exact hn (Or.inl ⟨aliasPublic, 0, (fun _ => 0), (fun _ => 0), rfl⟩)

#check aliasState_bytes
#print axioms aliasState_bytes
#check absorb_precommit
#print axioms absorb_precommit
#check start_ne_precommit
#print axioms start_ne_precommit
#check allAsk_bind_cont
#print axioms allAsk_bind_cont
#check allAsk_bind_left
#print axioms allAsk_bind_left
#check verifier_asks_alias
#print axioms verifier_asks_alias
#check headUnread_false
#print axioms headUnread_false
end AspisRR.BlitzB2d
