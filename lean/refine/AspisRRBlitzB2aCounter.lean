import AspisRRRealReuseKS

/-! The unrestricted verifier-level residual is false: its budget may be zero,
and invalid row zero reads the public IV squeeze before any statement binding.
This is a counterexample to the stated residual, not to accepted-payment RR. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4

theorem coll_zero_false {O : Type} (iv : State) (v : View Bytes State O) :
    ¬ BinCombinedMerkleCollision.Coll iv 0 v := by
  have hb (a : Bytes) (t : AspisV8PairedCommitment.Table Bytes State) (s : State) :
      ¬ AllAddressCollision.bad iv BinRawByteCollisionTargets.pred 0 a t s := by
    rintro ⟨⟨cover, hlt, _⟩, _⟩
    omega
  change ¬ FS.hitsBad _ FS.emptyTable v.1
  generalize v.1 = log
  generalize FS.emptyTable = t
  induction log generalizing t with
  | nil => simp only [FS.hitsBad, not_false_eq_true]
  | cons av rest ih =>
    simp only [FS.hitsBad]
    exact fun h => h.elim (fun h => hb av.1 t av.2 h.2) (ih _)

def invalidInput (x : AspisRR.Public) : Input :=
  { statement := x, stored := [], proof := fun _ => .payload ⟨[], by simp⟩ }

def ivSqueeze : Bytes :=
  (FS2.Duplex.squeezeA SelectedTranscriptParams.params SelectedTranscriptParams.params.iv).toBytes

theorem invalid_zero_eval (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : AspisRR.Public) :
    (eval H (AspisR33.chainR33 (AspisR33.pr D) [] H x (invalidInput x).proof 0).toProgram).1 =
      [(ivSqueeze, H ivSqueeze)] := by
  change (eval H (LiteralByteSampler.samp 0 (FS.emptyPrefix x)
    (.payload ⟨[], by simp⟩)).toProgram).1 = _
  rw [LiteralByteSampler.eval_eq]
  rfl

theorem invalid_verifier_reads (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : AspisRR.Public) :
    ivSqueeze ∈ (eval H (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep (invalidInput x))).1.map Prod.fst := by
  unfold AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  apply List.mem_map.mpr
  refine ⟨(ivSqueeze, H ivSqueeze), List.mem_append_left _ ?_, rfl⟩
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  change (ivSqueeze, H ivSqueeze) ∈
    (eval H (AspisR33.chainR33 (AspisR33.pr D) [] H x (invalidInput x).proof 0).toProgram).1
  rw [invalid_zero_eval]
  exact List.mem_singleton_self _

/-- A counterexample family for any two different public byte strings. Neither
input is assumed accepted, precisely as in the original residual. -/
theorem statementBoundChain_zero_counterexample (D : LiteralByteProtocol.Decoder)
    (isT : Bytes → Prop) (iv : State) (x y : AspisRR.Public)
    (hne : x.pubBytes ≠ y.pubBytes) (hT : isT ivSqueeze) :
    ¬ AspisRR.RealReuseKS.StatementBoundChain D isT iv 0 := by
  intro h
  exact coll_zero_false iv _ (h (fun _ => iv) (invalidInput x) (invalidInput y) hne
    ivSqueeze hT (invalid_verifier_reads D _ x) (invalid_verifier_reads D _ y))

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.coll_zero_false
#print axioms AspisRR.BlitzB2a.coll_zero_false
#check AspisRR.BlitzB2a.invalid_zero_eval
#print axioms AspisRR.BlitzB2a.invalid_zero_eval
#check AspisRR.BlitzB2a.invalid_verifier_reads
#print axioms AspisRR.BlitzB2a.invalid_verifier_reads
#check AspisRR.BlitzB2a.statementBoundChain_zero_counterexample
#print axioms AspisRR.BlitzB2a.statementBoundChain_zero_counterexample
