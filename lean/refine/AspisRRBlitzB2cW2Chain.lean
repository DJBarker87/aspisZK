import AspisRRBlitzB2cW2Prefix

/-! A single-verifier read-set residual. K may be the programmed oracle; H is
the actual lane oracle. No equality of the two oracles is presumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2cW2
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.BlitzB2c AspisRR.RealCaseR AspisRR.Round116.CachedScanner
open OraclePortStoredExperimentC4 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

/-- The query-chain grammar, excluding Merkle leaf and node reads. -/
def QueryRead (a : Bytes) : Prop :=
  (∃ x : AspisRR.Public, AspisRR.Round84.Frame x .opening a) ∨
  (∃ s, a = Fixed.advanceInput s) ∨ (∃ s, a = Fixed.challengeInput s)

/-- OPEN, coupling/provider owner: projection of ONE verifier execution's query
reads survives in the plain lane. This says nothing about inventory or success. -/
def VerifierQueryReadResidual (verifierLog laneLog : List (Bytes × State)) : Prop :=
  ∀ av ∈ verifierLog, QueryRead av.1 → av ∈ laneLog

theorem receipt_of_query_reads {O O' : Type}
    (source : View Bytes State O) (lane : View Bytes State O')
    (a : Bytes) (ss bs : Fin 8 → State) (x : AspisRR.Public)
    (frame : AspisRR.Round84.Frame x .opening a)
    (receipt : ChainReceipt a ss bs source)
    (survives : VerifierQueryReadResidual source.1 lane.1) :
    ChainReceipt a ss bs lane := by
  refine ⟨survives _ receipt.1 (Or.inl ⟨x, frame⟩), ?_, ?_⟩
  · intro i
    exact survives _ (receipt.2.1 i) (Or.inr (Or.inl ⟨_, rfl⟩))
  · intro i
    exact survives _ (receipt.2.2 i) (Or.inr (Or.inr ⟨_, rfl⟩))

/-- Second approach to chain transport: derive the entire receipt from a filter
on the accepted verifier's own reads, even when it used a programmed oracle K. -/
theorem accepted_chain_on_lane {O : Type} (D : LiteralByteProtocol.Decoder)
    (P : Prover) (K : Bytes → State) (lane : View Bytes State O)
    (accepted : (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (survives : VerifierQueryReadResidual
      (eval K (AspisR33.HitMass.original D (decision separatedNode) P)).1 lane.1) :
    ∃ (x : AspisRR.Public) (a : Bytes), AspisRR.Round84.Frame x .opening a ∧
      ChainReceipt a (fun i => AspisRR.Round102.chainState K a i.val)
        (fun i => K (Fixed.challengeInput (AspisRR.Round102.chainState K a i.val))) lane := by
  obtain ⟨x, a, frame, receipt, _⟩ := accepted_query_frame D P K accepted
  exact ⟨x, a, frame, receipt_of_query_reads _ lane a _ _ x frame receipt survives⟩

/-- No additional transport of the state values is necessary: the plain lane's
consistency forces all eight states to agree with its own oracle H. -/
theorem receipt_states_on_lane {O : Type} (H : Bytes → State)
    (lane : View Bytes State O) (a : Bytes) (ss bs : Fin 8 → State)
    (consistent : ∀ av ∈ lane.1, av.2 = H av.1)
    (receipt : ChainReceipt a ss bs lane) :
    (∀ i, ss i = AspisRR.Round102.chainState H a i.val) ∧
    (∀ i, bs i = H (Fixed.challengeInput (AspisRR.Round102.chainState H a i.val))) := by
  have states : ∀ n (hn : n < 8), ss ⟨n, hn⟩ = AspisRR.Round102.chainState H a n := by
    intro n
    induction n with
    | zero => intro hn; exact consistent _ receipt.1
    | succ n ih =>
      intro hn
      have step := consistent _ (receipt.2.1 ⟨n, by omega⟩)
      change ss ⟨n+1, hn⟩ = H (Fixed.advanceInput (ss ⟨n, by omega⟩)) at step
      rw [step, ih]
      rfl
  refine ⟨fun i => states i.val i.isLt, ?_⟩
  intro i
  have block := consistent _ (receipt.2.2 i)
  rwa [states i.val i.isLt] at block

#check @receipt_of_query_reads
#print axioms receipt_of_query_reads
#check @accepted_chain_on_lane
#print axioms accepted_chain_on_lane
#check @receipt_states_on_lane
#print axioms receipt_states_on_lane
#print VerifierQueryReadResidual
end AspisRR.BlitzB2cW2
end
