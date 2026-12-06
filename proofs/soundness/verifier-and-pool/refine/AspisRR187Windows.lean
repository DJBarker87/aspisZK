import AspisRR186End

/-! Round 187, item 1: the distinct-window budget of a captured suffix log.
Every statement is on the log of a model program, with no premise on what the
adversary submits or queries; the only parameter is the adversary's own
compression budget `C_H`, which is a work budget. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round187
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- SHA-256 compression calls charged to every read of a log. -/
def compSum (log : List (Bytes × State)) : Nat :=
  (log.map (fun av => Round132.compressionCalls av.1.length)).sum

theorem compSum_append (a b : List (Bytes × State)) :
    compSum (a ++ b) = compSum a + compSum b := by
  simp [compSum]

theorem compSum_cons (av : Bytes × State) (log : List (Bytes × State)) :
    compSum (av :: log) = Round132.compressionCalls av.1.length + compSum log := by
  simp [compSum]

/-- Every window of a read lies in one of the at most `64 * compressionCalls`
offsets; the count is charged to all reads, cached or not. -/
theorem W_inputReads_le (log : List (Bytes × State)) :
    Round133.W (Round167.inputReads log) ≤ 64 * compSum log := by
  induction log with
  | nil => simp [Round133.W, Round167.inputReads, compSum]
  | cons av log ih =>
    have h := Round132.windows_le_compressions av.1.length
    simp only [Round133.W, Round167.inputReads, Round133.QueryOrigin, Round80.NonHonest,
      List.map_cons, List.filter_cons, compSum_cons] at ih ⊢
    simp only [true_or, decide_true, ite_true, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The distinct-window count of any log is at most 64 windows per compression
call of the log (round 178's `distinctW_le_issuedW` with round 132's width bound). -/
theorem distinctW_le_compressions (log : List (Bytes × State)) :
    Round178.distinctW log ≤ 64 * compSum log :=
  (Round178.distinctW_le_issuedW log).trans (W_inputReads_le log)

/-- Compression calls of the terminal verifier's log: round 133's `C_V`. -/
theorem verifier_compSum (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) :
    compSum (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 i)).1 ≤ Round133.C_V :=
  Round133.verifier_compressions D i.stored H i.statement i.proof

/-- The terminal suffix of an arbitrary adversary continuation: the adversary
program `A` (any oracle program after the two honest calls) returns the input
it submits, and the terminal verifier then reads. -/
def advSuffix (A : Reply → Reply → Program Bytes State Input) (D : LiteralByteProtocol.Decoder)
    (l r : Reply) : Program Bytes State Bool :=
  bind (A l r) fun i => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 i

/-- Window budget of the arbitrary-adversary suffix: with the adversary's reads
costing at most `C_H` compression calls on every oracle, the distinct-window
count of the whole captured suffix log (adversary and verifier) is at most
`64 * (C_H + C_V)`. -/
theorem adv_suffix_windows (A : Reply → Reply → Program Bytes State Input)
    (D : LiteralByteProtocol.Decoder) (C_H : Nat)
    (hash : ∀ l r H, compSum (eval H (A l r)).1 ≤ C_H) (l r : Reply) (H : Bytes → State) :
    Round178.distinctW (eval H (advSuffix A D l r)).1 ≤ 64 * (C_H + Round133.C_V) := by
  refine (distinctW_le_compressions _).trans ?_
  apply Nat.mul_le_mul_left
  simp only [advSuffix, eval_bind, compSum_append]
  exact Nat.add_le_add (hash l r H) (verifier_compSum D H _)

/-- The END suffix `endSuffix f D` is `advSuffix` for the adversary that reads
the probe address once. Its window budget: the probe's compression calls plus
`C_V`. -/
theorem end_suffix_compSum (f : Input) (D : LiteralByteProtocol.Decoder) (l r : Reply)
    (H : Bytes → State) :
    compSum (eval H (Round180.endSuffix f D l r)).1 ≤
      Round132.compressionCalls Round168.Fixed.probe.length + Round133.C_V := by
  simp only [Round180.endSuffix, eval, compSum_cons]
  exact Nat.add_le_add_left (verifier_compSum D H _) _

theorem end_suffix_windows (f : Input) (D : LiteralByteProtocol.Decoder) (l r : Reply)
    (H : Bytes → State) :
    Round178.distinctW (eval H (Round180.endSuffix f D l r)).1 ≤
      64 * (Round132.compressionCalls Round168.Fixed.probe.length + Round133.C_V) :=
  (distinctW_le_compressions _).trans (Nat.mul_le_mul_left _ (end_suffix_compSum f D l r H))

end AspisRR.Round187
end
