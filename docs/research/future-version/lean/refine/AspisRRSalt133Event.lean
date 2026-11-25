import AspisRRSalt131Alias
import AspisRR164Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt133
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt17 AspisRR.RoundSalt131
attribute [local instance] Classical.propDecidable

/-- Read every reserved address after the END observation, retaining both. -/
def readVector : (n : Nat) → (Fin n → Bytes) → Program Bytes State (Fin n → State)
  | 0, _ => .done (fun i => Fin.elim0 i)
  | n+1, a => .ask (a 0) fun v => bind (readVector n (fun i => a i.succ))
      fun vs => .done (Fin.cons v vs)

theorem readVector_eval (n : Nat) (a : Fin n → Bytes) (H : Bytes → State) :
    (eval H (readVector n a)).2 = H ∘ a := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [readVector, eval, eval_bind, ih, List.append_nil]
    funext i
    exact Fin.cases rfl (fun j => rfl) i

def extendedEnd {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8*n) → NZ) :=
  bind (Round104.materialize (genR3 D (tapeOf t) C dec)) fun z =>
    bind (readVector _ (derivAddress D t)) fun values => .done (z, values)

/-- The lazy END experiment augmented with the derivation answers has the
exact pre-sampling law, including arbitrary events on both outputs. -/
theorem extended_event_law {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t)
    (E : Round56.Observation → (Fin (Fintype.card (DerivIndex n)) → State) → Prop) :
    lazyMean (extendedEnd D C dec t) emptyTable
      (fun r => if E r.2.1 r.2.2 then (1:ℚ) else 0) =
    mean (fun values => lazyMean (extendedEnd D C dec t)
      (Round102.install (derivAddress D t) values emptyTable)
      (fun r => if E r.2.1 r.2.2 then (1:ℚ) else 0)) := by
  exact Round102.presample_distinct (derivAddress D t) (derivation_inputs_distinct D t ht)
    _ emptyTable (fun _ => rfl) _

#print axioms readVector_eval
#print axioms extended_event_law
end AspisRR.RoundSalt133
end
