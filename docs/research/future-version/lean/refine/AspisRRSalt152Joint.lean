import AspisRRSalt152Fields

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt152
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt149 AspisRR.RoundSalt151
attribute [local irreducible] endObservation forcedBuild

private def collect {A : Type} : {r : Nat} →
    (Fin r → Program Bytes State A) → Program Bytes State (Fin r → A)
  | 0, _ => .done Fin.elim0
  | r+1, p => bind (p 0) fun a =>
      bind (collect (fun j : Fin r => p j.succ)) fun rest => .done (Fin.cons a rest)

private theorem collect_at {A : Type} (r : Nat) (p : Fin r → Program Bytes State A)
    (H : Bytes → State) :
    (eval H (collect p)).2 = fun j => (eval H (p j)).2 := by
  induction r with
  | zero => funext j; exact Fin.elim0 j
  | succ r ih =>
    simp only [collect,eval_bind,eval,ih]
    funext j
    exact Fin.cases rfl (fun _ => rfl) j

abbrev JointObservation := (Fin 8 → Built) × ((Exit × View Bytes State Input) × Run)

def selected (e : JointObservation) (k : Fin 8) : Observation × Run :=
  ((e.1 k,e.2.1),e.2.2)

private def joined (p : Program Bytes State (Observation × Run))
    (ps : Fin 8 → Program Bytes State Built) : Program Bytes State JointObservation :=
  bind p fun e => bind (collect ps) fun bs => .done (bs,e.1.2,e.2)

private theorem joined_at (p : Program Bytes State (Observation × Run))
    (ps : Fin 8 → Program Bytes State Built) (H : Bytes → State) :
    (eval H (joined p ps)).2 =
      ((fun k => (eval H (ps k)).2),(eval H p).2.1.2,(eval H p).2.2) := by
  simp only [joined,eval_bind,collect_at,eval]

/-- A common oracle experiment for all selected coordinates of ONE call.
The actual END prefix executes once; the eight diagnostics follow it. -/
def jointEnd {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    Program Bytes State JointObservation :=
  joined (endObservation D s m 0 post dec)
    (fun k : Fin 8 => forcedBuild D m.val (tapeOf s m.val) k.val)

/-- Every diagnostic marginal on this single shared oracle is the local END
diagnostic, for every completion. No independence of the marginals is claimed. -/
theorem joint_selected_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    selected (eval H (jointEnd D s m post dec)).2 k =
      (eval H (endObservation D s m k post dec)).2 := by
  rw [jointEnd,joined_at]
  dsimp only [selected]
  have old := end_diagnostic_fields D s m 0 H post dec
  have current := end_diagnostic_fields D s m k H post dec
  have runs := (end_prefix_at D s m 0 H post dec).1.trans
    (end_prefix_at D s m k H post dec).1.symm
  generalize h0 : eval H (endObservation D s m 0 post dec) = e0 at old runs ⊢
  generalize hk : eval H (endObservation D s m k post dec) = ek at current runs ⊢
  generalize hb : eval H (forcedBuild D m.val (tapeOf s m.val) k.val) = b at current ⊢
  apply Prod.ext
  · apply Prod.ext
    · exact (congrArg Prod.fst current).symm
    · exact (congrArg Prod.snd old).trans (congrArg Prod.snd current).symm
  · exact runs

#print axioms joint_selected_at
end AspisRR.RoundSalt152
end
