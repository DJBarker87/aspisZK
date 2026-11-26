import AspisRRSalt147Installed

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt147
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146

/-- A pure name for the retained result, with every dependent payload evaluated
in execution order. No oracle history is passed to the payload or verdict. -/
def builtAt {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (H : Bytes → State) : Built :=
  let p := D.privateInput m.val k.val
  let t0 := installedTrace 0 (D.pay m.val k.val p 0 []) (saltsAt v m k 0) H
  let t1 := installedTrace 1 (D.pay m.val k.val p 1 [t0.tree.2]) (saltsAt v m k 1) H
  let cs := (eval H (receivedTranscript (D.transcript m.val k.val p t0.tree.2 t1.tree.2))).2
  let t2 := installedTrace 2 (D.pay m.val k.val p 2 ([t0.tree.2,t1.tree.2] ++ cs))
    (saltsAt v m k 2) H
  ⟨t0,t1,cs,t2⟩

def attemptAt {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (H : Bytes → State) : AttemptTrace :=
  let p := D.privateInput m.val k.val
  match D.early p with
  | none => ⟨none,none⟩
  | some false => ⟨some false,none⟩
  | some true => let b := builtAt D v m k H
                 ⟨D.accept p b.received,some b⟩

/-- Squeeze queries are outside the global derivation inventory. -/
theorem global_transcript {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (H : Bytes → State)
    (p : Program State State Unit) :
    eval (installed D s v H) (receivedTranscript p) = eval H (receivedTranscript p) := by
  have agree (st : State) : installed D s v H (bytes st ++ [1]) = H (bytes st ++ [1]) := by
    have ne (j : Coord n) : derivAddress (inventoryData D) s j ≠ bytes st ++ [1] := by
      intro eq
      have len := congrArg List.length eq
      simp [derivAddress, derivAll, derivA, inventoryData, addrR, Round121.saltFrame,
        AspisRR.Round123.salt_domain, Round84.privateTag, Round121.le32, bytes_length] at len
    simp only [installed, complete, Round102.install_outside _ _ _ _ ne,
      emptyTable, Option.getD_none]
  induction p with
  | done u => rfl
  | ask st next ih => simp only [receivedTranscript, eval, agree, eval_bind, ih]

/-- The whole actual attempt, including its early error/rejection branches,
has exactly the retained result computed by the named ordered materialisation. -/
theorem global_attempt {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s) (v : Values n)
    (m : Fin n) (k : Fin 8) (H : Bytes → State) :
    (eval (installed D s v H) (attempt D m.val (tapeOf s m.val) k.val)).2 =
      attemptAt D v m k H := by
  cases he : D.early (D.privateInput m.val k.val) with
  | none => simp only [attempt, attemptCore, he, eval, attemptAt]
  | some b => cases b <;>
      simp only [attempt, attemptCore, he, eval_bind, eval, global_family D s distinct,
        global_transcript, attemptAt, builtAt]

#print axioms global_transcript
#print axioms global_attempt
end AspisRR.RoundSalt147
end
