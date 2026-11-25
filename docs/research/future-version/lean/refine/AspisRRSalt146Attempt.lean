import AspisRRSalt146Family

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt146
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt143 AspisRR.RoundSalt145

structure Built where
  first : FamilyTrace
  second : FamilyTrace
  received : List State
  folded : FamilyTrace

structure AttemptTrace where
  verdict : Option Bool
  built : Option Built

/-- The third root and the received squeezes are retained before the verdict. -/
def attemptCore (early : Option Bool) (accept : List State → Option Bool)
    (pay : Nat → List State → Nat → Bytes)
    (transcript : State → State → Program State State Unit)
    (fam : Fin 3 → (Nat → Bytes) → Program Bytes State FamilyTrace) :
    Program Bytes State AttemptTrace :=
  match early with
  | none => .done ⟨none,none⟩
  | some false => .done ⟨some false,none⟩
  | some true =>
      bind (fam 0 (pay 0 [])) fun t0 =>
      bind (fam 1 (pay 1 [t0.tree.2])) fun t1 =>
      bind (receivedTranscript (transcript t0.tree.2 t1.tree.2)) fun cs =>
      bind (fam 2 (pay 2 ([t0.tree.2,t1.tree.2] ++ cs))) fun t2 =>
      .done ⟨accept cs,some ⟨t0,t1,cs,t2⟩⟩

def plainCore (early : Option Bool) (accept : List State → Option Bool)
    (pay : Nat → List State → Nat → Bytes)
    (transcript : State → State → Program State State Unit)
    (fam : Fin 3 → (Nat → Bytes) → Program Bytes State State) :
    Program Bytes State (Option Bool) :=
  match early with
  | none => .done none
  | some false => .done (some false)
  | some true =>
      bind (fam 0 (pay 0 [])) fun r0 =>
      bind (fam 1 (pay 1 [r0])) fun r1 =>
      bind (receivedTranscript (transcript r0 r1)) fun cs =>
      bind (fam 2 (pay 2 ([r0,r1] ++ cs))) fun _ => .done (accept cs)

def projectAttemptView (v : View Bytes State AttemptTrace) : View Bytes State (Option Bool) :=
  (v.1,v.2.verdict)

private theorem core_projection (H : Bytes → State) (early : Option Bool)
    (accept : List State → Option Bool) (pay : Nat → List State → Nat → Bytes)
    (transcript : State → State → Program State State Unit)
    (fam : Fin 3 → (Nat → Bytes) → Program Bytes State FamilyTrace)
    (plain : Fin 3 → (Nat → Bytes) → Program Bytes State State)
    (hf : ∀ f p, projectFamilyView (eval H (fam f p)) = eval H (plain f p)) :
    projectAttemptView (eval H (attemptCore early accept pay transcript fam)) =
      eval H (plainCore early accept pay transcript plain) := by
  have logs (f) (p) := congrArg Prod.fst (hf f p)
  have roots (f) (p) := congrArg Prod.snd (hf f p)
  dsimp only [projectFamilyView] at logs roots
  cases early with
  | none => rfl
  | some b => cases b <;>
      simp only [attemptCore, plainCore, projectAttemptView, eval_bind, eval, logs, roots]

def attempt {Private : Type} (D : OrderedData Private) (m : Nat) (s : CallSeeds)
    (k : Nat) : Program Bytes State AttemptTrace :=
  let p := D.privateInput m k
  attemptCore (D.early p) (D.accept p) (D.pay m k p) (D.transcript m k p)
    (family D.P m s k)

theorem attempt_projection {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) (H : Bytes → State) :
    projectAttemptView (eval H (attempt D m s k)) =
      eval H (orderedAttempt D.P D.privateInput D.early D.accept D.pay D.transcript m s k) :=
  core_projection H _ _ _ _ _ _ (fun f p => family_projection D.P m s k f p H)

/-- The plan chooses positions using public roots and received answers only. -/
abbrev ShowPlan := Nat → Nat → List State → Fin 3 → List (Fin 262144)

structure AttemptReplay where
  verdict : Option Bool
  families : Option ((State × List Opening) × (State × List Opening) ×
    List State × (State × List Opening))

def attemptReplay (shown : ShowPlan) (m k : Nat) (v : AttemptTrace) : AttemptReplay :=
  ⟨v.verdict, v.built.map fun b =>
    let rootsAndAnswers := [b.first.tree.2,b.second.tree.2,b.folded.tree.2] ++ b.received
    (familyReplay 0 (shown m k rootsAndAnswers 0) b.first,
     familyReplay 1 (shown m k rootsAndAnswers 1) b.second,
     b.received,
     familyReplay 2 (shown m k rootsAndAnswers 2) b.folded)⟩

#print axioms attempt_projection
end AspisRR.RoundSalt146
end
