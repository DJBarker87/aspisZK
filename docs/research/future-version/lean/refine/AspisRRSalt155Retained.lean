import AspisRRSalt155Slots
import AspisRRSalt154History
import AspisRRSalt153Indexed

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt155
open AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt153 AspisRR.RoundSalt154

def FamilyExact (f : Fin 3) (H : Bytes → State) (t : FamilyTrace) : Prop :=
  t.tree = eval H (program nodeC (famAddr f.val t.payload
    (fun j => t.salts[j]?.getD 0)) 18 0)

def retainedFamilyBody (derive : Program Bytes State (List State)) (pay : Nat → Bytes)
    (build : (Nat → Bytes) → List State → Program Bytes State State) :
    Program Bytes State FamilyTrace :=
  bind derive fun salts => retainTree salts pay (build pay salts)

/-- Constructor proof checked before the concrete family program is supplied. -/
theorem retained_family_constructor (derive : Program Bytes State (List State))
    (pay : Nat → Bytes)
    (build : (Nat → Bytes) → List State → Program Bytes State State) (H : Bytes → State) :
    let t := (eval H (retainedFamilyBody derive pay build)).2
    t.tree = eval H (build t.payload t.salts) := by
  simp only [retainedFamilyBody, retainTree, eval_bind, Round87.capture_eval, eval]

theorem family_body_equation (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) (pay : Nat → Bytes) :
    family P m s k f pay = retainedFamilyBody (readList (famInputs P m s k f)) pay
      (fun p salts => program nodeC (famAddr f.val p (fun j => salts[j]?.getD 0)) 18 0) := by
  delta family retainedFamilyBody
  rfl

theorem executed_family_exact (P : PubData) (m : Nat) (s : CallSeeds)
    (k : Nat) (f : Fin 3) (pay : Nat → Bytes) (H : Bytes → State) :
    FamilyExact f H (eval H (family P m s k f pay)).2 :=
  Eq.mpr (congrArg (fun p => FamilyExact f H (eval H p).2)
    (family_body_equation P m s k f pay))
    (retained_family_constructor (readList (famInputs P m s k f)) pay
      (fun p salts => program nodeC (famAddr f.val p (fun j => salts[j]?.getD 0)) 18 0) H)

def BuiltExact (H : Bytes → State) (b : Built) : Prop :=
  FamilyExact 0 H b.first ∧ FamilyExact 1 H b.second ∧ FamilyExact 2 H b.folded

/-- Generic attempt constructor: completion retains the actual three builds. -/
theorem attempt_constructor_exact (early : Option Bool) (accept : List State → Option Bool)
    (pay : Nat → List State → Nat → Bytes)
    (transcript : State → State → Program State State Unit)
    (fam : Fin 3 → (Nat → Bytes) → Program Bytes State FamilyTrace)
    (H : Bytes → State) (exactFamily : ∀ f p, FamilyExact f H (eval H (fam f p)).2)
    (b : Built)
    (completed : (eval H (attemptCore early accept pay transcript fam)).2.built = some b) :
    BuiltExact H b := by
  cases early with
  | none => simp only [attemptCore, eval] at completed; cases completed
  | some v => cases v with
    | false => simp only [attemptCore, eval] at completed; cases completed
    | true =>
      simp only [attemptCore, eval_bind, eval] at completed
      have eq := Option.some.inj completed
      subst b
      exact ⟨exactFamily _ _,exactFamily _ _,exactFamily _ _⟩

theorem attempt_body_equation {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) :
    attempt D m s k = attemptCore (D.early (D.privateInput m k))
      (D.accept (D.privateInput m k)) (D.pay m k (D.privateInput m k))
      (D.transcript m k (D.privateInput m k)) (family D.P m s k) := by
  delta attempt
  rfl

theorem completed_attempt_exact {Private : Type} (D : OrderedData Private)
    (m : Nat) (s : CallSeeds) (k : Nat) (H : Bytes → State) (b : Built)
    (completed : (eval H (attempt D m s k)).2.built = some b) : BuiltExact H b :=
  attempt_constructor_exact _ _ _ _ _ H
    (fun f p => executed_family_exact D.P m s k f p H) b
    (Eq.mp (congrArg (fun p => (eval H p).2.built = some b)
      (attempt_body_equation D m s k)) completed)

theorem family_at_exact (H : Bytes → State) (b : Built) (exactBuilt : BuiltExact H b)
    (f : Fin 3) : FamilyExact f H (familyAt b f) := by
  fin_cases f <;> simp only [familyAt, ite_true, ite_false] <;>
    first | exact exactBuilt.1 | exact exactBuilt.2.1 | exact exactBuilt.2.2

/-- The antecedents select a completed attempt in the returned END history.
No detached legacy visit list, injectivity or publication premise is used. -/
theorem history_opening_label {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder)
    (t : AttemptTrace) (b : Built) (f : Fin 3) (i : Fin 262144)
    (entered : (k.val,t) ∈ (eval H (historyEnd D s m post dec)).2.1.attempts)
    (completed : t.built = some b) :
    (opening f (familyAt b f) i).label = (indexedLeaf m.val k.val f H b i.val).label := by
  have enteredCall := Eq.mp (congrArg (fun attempts => (k.val,t) ∈ attempts)
    (history_attempts_at D s m H post dec)) entered
  have actual := executed_attempt (attempt D m.val (tapeOf s m.val)) H 7 0 k.val t enteredCall
  have exactBuilt := completed_attempt_exact D m.val (tapeOf s m.val) k.val H b
    (actual ▸ completed)
  exact opening_label_from_tree f (familyAt b f) H (family_at_exact H b exactBuilt f) i

#print axioms retained_family_constructor
#print axioms family_body_equation
#print axioms executed_family_exact
#print axioms attempt_constructor_exact
#print axioms attempt_body_equation
#print axioms completed_attempt_exact
#print axioms family_at_exact
#print axioms history_opening_label
end AspisRR.RoundSalt155
end
