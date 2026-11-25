import AspisRRSalt146Factor

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt146
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt143 AspisRR.RoundSalt145

/-- Model serialisation of the retained public fields, in their fixed order.
Identification with the pinned wire encoding is a separate obligation. -/
def openingBytes (o : Opening) : Bytes :=
  o.leafInput ++ bytes o.label ++ o.siblings.flatMap bytes

def familyBytes (f : State × List Opening) : Bytes :=
  bytes f.1 ++ f.2.flatMap openingBytes

def replayBytes (r : Option AttemptReplay) : Bytes :=
  r.elim [] fun a => a.families.elim [] fun b =>
    familyBytes b.1 ++ familyBytes b.2.1 ++ b.2.2.1.flatMap bytes ++ familyBytes b.2.2.2

/-- A concrete position plan: two openings from each family. -/
def exampleShown : ShowPlan := fun _ _ _ _ => [0,1]

/-- A nonconstant public serialiser: every retained root and opening is used. -/
def exampleG (base : Input) (_ : Nat) (r : Option AttemptReplay) : Input :=
  {base with stored := replayBytes r}

/-- Three height-18 families, root-dependent adaptive squeezes and folded
payloads, private-input acceptance, and the existing eight-attempt mechanism.
This data does not assert any indexed consumer or terminal premise. -/
def exampleCore (base : Input) : OrderedData Unit :=
  { P := ⟨fun _ _ => 0,fun _ _ => 0⟩
    publicInput := fun _ => base.statement
    privateInput := fun _ _ => ()
    early := fun _ => some true
    accept := fun _ cs => some (!cs.isEmpty)
    pay := fun _ _ _ f cs _ => if f = 2 then cs.flatMap bytes else []
    transcript := fun _ _ _ r0 r1 => .ask r0 fun _ => .ask r1 fun _ => .done ()
    publish := fun _ _ _ => base }

def exampleData (base : Input) : OrderedData Unit :=
  { (exampleCore base) with
    publish := fun m s v =>
      exampleG base m (replayFromView (exampleCore base) exampleShown m s v) }

private theorem execution_ignores_publisher {Private : Type} (D : OrderedData Private)
    (pub : Nat → CallSeeds → View Bytes State Exit → Input) (m : Nat) (s : CallSeeds) :
    enrichedCall {D with publish := pub} m s = enrichedCall D m s := by
  have ha : attempt {D with publish := pub} = attempt D := by
    funext m s k
    rfl
  unfold enrichedCall
  rw [ha]

private theorem example_execution (base : Input) (m : Nat) (s : CallSeeds) :
    enrichedCall (exampleData base) m s = enrichedCall (exampleCore base) m s :=
  execution_ignores_publisher (exampleCore base) _ m s

/-- The newly named structural publication obligation has a concrete g.
This is only its local data instance, not M3's joint D0 satisfier. -/
theorem example_publish_factors (base : Input) : PublishFactors (exampleData base) exampleShown := by
  refine ⟨exampleG base,fun m s v => ?_⟩
  change exampleG base m (replayFromView (exampleCore base) exampleShown m s v) = _
  unfold replayFromView
  rw [example_execution]

#print axioms example_publish_factors
end AspisRR.RoundSalt146
end
