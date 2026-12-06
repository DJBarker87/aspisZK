import AspisRR23Observers

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
attribute [local instance] Classical.propDecidable
open AspisRR.Fixed
/-- Whole call, including rejected work; programming is covered by S2. -/
def S6PrimeFixed (S : (Simulator Tape)) (scope : (ScopeObserver Tape)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.log, av.1 ∈ scope x h ow.1

/-- Guesses are fixed BEFORE the call. Public nonce/digest metadata is not
claimed unpredictable. Both private draws and received answers are included.
The source law must charge prior cache hits, guesses and aliases explicitly. -/
def DrawHit (d : Draws) (guesses : Finset Bytes) : Prop :=
  (∃ label ∈ d.labels, label ∈ guesses) ∨
    (∃ root ∈ d.roots, bytes root ∈ guesses)

/-- Certified reachable histories share S1's domain. The finite inventory
covers the table, recorded inputs/outputs AND independently supplied pre-call
knowledge. Arbitrary histories retain an explicit conservative outside charge. -/
def DrawsFresh (S : (Simulator Tape)) (drawn : (DrawsObserver Tape))
    (reachable : History → Prop) (inventory : History → PriorInventory)
    (externalKnowledge : History → Finset Bytes)
    (charge outsideCharge : History → ℚ) : Prop :=
  (∀ h, reachable h → HistoryInvariant inventory externalKnowledge h) ∧
  ∀ x h, 0 ≤ charge h ∧ 0 ≤ outsideCharge h ∧
    probability (S x h) (fun r => DrawHit (drawn x h r) (inventory h).knowledge) ≤
      if reachable h ∧ HistoryInvariant inventory externalKnowledge h
      then charge h else outsideCharge h

/-- Same public metadata, local randomness and received answers: changing
prior history cannot change provenance. This is NOT inferred from final log. -/
def DrawsCausal (S : Simulator Tape) (source : SourceObserver Tape)
    (drawn : DrawsObserver Tape) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ h' ow',
    ow' ∈ S x h' → 0 < ow'.2 →
    (source x h ow.1).coins = (source x h' ow'.1).coins →
    (source x h ow.1).answers = (source x h' ow'.1).answers →
    (source x h ow.1).draws.pubData = (source x h' ow'.1).draws.pubData →
    drawn x h ow.1 = drawn x h' ow'.1

def S2PlusFixed (S : (Simulator Tape))
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : (OpenedObserver Tape)) (trace : (CompletionObserver Tape)) : Prop :=
  S2Plus S spec opened trace 22 3

def PoleSetBoundFixed {K : Type} (poles : PoleObserver K) : Prop :=
  ∀ x w h lambda, AspisR1.LiteralProtocol.relation x w →
    (poles w h lambda).card ≤ 856

def PoleAfterCommitFixed (S : (Simulator Tape))
    (pole commit : (ChronologyObserver Tape)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ i av,
    ow.1.log[i]? = some av → i ∈ pole x h ow.1 →
      ∃ j, j < i ∧ j ∈ commit x h ow.1

def S4Fixed (S : (Simulator Tape)) (c : Nat) (publication : (PublicationObserver Tape)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ow.1.log.length ≤ c ∧ publication x h ow.1 = ow.1.reply

def SourcePathsFixed (S : (Simulator Tape)) (drawn : (DrawsObserver Tape))
    (path : (PathsObserver Tape)) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ H,
    (∀ av ∈ h.log ++ ow.1.log, av.2 = H av.1) →
    ∀ i av root suffixes,
      ow.1.log[i]? = some av → path x h ow.1 i = some (root,suffixes) →
      root ∈ (drawn x h ow.1).roots ∧
      AspisRR.OriginPath.Recorded H (h.log ++ ow.1.log.take i) x.pubBytes root suffixes ∧
      av.1.take 32 = bytes (AspisRR.OriginPath.state H x.pubBytes root suffixes)

def DecoderPathsFixed (H : Bytes → State) (log : List (Bytes × State))
    (h : History) (call : (JointCall Tape)) (path : PathAnnotation)
    (final : (FinalObserver Tape)) : Prop :=
  AspisRR.Obligations.DecoderPaths H log h call.toCallRecord (final call).target (final call).roots path
    (fun i => i ∈ (final call).selected)

end AspisRR.Repaired
end
