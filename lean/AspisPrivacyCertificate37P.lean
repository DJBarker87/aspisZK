import AspisRR149Addressing
import AspisRR151Cells
import AspisRR151Path
import ComposeStaged32P
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate37.lean (sha256 4dfab30831888a16): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Certificate pass: the requested PreAny-to-suffix-Hidden inclusion is
false. This file records its smallest read-count witness in both experiments,
and the same obstruction at every reached read of the actual cache-mode call.
It does not instantiate PathCertificate or change the privacy consumer. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate37P
variable (pivot : Fin 10 → Bool)
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false

/- Addresses use the consumer's explicit finite recoding; answers are State
without recoding. An honest cache miss/repeat is MEMO in Round146, rather
than its CACHE (which aborts on a miss). Observers use the ordinary oracle. -/
def code37 {I O : Type} (encode : Bytes → I) :
    Program Bytes State O → AspisRR.Round146.Code I State O
  | .done o => .done o
  | .ask a k => .ask .memo (encode a) (fun b => code37 encode (k b))

def plain37 {I O : Type} (encode : Bytes → I) :
    Program Bytes State O → Program I State O
  | .done o => .done o
  | .ask a k => .ask (encode a) (fun b => plain37 encode (k b))

theorem code_valid37 {I O : Type} (encode : Bytes → I)
    (p : Program Bytes State O) (seen : I → Prop) :
    AspisRR.Round146.Valid (code37 encode p) seen := by
  induction p generalizing seen with
  | done o => exact AspisRR.Round146.valid_done o seen
  | ask a k ih =>
    rw [code37,AspisRR.Round146.valid_memo]
    split_ifs <;> exact fun b => ih b _

theorem code_erase37 {I O : Type} (encode : Bytes → I)
    (p : Program Bytes State O) :
    AspisRR.Round146.erase (code37 encode p) = plain37 encode p := by
  induction p with
  | done o => rfl
  | ask a k ih =>
    simp only [code37,AspisRR.Round146.erase,plain37]
    congr 1
    funext b
    exact ih b

theorem plain_eval37 {I O : Type} (encode : Bytes → I)
    (p : Program Bytes State O) (h : I → State) :
    eval h (plain37 encode p) =
      ((eval (fun a => h (encode a)) p).1.map (fun r => (encode r.1,r.2)),
        (eval (fun a => h (encode a)) p).2) := by
  induction p with
  | done o => rfl
  | ask a k ih => simp only [plain37,eval,ih,List.map_cons]

/-- Plain full-table execution of the actual honest program, including its
ordered read/answer log. This is independent of a proposed fresh-event bridge. -/
theorem honest_plain37 {I C D : Type} (encode : Bytes → I)
    (s : CallInputs21 C D) (store : Store) (h : I → State) :
    AspisRR.Round146.Core.realModes h
      (AspisRR.Round146.emptyCode (code37 encode (honestCallGuarded21 s store)))
      (fun _ => none) 0 =
      ((eval (fun a => h (encode a)) (honestCallGuarded21 s store)).1.map
          (fun r => (encode r.1,r.2)),
        some (eval (fun a => h (encode a)) (honestCallGuarded21 s store)).2) := by
  rw [AspisRR.Round146.plain_modes h _ (code_valid37 encode _ _),
    code_erase37,plain_eval37]

/-- Both libraries' exact-address predicates have literally the same clauses.
This statement does not identify their different execution sample spaces. -/
theorem hidden_encoding37 {I B Pi : Type} [Fintype I] [Fintype B] [Nonempty B]
    (S : Finset I) (det : Pi → I → Option B) (pi : Pi)
    (c : Cache I B) (a : I) :
    Hidden S det pi c a ↔ AspisRR.Round139.Hidden (fun i => i ∈ S) det pi c a := Iff.rfl

def prefixQuery37 {I B Pi : Type} (a : I) : TwoPhase I B Pi Unit 1 0 where
  before := .ask .base a (fun _ => .done ())
  after := fun _ _ => .done false

theorem prefix_contains37 {I B : Type} [Fintype I] [Fintype B] [Nonempty B]
    (a : I) (h : I → B) :
    a ∈ firstSet (.ask .base a (fun _ : B => .done ())) h := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,by simp [firstCache,eager,PrivacyGame.Chain.complete]⟩

/-- A single prefix query suffices at ANY reached nonshared read. In
particular the zero-length suffix cannot witness Hit, for any det. -/
theorem reached_read_separation37 {I B Pi PC : Type}
    [Fintype I] [Fintype B] [Nonempty B] [Fintype Pi] {N : Nat}
    (S : Finset I) (p : PC → Tree I B Pi N) (det : Pi → I → Option B)
    (x : Space I B PC N) (a : I) (read : a ∈ (freshRun S p x).reads) :
    PreAny S p (prefixQuery37 a) x ∧ ¬Hit S p det (prefixQuery37 a) x := by
  constructor
  · exact ⟨a,read,prefix_contains37 a x.1⟩
  · exact fun h => h

/-- Specialization to the requested cache-mode translation, hence also to
inputs36/instance23 by substituting its CallInputs21 value for s. No observer,
mark, det, store, tape or honest answer is changed by this specialization. -/
theorem honest_call_separation37 {I C D Pi : Type} [Fintype I] [Fintype Pi]
    (S : Finset I) (encode : Bytes → I) (s : CallInputs21 C D) (store : Store)
    (observe : CallResult21 → Pi) (cut : Pi) (N : Nat)
    (det : Pi → I → Option State) (x : Space I State Unit N) (a : I)
    (read : a ∈ (freshRun S (fun _ : Unit =>
      ComposeMemo29P.observationTree29 encode observe cut N (honestCallGuarded21 s store)) x).reads) :
    PreAny S (fun _ : Unit => ComposeMemo29P.observationTree29 encode observe cut N
      (honestCallGuarded21 s store)) (prefixQuery37 a) x ∧
    ¬Hit S (fun _ : Unit => ComposeMemo29P.observationTree29 encode observe cut N
      (honestCallGuarded21 s store)) det (prefixQuery37 a) x :=
  reached_read_separation37 S _ det x a read

/-- The obstruction uses the exact destination event of the landed theorem,
with the honest program and observer explicitly encoded. This applies to
every native cache-mode reached-read witness, not just the small fixture. -/
theorem honest_actual_separation37 {I C D Pi : Type} [Fintype I] [Fintype Pi]
    (S : Finset I) (encode : Bytes → I) (s : CallInputs21 C D) (store : Store)
    (observe : CallResult21 → Pi) (cut : Pi) (N : Nat)
    (det : Pi → I → Option State) (x : Space I State Unit N) (a : I)
    (read : a ∈ (freshRun S (fun _ : Unit =>
      ComposeMemo29P.observationTree29 encode observe cut N (honestCallGuarded21 s store)) x).reads) :
    PreAny S (fun _ : Unit => ComposeMemo29P.observationTree29 encode observe cut N
      (honestCallGuarded21 s store)) (prefixQuery37 a) x ∧
    ¬AspisRR.Round147.HiddenEvent (fun i => i ∈ S)
      (fun o i => det ((o.map observe).getD cut) i)
      (AspisRR.Round146.actual x.1 (.ask a (fun _ => .done ()))
        (code37 encode (honestCallGuarded21 s store))
        (fun _ _ => (.done false : Program I State Bool))) := by
  refine ⟨(honest_call_separation37 S encode s store observe cut N det x a read).1,?_⟩
  simp [AspisRR.Round147.HiddenEvent,AspisRR.Round146.actual,
    AspisRR.Round146.Core.actual,eval]

namespace Minimal
/- One address; one honest ask; one prefix ask; zero suffix asks. Bool is a
nontrivial answer alphabet. Identity encodings and one unused private coin
are used in both experiments. Publication is the actual honest answer. -/
def tree : Tree Unit Bool Bool 1 := .ask .cache () (fun b => .done b)
def family (_ : Unit) := tree
def det (pi : Bool) (_ : Unit) : Option Bool := some pi
def sample : Space Unit Bool Unit 1 := ((fun _ => false),(),fun _ => true)
def observer : TwoPhase Unit Bool Bool Unit 1 0 := prefixQuery37 ()

theorem preany (x : Space Unit Bool Unit 1) : PreAny ∅ family observer x := by
  refine ⟨(),?_,prefix_contains37 () x.1⟩
  simp [freshRun,family,tree,fresh]

theorem no_hit (x : Space Unit Bool Unit 1) : ¬Hit ∅ family det observer x := by
  exact fun h => h

theorem determined (x : Space Unit Bool Unit 1) :
    ¬Hidden ∅ det (freshRun ∅ family x).output (freshRun ∅ family x).cache () := by
  simp [Hidden,det]

/-- Canonical readback of this publication; this is a counterexample fixture,
not a full-leakage replacement for any real-program consumer field. -/
theorem coverage : B1 ∅ tree (fun _ _ => True) det := by
  constructor <;> intros <;> simp_all [tree,det,fresh]

def honest : AspisRR.Round146.Code Unit Bool Bool :=
  .ask .memo () (fun b => .done b)
def pre : Program Unit Bool Unit := .ask () (fun _ => .done ())
def post (_ : Option Bool) (_ : Unit) : Program Unit Bool Bool := .done false
def readback (pi : Option Bool) (_ : Unit) : Option Bool := pi
def shared (_ : Unit) : Prop := False

theorem valid : AspisRR.Round146.Valid honest (fun _ => False) := by
  simp [honest,AspisRR.Round146.valid_memo]

theorem bounded : AspisRR.Round146.Bounded 1 honest := by
  simp [AspisRR.Round146.Bounded,AspisRR.Round146.Core.Bounded,
    AspisRR.Round146.lower,honest]

theorem round_preany (h : Unit → Bool) (u : Nat → Bool) :
    AspisRR.Round146.PreAny (AspisRR.Round139.cache (eval h pre).1)
      shared h u honest := by
  simp [AspisRR.Round146.PreAny,AspisRR.Round146.Core.PreAny,
    AspisRR.Round146.Core.event,AspisRR.Round146.lower,honest,shared,
    pre,eval,AspisRR.Round139.cache,AspisV8PairedCommitment.put]

theorem round_bad (h : Unit → Bool) (u : Nat → Bool) :
    AspisRR.Round146.Bad shared h u pre honest := Or.inr (round_preany h u)

theorem no_actual_hidden (h : Unit → Bool) :
    ¬AspisRR.Round147.HiddenEvent shared readback
      (AspisRR.Round146.actual h pre honest post) := by
  simp [AspisRR.Round147.HiddenEvent,AspisRR.Round146.actual,
    AspisRR.Round146.Core.actual,post,eval]

/-- Replaying the prefix after publication does not repair this witness:
the sole read is determined, so EVERY suffix has empty Hidden event. -/
theorem no_actual_hidden_any_suffix {Z : Type} (h : Unit → Bool)
    (suffix : Option Bool → Unit → Program Unit Bool Z) :
    ¬AspisRR.Round147.HiddenEvent shared readback
      (AspisRR.Round146.actual h pre honest suffix) := by
  simp [AspisRR.Round147.HiddenEvent,AspisRR.Round146.actual,
    AspisRR.Round146.Core.actual,AspisRR.Round146.Core.erase,
    AspisRR.Round146.lower,honest,eval,AspisRR.Round139.Hidden,readback]

/-- A probability transport by inclusion cannot fix the empty suffix: the
left event is certain and the proposed destination event is empty. -/
theorem event_masses :
    mass (uniform : Space Unit Bool Unit 1 → ℚ) (PreAny ∅ family observer) = 1 ∧
    AspisV8R19.OracleResampling.mean (fun h : Unit → Bool =>
      AspisRR.Round146.score (AspisRR.Round147.HiddenEvent shared readback)
        (AspisRR.Round146.actual h pre honest post)) = 0 := by
  constructor
  · simp [mass,preany,uniform]
  · simp [AspisRR.Round146.score,AspisRR.Round146.Core.score,no_actual_hidden,
      AspisV8R19.OracleResampling.mean_const]

theorem inclusion_false :
    ¬(∀ x : Space Unit Bool Unit 1, PreAny ∅ family observer x → Hit ∅ family det observer x) := by
  intro inclusion
  exact no_hit sample (inclusion sample (preany sample))

end Minimal
end PTOP.AspisPrivacyCertificate37P

#print axioms PTOP.AspisPrivacyCertificate37P.honest_plain37
#print axioms PTOP.AspisPrivacyCertificate37P.hidden_encoding37
#print axioms PTOP.AspisPrivacyCertificate37P.honest_call_separation37
#print axioms PTOP.AspisPrivacyCertificate37P.honest_actual_separation37
#print axioms PTOP.AspisPrivacyCertificate37P.Minimal.coverage
#print axioms PTOP.AspisPrivacyCertificate37P.Minimal.valid
#print axioms PTOP.AspisPrivacyCertificate37P.Minimal.bounded
#print axioms PTOP.AspisPrivacyCertificate37P.Minimal.round_preany
#print axioms PTOP.AspisPrivacyCertificate37P.Minimal.no_actual_hidden
#print axioms PTOP.AspisPrivacyCertificate37P.Minimal.no_actual_hidden_any_suffix
#print axioms PTOP.AspisPrivacyCertificate37P.Minimal.event_masses
#print axioms PTOP.AspisPrivacyCertificate37P.Minimal.inclusion_false
