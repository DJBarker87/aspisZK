import AspisRRObligationObservers

/-! Fixed targets over named observers; admissibility is separate, so guards
quantify over EVERY observer agreeing with the same independently fixed source.
All guards are model tests on explicit bad source data. Their source attachment
hypotheses do not establish a client instance. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisRR.ReadScope AspisRR.Obligations

/-- Whole call, including rejected work; programming is covered by S2. -/
def S6PrimeFixed (S : Simulator) (scope : ScopeObserver) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ∀ av ∈ ow.1.log, av.1 ∈ scope x h ow.1

/-- Guesses are fixed BEFORE the call. Public nonce/digest metadata is not
claimed unpredictable. Both private draws and received answers are included.
The source law must charge prior cache hits, guesses and aliases explicitly. -/
def DrawHit (d : Draws) (guesses : Finset Bytes) : Prop :=
  (∃ label ∈ d.labels, label ∈ guesses) ∨
    (∃ root ∈ d.roots, bytes root ∈ guesses)

def DrawsFresh (S : Simulator) (drawn : DrawsObserver)
    (guesses : History → Finset Bytes) (charge : History → ℚ) : Prop :=
  ∀ x h, 0 ≤ charge h ∧
    probability (S x h) (fun r => DrawHit (drawn x h r) (guesses h)) ≤ charge h

/-- Same public metadata, local randomness and received answers: changing
prior history cannot change provenance. This is NOT inferred from final log. -/
def DrawsCausal (source : SourceObserver) (drawn : DrawsObserver) : Prop :=
  ∀ x h r h' r',
    (source x h r).coins = (source x h' r').coins →
    (source x h r).answers = (source x h' r').answers →
    (source x h r).draws.pubData = (source x h' r').draws.pubData →
    drawn x h r = drawn x h' r'

def S2PlusFixed (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State)))
    (opened : OpenedObserver) (trace : CompletionObserver) : Prop :=
  S2Plus S spec opened trace 22 3

def PoleSetBoundFixed {K : Type} (poles : PoleObserver K) : Prop :=
  ∀ x w h lambda, AspisR1.LiteralProtocol.relation x w →
    (poles w h lambda).card ≤ 856

def PoleAfterCommitFixed (S : Simulator)
    (pole commit : ChronologyObserver) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 → ∀ i av,
    ow.1.log[i]? = some av → i ∈ pole x h ow.1 →
      ∃ j, j < i ∧ j ∈ commit x h ow.1

def S4Fixed (S : Simulator) (c : Nat) (publication : PublicationObserver) : Prop :=
  ∀ x h ow, ow ∈ S x h → 0 < ow.2 →
    ow.1.log.length ≤ c ∧ publication x h ow.1 = ow.1.reply

def SourcePathsFixed (S : Simulator) (drawn : DrawsObserver)
    (path : PathsObserver) : Prop :=
  SourcePaths S (fun x => x.pubBytes) drawn path

def DecoderPathsFixed (H : Bytes → State) (log : List (Bytes × State))
    (h : History) (call : CallRecord) (path : PathAnnotation)
    (final : FinalObserver) : Prop :=
  DecoderPaths H log h call (final call).target (final call).roots path
    (fun i => i ∈ (final call).selected)

abbrev singletonSimulator (r : CallRecord) : Simulator := fun _ _ => [(r,1)]

theorem outside_read_fails_scope (source : SourceObserver) (scope : ScopeObserver)
    (admissible : ScopeAdmissible source scope) (x : Public) (h : History)
    (r : CallRecord) (av : Bytes × State) (read : av ∈ r.log)
    (outside : av.1 ∉ sourceFootprint source x h r) :
    ¬ S6PrimeFixed (singletonSimulator r) scope := by
  intro good
  apply outside
  rw [← admissible]
  exact good x h (r,1) (List.mem_singleton_self _) (by norm_num) av read

theorem guessed_draw_fails_fresh (source : SourceObserver) (drawn : DrawsObserver)
    (admissible : DrawsAdmissible source drawn) (x : Public) (h : History)
    (r : CallRecord) (guesses : History → Finset Bytes) (charge : History → ℚ)
    (hit : DrawHit (source x h r).draws (guesses h)) (small : charge h < 1) :
    ¬ DrawsFresh (singletonSimulator r) drawn guesses charge := by
  intro good
  have bound := (good x h).2
  have observed : DrawHit (drawn x h r) (guesses h) := by rw [admissible]; exact hit
  have one : (1 : ℚ) ≤ charge h := by
    simpa [singletonSimulator, probability, observed] using bound
  exact (not_le_of_gt small) one

theorem history_draw_fails_causal (source : SourceObserver) (drawn : DrawsObserver)
    (admissible : DrawsAdmissible source drawn) (x : Public)
    (h h' : History) (r r' : CallRecord)
    (coins : (source x h r).coins = (source x h' r').coins)
    (answers : (source x h r).answers = (source x h' r').answers)
    (metadata : (source x h r).draws.pubData = (source x h' r').draws.pubData)
    (different : (source x h r).draws ≠ (source x h' r').draws) :
    ¬ DrawsCausal source drawn := by
  intro good
  apply different
  have eq := good x h r h' r' coins answers metadata
  rw [admissible] at eq
  exact eq

theorem excess_openings_fail (source : SourceObserver)
    (trace : CompletionObserver) (opened : OpenedObserver)
    (admissible : CompletionAdmissible source trace opened)
    (spec : Public → History → Law (List (Bytes × State)))
    (x : Public) (h : History) (r : CallRecord)
    (excess : 66 < (source x h r).opened.card) :
    ¬ S2PlusFixed (singletonSimulator r) spec opened trace := by
  intro good
  have bound := good.2.1 x h (r,1) (List.mem_singleton_self _) (by norm_num)
  rw [admissible.2] at bound
  change (source x h r).opened.card ≤ 22 * 3 at bound
  omega

theorem excess_poles_fail {K : Type} (emitted poles : PoleObserver K)
    (admissible : PoleSetAdmissible emitted poles)
    (x : Public) (w : Witness) (h : History) (lambda : K)
    (valid : AspisR1.LiteralProtocol.relation x w)
    (excess : 857 ≤ (emitted w h lambda).card) : ¬ PoleSetBoundFixed poles := by
  intro good
  have bound := good x w h lambda valid
  rw [admissible] at bound
  omega

theorem first_pole_fails_order (source : SourceObserver)
    (pole commit : ChronologyObserver)
    (admissible : ChronologyAdmissible source pole commit)
    (x : Public) (h : History) (r : CallRecord) (av : Bytes × State)
    (first : r.log[0]? = some av) (isPole : 0 ∈ (source x h r).poleReads) :
    ¬ PoleAfterCommitFixed (singletonSimulator r) pole commit := by
  intro good
  have observed : 0 ∈ pole x h r := by rw [admissible.1]; exact isPole
  obtain ⟨j, earlier, _⟩ := good x h (r,1) (List.mem_singleton_self _)
    (by norm_num) 0 av first observed
  omega

theorem wrong_publication_fails (source : SourceObserver)
    (publication : PublicationObserver)
    (admissible : PublicationAdmissible source publication)
    (x : Public) (h : History) (r : CallRecord) (c : Nat)
    (different : (source x h r).publication ≠ r.reply) :
    ¬ S4Fixed (singletonSimulator r) c publication := by
  intro good
  apply different
  have eq := (good x h (r,1) (List.mem_singleton_self _) (by norm_num)).2
  rw [admissible] at eq
  exact eq

theorem wrong_source_root_fails (source : SourceObserver)
    (drawn : DrawsObserver) (path : PathsObserver)
    (drawOK : DrawsAdmissible source drawn)
    (pathOK : SourcePathsAdmissible source path)
    (x : Public) (h : History) (r : CallRecord) (H : Bytes → State)
    (consistent : ∀ av ∈ h.log ++ r.log, av.2 = H av.1)
    (i : Nat) (av : Bytes × State) (root : State) (suffixes : List Bytes)
    (read : r.log[i]? = some av)
    (annotation : (source x h r).paths i = some (root,suffixes))
    (missing : root ∉ (source x h r).draws.roots) :
    ¬ SourcePathsFixed (singletonSimulator r) drawn path := by
  intro good
  have annotated : path x h r i = some (root,suffixes) := by
    rw [pathOK.1]; exact annotation
  have bound := (good x h (r,1) (List.mem_singleton_self _) (by norm_num)
    H consistent i av root suffixes read annotated).1
  apply missing
  rw [drawOK] at bound
  exact bound

theorem missing_decoder_path_fails (parsed final : FinalObserver)
    (admissible : DecoderAdmissible parsed final)
    (H : Bytes → State) (log : List (Bytes × State)) (h : History)
    (r : CallRecord) (path : PathAnnotation) (i : Nat) (av : Bytes × State)
    (selected : i ∈ (parsed r).selected) (read : r.log[i]? = some av)
    (success : AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (r.log.take i)) ≠ none)
    (missing : path i = none) : ¬ DecoderPathsFixed H log h r path final := by
  intro good
  have relevant : i ∈ (final r).selected := by rw [admissible]; exact selected
  obtain ⟨sr,tr,suffixes,annotation,_⟩ := good i av relevant read success
  rw [missing] at annotation
  cases annotation

/-- One toy extends the previous SIX with the two observer-independent empty
work obligations. Publication still has an independent source attachment:
the publication of this toy is bottom, as in abortOperation. It is not
an attachment for the real client publication. -/
theorem abort_scope_order_publication (scope : ScopeObserver)
    (pole commit : ChronologyObserver) :
    S6PrimeFixed abortSimulator scope ∧
    PoleAfterCommitFixed abortSimulator pole commit ∧
    S4Fixed abortSimulator 0 (fun _ _ _ => none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h ow hm hp av hav
    have eq := List.mem_singleton.mp hm
    subst ow
    simp [abortRecord] at hav
  · intro x h ow hm hp i av read
    have eq := List.mem_singleton.mp hm
    subst ow
    simp [abortRecord] at read
  · intro x h ow hm hp
    have eq := List.mem_singleton.mp hm
    subst ow
    exact ⟨by simp [abortRecord], rfl⟩

theorem abort_joint_nine_fixed (scope : ScopeObserver)
    (pole commit : ChronologyObserver) :
    (S1Fixed abortSimulator abortReal (fun _ => True) (fun _ => 0) ∧
      S3Fixed abortSimulator ∧ S5 abortSimulator ∧
      ChronologicalProviderFixed 1 0 abortCode ∧
      ConditionalTableLawFixed abortSimulator 1 abortCode ∧
      OperationalRealizationFixed 1 abortCode abortOperation) ∧
    S6PrimeFixed abortSimulator scope ∧
    PoleAfterCommitFixed abortSimulator pole commit ∧
    S4Fixed abortSimulator 0 (fun _ _ _ => none) :=
  ⟨abort_joint_six_fixed, abort_scope_order_publication scope pole commit⟩

#print axioms abort_joint_nine_fixed
#print axioms outside_read_fails_scope
#print axioms guessed_draw_fails_fresh
#print axioms history_draw_fails_causal
#print axioms excess_openings_fail
#print axioms excess_poles_fail
#print axioms first_pole_fails_order
#print axioms wrong_publication_fails
#print axioms wrong_source_root_fails
#print axioms missing_decoder_path_fails
#print axioms abort_scope_order_publication
end AspisRR.Fixed
end
