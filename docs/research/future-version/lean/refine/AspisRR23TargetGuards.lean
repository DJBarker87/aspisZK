import AspisRR23Targets

set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.ReadScope
variable {Tape : Type}
open AspisRR.Fixed
abbrev singletonSimulator (r : (JointCall Tape)) : (Simulator Tape) := fun _ _ => [(r,1)]

theorem outside_read_fails_scope (source : (SourceObserver Tape)) (scope : (ScopeObserver Tape))
    (admissible : ScopeAdmissible source scope) (x : Public) (h : History)
    (r : (JointCall Tape)) (av : Bytes × State) (read : av ∈ r.log)
    (outside : av.1 ∉ sourceFootprint source x h r) :
    ¬ S6PrimeFixed (singletonSimulator r) scope := by
  intro good
  apply outside
  rw [← admissible]
  exact good x h (r,1) (List.mem_singleton_self _) (by norm_num) av read

theorem guessed_draw_fails_fresh (source : (SourceObserver Tape)) (drawn : (DrawsObserver Tape))
    (admissible : DrawsAdmissible source drawn) (x : Public) (h : History)
    (r : (JointCall Tape)) (reachable : History → Prop) (inventory : History → PriorInventory)
    (externalKnowledge : History → Finset Bytes) (charge outsideCharge : History → ℚ)
    (reached : reachable h)
    (hit : DrawHit (source x h r).draws (inventory h).knowledge) (small : charge h < 1) :
    ¬ DrawsFresh (singletonSimulator r) drawn reachable inventory externalKnowledge charge outsideCharge := by
  intro good
  have bound := (good.2 x h).2.2
  rw [if_pos ⟨reached,good.1 h reached⟩] at bound
  have observed : DrawHit (drawn x h r) (inventory h).knowledge := by rw [admissible]; exact hit
  have one : (1 : ℚ) ≤ charge h := by
    simpa [singletonSimulator, probability, observed] using bound
  exact (not_le_of_gt small) one

abbrev twoRunSimulator (r r' : JointCall Tape) : Simulator Tape :=
  fun _ _ => [(r,1/2),(r',1/2)]

theorem history_draw_fails_causal (source : (SourceObserver Tape)) (drawn : (DrawsObserver Tape))
    (admissible : DrawsAdmissible source drawn) (x : Public)
    (h h' : History) (r r' : (JointCall Tape))
    (coins : (source x h r).coins = (source x h' r').coins)
    (answers : (source x h r).answers = (source x h' r').answers)
    (metadata : (source x h r).draws.pubData = (source x h' r').draws.pubData)
    (different : (source x h r).draws ≠ (source x h' r').draws) :
    ¬ DrawsCausal (twoRunSimulator r r') source drawn := by
  intro good
  apply different
  have eq := good x h (r,1/2) (by simp [twoRunSimulator]) (by norm_num)
    h' (r',1/2) (by simp [twoRunSimulator]) (by norm_num) coins answers metadata
  rw [admissible] at eq
  exact eq

theorem excess_openings_fail (source : (SourceObserver Tape))
    (trace : (CompletionObserver Tape)) (opened : (OpenedObserver Tape))
    (admissible : CompletionAdmissible source trace opened)
    (spec : Public → History → Law (List (Bytes × State)))
    (x : Public) (h : History) (r : (JointCall Tape))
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

theorem first_pole_fails_order (source : (SourceObserver Tape))
    (pole commit : (ChronologyObserver Tape))
    (admissible : ChronologyAdmissible source pole commit)
    (x : Public) (h : History) (r : (JointCall Tape)) (av : Bytes × State)
    (first : r.log[0]? = some av) (isPole : 0 ∈ (source x h r).poleReads) :
    ¬ PoleAfterCommitFixed (singletonSimulator r) pole commit := by
  intro good
  have observed : 0 ∈ pole x h r := by rw [admissible.1]; exact isPole
  obtain ⟨j, earlier, _⟩ := good x h (r,1) (List.mem_singleton_self _)
    (by norm_num) 0 av first observed
  omega

theorem wrong_publication_fails (source : (SourceObserver Tape))
    (publication : (PublicationObserver Tape))
    (admissible : PublicationAdmissible source publication)
    (x : Public) (h : History) (r : (JointCall Tape)) (c : Nat)
    (different : (source x h r).publication ≠ r.reply) :
    ¬ S4Fixed (singletonSimulator r) c publication := by
  intro good
  apply different
  have eq := (good x h (r,1) (List.mem_singleton_self _) (by norm_num)).2
  rw [admissible] at eq
  exact eq

theorem wrong_source_root_fails (source : (SourceObserver Tape))
    (drawn : (DrawsObserver Tape)) (path : (PathsObserver Tape))
    (drawOK : DrawsAdmissible source drawn)
    (pathOK : SourcePathsAdmissible source path)
    (x : Public) (h : History) (r : (JointCall Tape)) (H : Bytes → State)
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

theorem missing_decoder_path_fails (parsed final : (FinalObserver Tape))
    (admissible : DecoderAdmissible parsed final)
    (H : Bytes → State) (log : List (Bytes × State)) (h : History)
    (r : (JointCall Tape)) (path : PathAnnotation) (i : Nat) (av : Bytes × State)
    (selected : i ∈ (parsed r).selected) (read : r.log[i]? = some av)
    (success : AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (r.log.take i)) ≠ none)
    (missing : path i = none) : ¬ DecoderPathsFixed H log h r path final := by
  intro good
  have relevant : i ∈ (final r).selected := by rw [admissible]; exact selected
  obtain ⟨sr,tr,suffixes,annotation,_⟩ := good i av relevant read success
  rw [missing] at annotation
  cases annotation

#print axioms outside_read_fails_scope
#print axioms guessed_draw_fails_fresh
#print axioms history_draw_fails_causal
#print axioms excess_openings_fail
#print axioms excess_poles_fail
#print axioms first_pole_fails_order
#print axioms wrong_publication_fails
#print axioms wrong_source_root_fails
#print axioms missing_decoder_path_fails
end AspisRR.Repaired
end
