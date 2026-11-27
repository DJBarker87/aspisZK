import AspisPrivacyCertificate63_67k

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeSeparation36sP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] sim62 sourceHash35
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Explicit G_distinct point with a hidden, cached binding reread in the
REAL original-call log. This does not assert an inventory impossibility.
ADDED premises are the original public admission and first-fill availability. -/
theorem distinct_hidden_cached_binding67 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi) (precheck_added : publicPrecheck21 s0 = true)
    (available_added : (s0.data 0).available 0 = true) :
    let t := noPublishInput67 s0
    let u := bindingTestPoint67 false
    let x : ↥(AD57 t []) → State := fun _ => word36s 7
    Good65 t [] publish0 Dc67 x u ∧
    ∃ (c : Context) (b : State) (before middle after_reads : List (Bytes × State)),
      (sim62 t [] publish0 (sharedHash62 t [] x) u).1 =
        before ++ ((bindingFrame c).address,b) :: middle ++ ((bindingFrame c).address,b) :: after_reads ∧
      hiddenRead64 t.publicInput.pubBytes (sim62 t [] publish0 (sharedHash62 t [] x) u)
        (bindingFrame c).address ∧
      cacheAfter67 (fun _ => none) (before ++ ((bindingFrame c).address,b) :: middle)
        (bindingFrame c).address ≠ none := by
  let t := noPublishInput67 s0
  let u := bindingTestPoint67 false
  let x : ↥(AD57 t []) → State := fun _ => word36s 7
  let s := withCoins50 t distinctCoins67
  let H := bindingTestHash67 t [] false
  have precheck_t : publicPrecheck21 t = true := precheck_added
  have precheck_s : publicPrecheck21 s = true := precheck_added
  have available_t : (t.data 0).available 0 = true := available_added
  obtain ⟨c,beforeF,middleF,afterF,duplicate_added⟩ := bindingTest_prelude_duplicate67 t false available_t
  obtain ⟨tail_reads,call_added⟩ := prelude_call_prefix67 H s [] precheck_s
  simp only [preludeProgram14m,preludeCode_eval] at call_added
  change (eval H (honestCallGuarded21 s [])).1 =
    reads H (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins H
      (eraseEncoder (s.data 0).encoder) (s.data 0).available []).trace ++ tail_reads at call_added
  rw [duplicate_added] at call_added
  have log_added := sim_source_log65 t [] publish0 (sharedHash62 t [] x) u
  rw [sharedHash_anchor64] at log_added
  change (sim62 t [] publish0 (sharedHash62 t [] x) u).1 =
    (eval H (honestCallGuarded21 s [])).1 at log_added
  rw [call_added] at log_added
  have full_added : (sim62 t [] publish0 (sharedHash62 t [] x) u).1 =
      reads H beforeF ++ ((bindingFrame c).address,answer H (bindingFrame c)) :: reads H middleF ++
        ((bindingFrame c).address,answer H (bindingFrame c)) :: (reads H afterF ++ tail_reads) := by
    simpa only [reads,List.map_append,List.map_cons,List.append_assoc,List.cons_append] using log_added
  have guard_added : sourcePublicCheck t.publicInput = true := (Bool.and_eq_true_iff.mp precheck_t).2
  have nonshared_added : (bindingFrame c).address ≠ t.publicInput.pubBytes := by
    intro shared_added
    have shape_added := extra_shape35 t.publicInput guard_added (bindingFrame c) trivial
    have impossible_added := shared_only_statement35 t.publicInput guard_added .binding _ shape_added shared_added
    cases impossible_added
  refine ⟨bindingTestPoint_good67 t [] publish0 x false,c,answer H (bindingFrame c),
    reads H beforeF,reads H middleF,reads H afterF ++ tail_reads,full_added,?_,?_⟩
  · refine ⟨nonshared_added,?_,?_⟩
    · change AspisRR.Round139.freshCache (fun b => b = t.publicInput.pubBytes)
        (sim62 t [] publish0 (sharedHash62 t [] x) u).1 (bindingFrame c).address ≠ none
      unfold AspisRR.Round139.freshCache
      rw [if_neg nonshared_added]
      apply (AspisRR.Round147.cache_domain _ _).2
      refine ⟨answer H (bindingFrame c),?_⟩
      rw [full_added]
      exact List.mem_append_right _ List.mem_cons_self
    · cases output_added : (sim62 t [] publish0 (sharedHash62 t [] x) u).2 with
      | none => trivial
      | some pi =>
        have empty_added := sim_no_public_reads67 t [] publish0 x u (fun _ => rfl) pi output_added
        change ∀ e ∈ outputReads62 pi, e.1 ≠ (bindingFrame c).address
        rw [empty_added]
        intro e impossible_added
        cases impossible_added
  · apply (cached_read_iff67 _ _ _).2
    right
    refine ⟨((bindingFrame c).address,answer H (bindingFrame c)),?_,rfl⟩
    exact List.mem_append_right _ List.mem_cons_self

#print axioms distinct_hidden_cached_binding67
end PTOP.AspisPrivacyCertificate62
