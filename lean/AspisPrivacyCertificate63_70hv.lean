import AspisPrivacyCertificate63_70ht

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] attempt33

/-- Physical length of the actual threaded retry prefix. The recurrence is in
an abstract retry count, not a concrete sampler/forest reduction. -/
def retryPrefixLength70 {C D : Type} (H : Hash) (s : CallInputs21 C D) : Nat → Store → Nat → Nat
  | _,_,0 => 0
  | start,store,m+1 =>
    (eval (nativeLabelHash36s H) (attempt33 s start store)).1.length +
      retryPrefixLength70 H s (start+1) (eval H (attemptCode21 s start store)).2.store m

/-- Every reached attempt has an exact chronological prefix with the displayed
threaded length. The scalar prefix is supplied, rather than inferred from an
unlabelled segment or from equality of the final publishing class. -/
theorem reached_retry_prefix_length70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) (k : Nat) (target : Store)
    (reached_added : Reached35 H s fuel start store k target) :
    ∃ (m : Nat) (before after : List ((Occurrence33 × Bytes) × State)),
      k = start+m ∧ before.length = retryPrefixLength70 H s start store m ∧
      (eval (nativeLabelHash36s H) (call33 s fuel start store)).1 =
        before ++ (eval (nativeLabelHash36s H) (attempt33 s k target)).1 ++ after := by
  induction reached_added with
  | here n k store =>
    simp only [call33,eval_bind,eval_record33_36s]
    exact ⟨0,[],_,by omega,rfl,rfl⟩
  | next n k store why j target refused_added tail_added ih =>
    obtain ⟨m,before,after,index,count,segment⟩ := ih
    have same := congrArg Prod.snd (labelled_attempt_native36s H s k store)
    have outcome : (eval (nativeLabelHash36s H) (attempt33 s k store)).2.outcome = .refused why := by
      rw [← same]
      exact refused_added
    refine ⟨m+1,(eval (nativeLabelHash36s H) (attempt33 s k store)).1 ++ before,after,by omega,?_,?_⟩
    · simp only [List.length_append,count,retryPrefixLength70]
    · simp only [call33,eval_bind,eval_record33_36s,outcome,eval,List.append_nil]
      rw [← congrArg AttemptResult21.store same,segment]
      simp only [List.append_assoc]

/-- The exact retry-prefix length is attached to the native whole-call history.
Only original reachability and public precheck are explicit local hypotheses. -/
theorem native_reached_retry_prefix70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Nat) (target : Store)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k target) :
    ∃ (before after : List ((Occurrence33 × Bytes) × State)),
      before.length = retryPrefixLength70 (nativeHash68 s0 store x u)
        (withCoins50 s0 (jointCoins62 u)) 0 store k ∧
      nativeHistory68 s0 store x u = before ++
        (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
          (attempt33 (withCoins50 s0 (jointCoins62 u)) k target)).1 ++ after := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  obtain ⟨m,before,after,index,count,segment⟩ := reached_retry_prefix_length70 H s 8 0 store k target reached_added
  have mk : m = k := by omega
  subst m
  refine ⟨before,after,count,?_⟩
  change (eval (nativeLabelHash36s H) (guarded33 s store)).1 = _
  have precheck : publicPrecheck21 s = true := precheck_added
  rw [guarded33,if_pos precheck]
  exact segment

#print axioms reached_retry_prefix_length70
#print axioms native_reached_retry_prefix70
end PTOP.AspisPrivacyCertificate62
