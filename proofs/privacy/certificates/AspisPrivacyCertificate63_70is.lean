import AspisPrivacyCertificate63_70hv
import AspisPrivacyCertificate63_69aw
import AspisPrivacyCertificate63_69ax

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P PTOP.ComposeFactor39P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] attempt33

/-- Append one actual threaded attempt to the scalar prefix. -/
theorem retryPrefix_succ70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (start : Nat) (target : Store) (m : Nat) :
    retryPrefixLength70 H s start target (m+1) = retryPrefixLength70 H s start target m +
      (eval (nativeLabelHash36s H) (attempt33 s (start+m) (threadedStore21 H s start target m))).1.length := by
  induction m generalizing start target with
  | zero => simp only [retryPrefixLength70,threadedStore21,Nat.add_zero,Nat.zero_add]
  | succ m ih =>
    change (eval (nativeLabelHash36s H) (attempt33 s start target)).1.length +
      retryPrefixLength70 H s (start+1) (eval H (attemptCode21 s start target)).2.store (m+1) =
      ((eval (nativeLabelHash36s H) (attempt33 s start target)).1.length +
        retryPrefixLength70 H s (start+1) (eval H (attemptCode21 s start target)).2.store m) + _
    rw [ih]
    simp only [threadedStore21,attemptAnswers21]
    simp only [Nat.add_assoc,Nat.add_comm 1 m]

/-- A reached attempt has only refusals before it. -/
theorem reached_refusedPrefix70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (target : Store) (k : Nat) (last : Store)
    (reached_added : Reached35 H s fuel start target k last) :
    ∃ m, k = start+m ∧ refusedPrefix21 H s start target m := by
  induction reached_added with
  | here n start target => exact ⟨0,by omega,by intro j hj; omega⟩
  | next n start target why k last refused tail ih =>
    obtain ⟨m,index,prior⟩ := ih
    exact ⟨m+1,by omega,(prefix_succ21 H s start m target).mpr ⟨⟨why,refused⟩,prior⟩⟩

/-- Every earlier candidate in the actual refusal prefix is reached. -/
theorem prefix_reached70 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (target : Store) (m : Nat) (bound_added : m < fuel)
    (prefix_added : refusedPrefix21 H s start target m) :
    Reached35 H s fuel start target (start+m) (threadedStore21 H s start target m) := by
  induction fuel generalizing start target m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => simpa only [Nat.add_zero,threadedStore21] using Reached35.here (H := H) (s := s) n start target
    | succ m =>
      obtain ⟨⟨why,refused⟩,prior⟩ := (prefix_succ21 H s start m target).mp prefix_added
      have tail := ih (start+1) (eval H (attemptCode21 s start target)).2.store m (by omega) prior
      apply Reached35.next n start target why _ _ refused
      simpa only [threadedStore21,attemptAnswers21,Nat.add_assoc,Nat.add_comm 1 m] using tail

/-- Class tags identify the refusal at two actually reached stores. -/
theorem native_reached_tag_same70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (precheck_added : publicPrecheck21 s0 = true)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (k : Nat) (targetU targetV : Store)
    (reachU_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k targetU)
    (reachV_added : Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 8 0 store k targetV) :
    pathClass21 (eval (nativeHash68 s0 store x u) (attemptCode21 (withCoins50 s0 (jointCoins62 u)) k targetU)).2.outcome =
    pathClass21 (eval (nativeHash68 s0 store x v) (attemptCode21 (withCoins50 s0 (jointCoins62 v)) k targetV)).2.outcome := by
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  have tags := native_tags_same_class69 s0 store x u v class_added
  have pcU : publicPrecheck21 sU = true := precheck_added
  have pcV : publicPrecheck21 sV = true := precheck_added
  change (eval HU (honestCallGuarded21 sU store)).2.attempts.map (fun r => pathClass21 r.result.outcome) =
    (eval HV (honestCallGuarded21 sV store)).2.attempts.map (fun r => pathClass21 r.result.outcome) at tags
  simp only [honestCallGuarded_eval21,pcU,pcV,ite_true] at tags
  obtain ⟨r,member,index,result⟩ := reached_receipt69 HU sU 8 0 store k targetU reachU_added
  obtain ⟨r',member',index',tag⟩ := receipt_tags_match69 HU HV sU sV 8 0 store store tags r member
  obtain ⟨target',reach',actual⟩ := receipt_reached39 HV sV 8 0 store r' (by rw [callCode_eval21]; exact member')
  have idx : r'.index = k := index'.trans index
  rw [idx] at reach' actual
  have same : target' = targetV := by
    obtain ⟨m,hm,sm⟩ := reached_threaded35 HV sV 8 0 store k target' reach'
    obtain ⟨n,hn,sn⟩ := reached_threaded35 HV sV 8 0 store k targetV reachV_added
    have mn : m = n := by omega
    rw [mn] at sm
    exact sm.trans sn.symm
  subst target'
  rw [← result,congrArg Prod.snd actual]
  exact tag.symm

#print axioms retryPrefix_succ70
#print axioms reached_refusedPrefix70
#print axioms prefix_reached70
#print axioms native_reached_tag_same70
end PTOP.AspisPrivacyCertificate62
