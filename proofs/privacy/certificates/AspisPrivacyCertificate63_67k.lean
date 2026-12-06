import AspisPrivacyCertificate63_67j

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- A literal native chronological prefix, not merely pair membership. -/
theorem prelude_call_prefix67 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) :
    ∃ tail_reads, (eval H (honestCallGuarded21 s store)).1 =
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 0 store) s.publicInput)).1 ++ tail_reads := by
  have attempt_added : ∃ tail_reads, (eval H (attemptCode21 s 0 store)).1 =
      (eval H (preludeProgram14m (attemptData7 (backbone21 s).data 0 store) s.publicInput)).1 ++ tail_reads := by
    simp only [attemptCode21,eval_bind,record_eval,eval,List.append_nil]
    exact ⟨_,rfl⟩
  have call_added : ∃ tail_reads, (eval H (honestCallGuarded21 s store)).1 =
      (eval H (attemptCode21 s 0 store)).1 ++ tail_reads := by
    simp only [honestCallGuarded21,precheck_added,ite_true,honestCall21,callCode21,eval_bind,record_eval]
    exact ⟨_,rfl⟩
  obtain ⟨attempt_tail,attempt_added⟩ := attempt_added
  obtain ⟨call_tail,call_added⟩ := call_added
  refine ⟨attempt_tail ++ call_tail,?_⟩
  rw [call_added,attempt_added,List.append_assoc]

/-- The explicit test point reaches a duplicated binding address in the
actual first prelude. Every ADDED premise is an original availability input. -/
theorem bindingTest_prelude_duplicate67 {C D : Type} (s0 : CallInputs21 C D) (changed : Bool)
    (available_added : (s0.data 0).available 0 = true) :
    let s := PTOP.AspisPrivacyCertificate50P.withCoins50 s0 distinctCoins67
    let H := bindingTestHash67 s0 [] changed
    ∃ c before middle after_reads,
      (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins H
        (eraseEncoder (s.data 0).encoder) (s.data 0).available []).trace =
        before ++ bindingFrame c :: middle ++ bindingFrame c :: after_reads := by
  let s := PTOP.AspisPrivacyCertificate50P.withCoins50 s0 distinctCoins67
  let H := bindingTestHash67 s0 [] changed
  let sec : Secrets := ⟨indexState66 1,PTOP.ComposeSeparation36sP.word36s 3,PTOP.ComposeSeparation36sP.word36s 4⟩
  have entropy_added : getSecrets (s.data 0).coins (s.data 0).available = .ok sec :=
    distinctCoins_entropy67 (s0.data 0).available available_added 0
  let pf := ExtraFrame.statement s.publicInput.pubBytes
  let bf := ExtraFrame.precommit s.publicInput.pubBytes s.variant (answer H pf) sec.nonce
  let c : Context := ⟨answer H pf,answer H bf,sec.nonce⟩
  let ns : Store := [(answer H pf,sec.nonce)]
  obtain ⟨ready,success_added⟩ := material_success67 H (eraseEncoder (s.data 0).encoder)
    (s.data 0).witness c sec ns (bindingTestHash_safe67 s0 [] changed)
  obtain ⟨before,middle,after_reads,duplicate_added⟩ := material_binding_duplicate67 H
    (eraseEncoder (s.data 0).encoder) (s.data 0).witness c sec ns ready success_added
  refine ⟨c,[pf,bf] ++ before,middle,after_reads,?_⟩
  change (prelude ⟨s.publicInput,s.variant⟩ (s.data 0).witness (s.data 0).coins H
    (eraseEncoder (s.data 0).encoder) (s.data 0).available []).trace = _
  simp only [prelude,entropy_added,reserve,List.not_mem_nil,false_and,exists_false,ite_false,List.nil_append]
  change [pf,bf] ++ (material H (eraseEncoder (s.data 0).encoder) (s.data 0).witness c sec ns).trace = _
  simp only [duplicate_added,List.append_assoc]

#print axioms prelude_call_prefix67
#print axioms bindingTest_prelude_duplicate67
end PTOP.AspisPrivacyCertificate62
