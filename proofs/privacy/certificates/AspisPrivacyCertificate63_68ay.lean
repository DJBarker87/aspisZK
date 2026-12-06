import AspisPrivacyCertificate63_68ax

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Literal first-attempt arithmetic prefix with the actual padding selected
after its prelude. The inherited pointwise factorization supplies its place
in the native call; this definition does not add an oracle read. -/
def arithmeticProgram68 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) :=
  let b := backbone21 s
  let d := attemptData7 b.data 0 store
  let pad := paddingAt14m H b (padding21 s) d
  honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper pad b.encodeC2 b.maskSum b.arith4

theorem arithmetic_program_bound68 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (safe_added : ∀ a, SafeBlock67 (H a)) :
    (eval H (arithmeticProgram68 H s store)).1.length < 2200000 :=
  honestArithmetic_safe_bound68 _ _ _ _ _ _ _ _ _ _ safe_added

theorem arithmetic_call_prefix68 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (precheck_added : publicPrecheck21 s = true) :
    (eval H (arithmeticProgram68 H s store)).1.IsPrefix
      (eval H (honestCallGuarded21 s store)).1 := by
  let b := backbone21 s
  let d := attemptData7 b.data 0 store
  let pad := paddingAt14m H b (padding21 s) d
  have reads_added : (eval H (attemptCode21 s 0 store)).1 =
      (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
        b.encodeC2 b.maskSum b.arith4 b.arith5)).1 := by
    rw [attempt_reads21]
    have point_added := congrArg Prod.fst (attemptCode_pointwise14m H b (padding21 s) 0 store)
    simpa only [b,d,pad,backbone21,attemptCode,eval_bind,record_eval,eval,List.append_nil] using point_added
  have arithmetic_added : (eval H (arithmeticProgram68 H s store)).1.IsPrefix
      (eval H (attemptCode21 s 0 store)).1 := by
    rw [reads_added]
    exact bind_record_reads14m H _ _
  have attempt_added : (eval H (attemptCode21 s 0 store)).1.IsPrefix
      (eval H (honestCallGuarded21 s store)).1 := by
    simp only [honestCallGuarded21,precheck_added,ite_true,honestCall21,callCode21,eval_bind,record_eval]
    exact ⟨_,rfl⟩
  exact arithmetic_added.trans attempt_added

/-- Every answer in the actual first arithmetic prefix has low rank on the
switched tape. The prefix length and all cached producer facts are supplied. -/
theorem switched_arithmetic_low68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (changed : Bool)
    (precheck_added : publicPrecheck21 s0 = true) (a : Bytes) (b : State)
    (member_added : (a,b) ∈ (eval (switchedHash68 s0 store changed)
      (arithmeticProgram68 (switchedHash68 s0 store changed)
        (withCoins50 s0 (publicationCoins68 changed)) store)).1) :
    Semantic.rank b < 2147483647^2 := by
  let H := switchedHash68 s0 store changed
  let s := withCoins50 s0 (publicationCoins68 changed)
  let log := (eval H (arithmeticProgram68 H s store)).1
  have bounded_added := arithmetic_program_bound68 H s store (switchedHash_safe68 s0 store changed)
  obtain ⟨tail,prefix_added⟩ := arithmetic_call_prefix68 H s store precheck_added
  obtain ⟨j,index_bound_added,slot_added⟩ := List.mem_iff_getElem.mp member_added
  have read_added : (eval H (honestCallGuarded21 s store)).1[j]? = some (a,b) := by
    rw [← prefix_added,List.getElem?_append]
    rw [if_pos index_bound_added]
    exact List.getElem?_eq_some_iff.mpr ⟨index_bound_added,slot_added⟩
  change j < (eval H (arithmeticProgram68 H s store)).1.length at index_bound_added
  exact switched_early_rank68 s0 store changed j a b read_added (by omega)

#print axioms arithmetic_program_bound68
#print axioms arithmetic_call_prefix68
#print axioms switched_arithmetic_low68
end PTOP.AspisPrivacyCertificate62
