import AspisPrivacyCertificate63_68bl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeObligations26P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
attribute [local irreducible] preludeCode treeCode semanticCode

open AspisV8R19.OracleProgramOps

/-- Full six-slice evaluation at the material recovered by its own prefix. -/
theorem honest_opening_eval68 {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (m : Material5) (ctx : Context) (seed st : State)
    (material_added : openingMaterial6 d s.publicInput
      (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding
        s.encodeC2 s.maskSum s.arith4)).1 s.helper s.padding s.encodeC2 s.maskSum
      (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding
        s.encodeC2 s.maskSum s.arith4)).2 = some (m,ctx,seed,st)) :
    let p := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding
      s.encodeC2 s.maskSum s.arith4)
    let op := eval H (openingCode s.arith5 m s.publicInput d.variant st (nonceId d.coins.1) ctx seed)
    eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper s.padding
      s.encodeC2 s.maskSum s.arith4 s.arith5) = (p.1++op.1,⟨p.2,some op.2⟩) := by
  rw [honestCode6_closed]
  dsimp only
  unfold closedAfter6
  rw [material_added,openingCode_eval]

/-- Original six-slice reads form a literal prefix of the first guarded call,
including final refusal and retry behavior in the retained suffix. -/
theorem honest_body_call_prefix68 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (precheck_added : publicPrecheck21 s = true) :
    let b := backbone21 s
    let d := attemptData7 b.data 0 store
    let pad := paddingAt14m H b (padding21 s) d
    (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      b.encodeC2 b.maskSum b.arith4 b.arith5)).1.IsPrefix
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
  dsimp only
  rw [← reads_added]
  simp only [honestCallGuarded21,precheck_added,ite_true,honestCall21,callCode21,eval_bind,record_eval]
  exact ⟨_,rfl⟩

#print axioms honest_opening_eval68
#print axioms honest_body_call_prefix68
end PTOP.AspisPrivacyCertificate62
