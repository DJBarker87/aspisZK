import AspisPrivacyCertificate63_68ay
import AspisPrivacyCertificate63_68am

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisRR.Repaired
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem circle_low_not_equal68 {C : Type} (a : Arith4 C) (columns : C) (x : AspisRR.Public)
    (H : Hash) (c : Cursor4)
    (low_added : ∀ ab ∈ (eval H (circleCode a columns x c)).1, Semantic.rank ab.2 < 2147483647^2) :
    (eval H (circleCode a columns x c)).2.equalPoints = false := by
  let p0 := (a.encodeClaims (a.claimsRecord columns c.alpha)).1
  let u := rowAnswers4 x H c.state 25 4 p0
  let p1 := (a.encodeEndpoint (a.endpointRecord columns (circleSample4 false u.squeezed))).1
  let v := rowAnswers4 x H u.advanced 26 5 p1
  have left_added : Semantic.rank u.squeezed < 2147483647^2 := by
    apply low_added (frameAddress x (.challenge u.absorbed),u.squeezed)
    simp only [circleCode_eval]
    change (frameAddress x (.challenge u.absorbed),u.squeezed) ∈ u.reads x ++ v.reads x
    simp [Row4.reads]
  have right_added : Semantic.rank v.squeezed < 2147483647^2 := by
    apply low_added (frameAddress x (.challenge v.absorbed),v.squeezed)
    simp only [circleCode_eval]
    change (frameAddress x (.challenge v.absorbed),v.squeezed) ∈ u.reads x ++ v.reads x
    simp [Row4.reads]
  simp only [circleCode_eval]
  change decide (circleSample4 false u.squeezed = circleSample4 true v.squeezed) = false
  rw [circle_sample_low68 _ false left_added,circle_sample_low68 _ true right_added]
  exact decide_eq_false fallback_circles_distinct68

theorem suffix_low_not_equal68 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (prior : JointCall PVSim.Round23.Provenance.SRun)
    (low_added : ∀ ab ∈ (eval H (suffixCode4 a columns sem x prior)).1,
      Semantic.rank ab.2 < 2147483647^2) :
    (eval H (suffixCode4 a columns sem x prior)).2.cut ≠ .equalCirclePoints := by
  simp only [suffixCode4,eval_bind] at low_added ⊢
  generalize sum_added : (eval H (sumcheckCode a columns sem x 10 0 (initialCursor4 a columns sem))).2 = sc at low_added ⊢
  cases cut_added : sc.cut with
  | some why => simp [cut_added,eval,finishSum4]
  | none =>
    simp only [cut_added,eval_bind,eval,List.append_nil] at low_added ⊢
    have circle_added := circle_low_not_equal68 a columns x H sc.cursor (by
      intro ab member_added
      exact low_added ab (List.mem_append_right _ member_added))
    simp only [finishCircle4,circle_added,Bool.false_eq_true,ite_false]
    intro impossible_added
    cases impossible_added

theorem honestArithmetic_low_not_equal68 {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : AspisRR.Public) (history : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (a : Arith4 C)
    (low_added : ∀ ab ∈ (eval H (honestCode4 data seed x history helper padding enc mask a)).1,
      Semantic.rank ab.2 < 2147483647^2) :
    (eval H (honestCode4 data seed x history helper padding enc mask a)).2.cut ≠ .equalCirclePoints := by
  rw [honestCode4_eval] at low_added ⊢
  simp only [afterPrefix4]
  split
  · simp [eval]
  · rename_i m material_added
    apply suffix_low_not_equal68
    intro ab member_added
    apply low_added ab
    apply List.mem_append_right
    simpa only [afterPrefix4,material_added] using member_added

theorem switched_arithmetic_not_equal68 {C D : Type} (s0 : CallInputs21 C D) (store : Store) (changed : Bool)
    (precheck_added : publicPrecheck21 s0 = true) :
    (eval (switchedHash68 s0 store changed)
      (arithmeticProgram68 (switchedHash68 s0 store changed)
        (withCoins50 s0 (publicationCoins68 changed)) store)).2.cut ≠ .equalCirclePoints := by
  apply honestArithmetic_low_not_equal68
  intro ab member_added
  exact switched_arithmetic_low68 s0 store changed precheck_added ab.1 ab.2 member_added

#print axioms circle_low_not_equal68
#print axioms suffix_low_not_equal68
#print axioms honestArithmetic_low_not_equal68
#print axioms switched_arithmetic_not_equal68
end PTOP.AspisPrivacyCertificate62
