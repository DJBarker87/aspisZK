import AspisPrivacyCertificate63_70in
import AspisPrivacyCertificate63_70io

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] PModel.offset

/-- Actual arithmetic summary, including the original round-nine adapter. -/
theorem recovered_arithmetic_count70 {C : Type} (a : Arith421 C) (d : AttemptData)
    (x : AspisRR.Public) (hist : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (pad : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    let p := (eval H (prefixExecution9 d x helper pad enc mask)).2
    let p3 := eval H (honestCode3 (fun _ : Unit => d) () x hist helper pad enc mask)
    let q := eval H (honestCode4 (fun _ : Unit => d) () x hist helper pad enc mask (liftArith421 a))
    q.1.length = p3.1.length + arithmeticCount70 q.2.cut ∧
      (materialOfPrefix10 d x p = none → q.2.cut = .prefix) ∧
      (∀ r, q.2.cut = .sumcheck (.extraMask r) → r = 9) := by
  dsimp only
  rw [arithmetic_recovered_prefix70]
  cases hm : materialOfPrefix10 d x (eval H (prefixExecution9 d x helper pad enc mask)).2 with
  | none => simp only [hm,arithmeticCount70,Nat.add_zero,reduceCtorEq,implies_true,false_implies,and_self]
  | some m =>
    simp only [hm,Option.some_ne_none,false_implies,true_and,List.length_append]
    have len := arithmetic_exit_length70 (liftArith421 a) ((liftArith421 a).columns (restrictMaterial4 m)) m.semantic x H
      (eval H (honestCode3 (fun _ : Unit => d) () x hist helper pad enc mask)).2
    have np := suffix_not_prefix10 (liftArith421 a) ((liftArith421 a).columns (restrictMaterial4 m)) m.semantic x H
      (eval H (honestCode3 (fun _ : Unit => d) () x hist helper pad enc mask)).2
    refine ⟨?_,?_⟩
    · dsimp only at len
      rw [len]
      cases hc : (eval H (suffixCode4 (liftArith421 a) ((liftArith421 a).columns (restrictMaterial4 m)) m.semantic x
        (eval H (honestCode3 (fun _ : Unit => d) () x hist helper pad enc mask)).2)).2.cut <;>
        simp only [arithmeticCount70]
      exact False.elim (np hc)
    · exact fun r h => lifted_suffix_extra70 a _ _ _ _ _ r h

#print axioms recovered_arithmetic_count70
end PTOP.AspisPrivacyCertificate62
