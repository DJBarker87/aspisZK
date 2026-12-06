import AspisPrivacyCertificate63_70ii

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Repaired
open AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] preludeCode treeCode semanticCode PModel.offset

/-- Exact scalar prefix count; no count is attached to the class. -/
theorem prefix_execution_length70 (d : AttemptData) (x : AspisRR.Public) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    let p := eval H (prefixExecution9 d x helper padding enc mask)
    p.1.length = (eval H (preludeProgram14m d x)).1.length +
      match p.2.2 with
      | none => 0
      | some run => match run.outcome with
        | .stopped _ => PModel.offset 18 19 + 7
        | .success _ => 2*PModel.offset 18 19 + 46 := by
  have tl (r : Ready) : (eval H (treeCode x (input (nonceId d.coins.1) r) 18)).1.length =
      PModel.offset 18 19 + 1 := c1_full_count36s x H _ 18
  simp only [prefixExecution9,eval_bind]
  cases hp : (eval H (preludeProgram14m d x)).2.outcome with
  | Rejected why => simp only [preludeProgram14m] at hp; simp only [hp,eval,List.append_nil, Nat.add_zero]; rfl
  | Accepted r =>
    simp only [preludeProgram14m] at hp
    simp only [hp,eval_bind,eval,List.append_nil,List.length_append]
    have sl := semantic_exit_length70 x H (nonceId d.coins.1) d.coins
      (eval H (preludeProgram14m d x)).2.store r
      (lastState3 (eval H (treeCode x (input (nonceId d.coins.1) r) 18)).2)
      ((eval H (preludeProgram14m d x)).2.trace.map EEvent.read ++
        (eval H (treeCode x (input (nonceId d.coins.1) r) 18)).2.events.map
          (fun e => .structured (relocate (eval H (preludeProgram14m d x)).2.trace.length e)))
      helper (Semantic.applyPadding padding) enc mask
    simp only [preludeProgram14m] at sl ⊢
    rw [tl,sl]
    split <;> simp_all only <;> ring

/-- The extra-mask refusal is at round nine in the actual adapter. -/
theorem lifted_suffix_extra70 {C : Type} (a : Arith421 C) (columns : C)
    (sem : Semantic.Success) (x : AspisRR.Public) (H : Hash) (p : JointCall SRun) (r : Nat)
    (cut_added : (eval H (suffixCode4 (liftArith421 a) columns sem x p)).2.cut = .sumcheck (.extraMask r)) : r = 9 := by
  obtain ⟨o,path,he⟩ := suffixCode4_eval (liftArith421 a) columns sem x H p
  rw [he] at cut_added
  cases hc : o.cut with
  | some why =>
    simp only [hc,finishSum4,Cut4.sumcheck.injEq] at cut_added
    subst why
    exact extra_only_round9_21 a columns sem x H 10 0 _ o path r hc
  | none =>
    simp only [hc,finishCircle4] at cut_added
    split at cut_added <;> cases cut_added

#print axioms prefix_execution_length70
#print axioms lifted_suffix_extra70
end PTOP.AspisPrivacyCertificate62
