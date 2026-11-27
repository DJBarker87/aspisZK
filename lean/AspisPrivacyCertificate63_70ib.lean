import AspisPrivacyCertificate63_70hx

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A reached semantic continuation cannot manufacture a prelude refusal. -/
theorem semantic_not_prelude70 (x : AspisRR.Public) (H : Hash) (attempt : Nat) (coins : Coins)
    (store : Store) (r : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (why : Rejection) :
    (eval H (semanticCode x attempt coins store r state prior helper pad enc mask)).2.outcome ≠
      .stopped (.prelude why) := by
  rw [semanticCode_eval]
  unfold semanticFrom3
  dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (intro e; cases e)

/-- Original prefix receipt shapes, including every rejection, with no
successful-prefix assumption or count premise. -/
theorem prefix_execution_shape70 (d : AttemptData) (x : AspisRR.Public) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    let p := (eval H (prefixExecution9 d x helper padding enc mask)).2
    (∃ why, p.1.outcome = .Rejected why ∧ p.2 = none) ∨
    (∃ ready run, p.1.outcome = .Accepted ready ∧ p.2 = some run ∧
      ∀ why, run.outcome ≠ .stopped (.prelude why)) := by
  simp only [prefixExecution9,eval_bind]
  cases hp : (eval H (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome with
  | Rejected why =>
    simp only [hp,eval]
    exact Or.inl ⟨why,rfl,True.intro⟩
  | Accepted ready =>
    simp only [hp,eval_bind,eval]
    refine Or.inr ⟨ready,_,rfl,rfl,?_⟩
    intro why
    exact semantic_not_prelude70 _ _ _ _ _ _ _ _ _ _ _ _ why

#print axioms semantic_not_prelude70
#print axioms prefix_execution_shape70
end PTOP.AspisPrivacyCertificate62
