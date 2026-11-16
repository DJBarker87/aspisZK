import AspisDigOracleDomain

/-! Arbitrary total extensions outside a finite model support. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Extension
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleFiniteSupport AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

def extendWith (s : Finset Bytes) (h : {q // q ∈ s} → State)
    (g : Bytes → State) (q : Bytes) : State :=
  if hq : q ∈ s then h ⟨q,hq⟩ else g q

theorem extendWith_constant (s : Finset Bytes) (h : {q // q ∈ s} → State)
    (fallback : State) : extendWith s h (fun _ => fallback) = extend s h fallback := rfl

/-- The entire model view, including ordered requests and replies, is unchanged
by replacing the extension outside its support. -/
theorem eval_extendWith {O : Type} (p : Program Bytes State O)
    (s : Finset Bytes) (hs : support p ⊆ s) (h : {q // q ∈ s} → State)
    (g : Bytes → State) (fallback : State) :
    eval (extendWith s h g) p = eval (extend s h fallback) p := by
  conv_lhs => rw [← rename_restrict p s hs]
  rw [eval_rename, eval_restrict]
  have heq : extendWith s h g ∘ Subtype.val = h := by
    funext q
    simp only [Function.comp_apply, extendWith, q.property, dite_true]
  rw [heq]

theorem finite_support_extension_law {O : Type} (p : Program Bytes State O)
    (s : Finset Bytes) (hs : support p ⊆ s) (g : Bytes → State)
    (observe : View Bytes State O → ℚ) :
    mean (fun h : {q // q ∈ s} → State => observe (eval (extendWith s h g) p)) =
      lazyMean p (fun _ => none) observe := by
  calc
    _ = mean (fun h : {q // q ∈ s} → State =>
        observe (eval (extend s h (g [])) p)) := by
      apply mean_congr
      intro h
      rw [eval_extendWith p s hs h g (g [])]
    _ = _ := finite_support_oracle_law p s hs (g []) observe

#print axioms extendWith_constant
#print axioms eval_extendWith
#print axioms finite_support_extension_law
end AspisRefine.Extension
