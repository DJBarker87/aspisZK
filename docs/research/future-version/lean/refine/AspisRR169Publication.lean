import AspisRR167BlindnessObstruction
import AspisRR168Transport

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round169
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- Two genuine parent roots, with unopened left children and public right children.
Only the roots are returned; there is no adversary oracle query. -/
def publishParents (left right : State) : Program Bytes State (State × State) :=
  .ask (Fixed.nodeAddress left 0) fun rootLeft =>
    .ask (Fixed.nodeAddress right 0) fun rootRight => .done (rootLeft,rootRight)

def equalRoots (r : View Bytes State (State × State)) : ℚ :=
  if r.2.1 = r.2.2 then 1 else 0

/-- The observable is a function of the published roots alone. -/
theorem publication_test (left right : State) :
    lazyMean (publishParents left right) emptyTable equalRoots =
      lazyMean (Round167.parentTest left right) emptyTable
        (fun r => if r.2 then (1:ℚ) else 0) := by
  simp only [publishParents,Round167.parentTest,lazyMean,equalRoots]
  apply mean_congr
  intro root
  split <;> simp only [lazyMean,Bool.decide_coe,ite_true,decide_eq_true_eq]

/-- Alias of honest parent inputs is visible in publication before any suffix. -/
theorem publication_alias (label : State) :
    lazyMean (publishParents label label) emptyTable equalRoots = 1 := by
  rw [publication_test]
  exact Round167.parent_test_same label

/-- Different unopened children give different parent inputs, but their root
answers can still coincide with the ordinary random-oracle probability. -/
theorem publication_distinct (left right : State) (different : right ≠ left) :
    lazyMean (publishParents left right) emptyTable equalRoots =
      1 / (Fintype.card State : ℚ) := by
  rw [publication_test]
  exact Round167.parent_test_different left right different

/-- The corrected address stopping set classifies BOTH honest writes. -/
theorem publication_write_shape (left right : State) (H : Bytes → State)
    (entry : Bytes × State) (mem : entry ∈ (eval H (publishParents left right)).1) :
    Round56.SuppliedLabel entry.1 left ∨ Round56.SuppliedLabel entry.1 right := by
  simp only [publishParents,eval,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact Or.inl (Round167.parent_supplies_guess left)
  · exact Or.inr (Round167.parent_supplies_guess right)

/-- An empty arbitrary-observation suffix issues no input and cannot trigger
any stopping rule. The root publication has already happened. -/
theorem empty_suffix_safe (danger : Bytes → Prop) (roots : State × State) :
    Round167.stopBefore danger (.done roots : Program Bytes State (State × State)) =
      .done (some roots) := rfl

/-- Counterexample to exact label-independent publication, even when every
honest parent address is label-bearing and no suffix input is issued. This
is a finding about the requested class, not a terminal-event lower bound. -/
theorem publication_blindness_counterexample :
    lazyMean (publishParents 0 0) emptyTable equalRoots = 1 ∧
    lazyMean (publishParents (fun _ => 1) 0) emptyTable equalRoots =
      1/(2:ℚ)^256 ∧
    lazyMean (publishParents 0 0) emptyTable equalRoots ≠
      lazyMean (publishParents (fun _ => 1) 0) emptyTable equalRoots := by
  have ne : (0 : State) ≠ (fun _ => 1) := by
    intro eq
    have atZero := congrFun eq 0
    norm_num at atZero
  have different := publication_distinct (fun _ => 1) 0 ne
  have card := Round168.seed_card
  rw [card,Nat.cast_pow,Nat.cast_ofNat] at different
  refine ⟨publication_alias 0,different,?_⟩
  rw [publication_alias,different]
  norm_num

#print axioms publication_test
#print axioms publication_alias
#print axioms publication_distinct
#print axioms publication_write_shape
#print axioms empty_suffix_safe
#print axioms publication_blindness_counterexample
end AspisRR.Round169
end
