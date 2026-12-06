import AspisPrivacyCertificate63_64x

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The finite class encoding loses no tag information. No protocol premise
or path-shape assumption is added. -/
theorem patternTrace_injective64 (n : Nat) :
    Function.Injective (@patternTrace21 n) := by
  intro a b same_added
  cases a with
  | inl f =>
    cases b with
    | inl g =>
      have eq := List.ofFn_injective same_added
      congr 1
      funext i
      exact Sum.inl.inj (congrFun eq i)
    | inr stop =>
      obtain ⟨j,g,last⟩ := stop
      have member : Sum.inr last ∈ patternTrace21 (Sum.inl f : CallPattern21 n) := by
        rw [same_added]
        simp [patternTrace21]
      simp [patternTrace21,List.mem_ofFn] at member
  | inr stop =>
    obtain ⟨j,f,last⟩ := stop
    cases b with
    | inl g =>
      have member : Sum.inr last ∈ patternTrace21 (Sum.inl g : CallPattern21 n) := by
        rw [← same_added]
        simp [patternTrace21]
      simp [patternTrace21,List.mem_ofFn] at member
    | inr stop' =>
      obtain ⟨j',g,last'⟩ := stop'
      have length := congrArg List.length same_added
      simp only [patternTrace21,List.length_append,List.length_ofFn,List.length_singleton] at length
      have indices : j = j' := Fin.ext (by omega)
      subst j'
      have end_eq := congrArg (fun l => l[j.val]?) same_added
      simp only [patternTrace21,List.getElem?_append,List.length_ofFn,Nat.lt_irrefl,ite_false,Nat.sub_self,List.getElem?_cons_zero] at end_eq
      have final_eq : last = last' := Sum.inr.inj (Option.some.inj end_eq)
      subst last'
      have prefix_eq : List.ofFn (fun i => (Sum.inl (f i) : PathClass21)) =
          List.ofFn (fun i => (Sum.inl (g i) : PathClass21)) :=
        List.append_cancel_right same_added
      have fg : f = g := by
        have eq := List.ofFn_injective prefix_eq
        funext i
        exact Sum.inl.inj (congrFun eq i)
      subst g
      rfl

#print axioms patternTrace_injective64
end PTOP.AspisPrivacyCertificate62
