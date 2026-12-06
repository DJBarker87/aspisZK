import Init

/-! A pure equality core: transport a computed value through named input/output
definitions without unfolding the computation. Model consumers supply both
definition equations by reflexivity. -/
namespace PTOP.GuardModel
universe u v

theorem identified_value {X : Type u} {Y : Type v} (f : X → Y) {x : X} {y : Y}
    (Value : f x = y) (input : X) (output : Y)
    (InputDefinition : input = x) (OutputDefinition : output = y) : f input = output :=
  (congrArg f InputDefinition).trans (Value.trans OutputDefinition.symm)

theorem smallest_identified_value : (id : Unit → Unit) () = () :=
  identified_value id rfl () () rfl rfl

#print axioms identified_value
#print axioms smallest_identified_value
end PTOP.GuardModel
