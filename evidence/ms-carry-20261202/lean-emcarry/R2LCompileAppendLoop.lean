import R2LCompileCanonicalBridge
import CompilerRowCarry30

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 incremental_merkle
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def CanonicalDigests {n : Usize} (a : Array (Array aspis_core.field.M31 8#usize) n) : Prop :=
  ∀ d ∈ a.val, I1.CanonDigest d

/-- Successful-step invariant for the exact emitted append body. Parent errors,
array failures and all other nonreturns are left intact, not assumed absent. -/
theorem append_step_canonical (index : U64)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (carry : Array aspis_core.field.M31 8#usize) (level : Usize)
    (he : CanonicalDigests empty) (hf : CanonicalDigests frontier) (hc : I1.CanonDigest carry) :
    I1.Returns (fun r => match r with
      | .cont x => CanonicalDigests x.1 ∧ I1.CanonDigest x.2.1
      | .done x => CanonicalDigests x.1 ∧ I1.CanonDigest x.2.1)
      (append_one_core_v1_loop.body index empty frontier carry level) := by
  intro r hr
  unfold append_one_core_v1_loop.body at hr
  split at hr
  · simp only [lift,bind_ok] at hr
    split at hr
    · obtain ⟨a,ha,hr⟩ := I1.bind_returns _ _ _ hr
      have hca := I1.array_index_preserves I1.CanonDigest frontier hf level a ha
      obtain ⟨parent,hparent,hr⟩ := I1.bind_returns _ _ _ hr
      have hcp := I1.tree_parent_closure a carry parent hca hc hparent
      obtain ⟨z,hz,hr⟩ := I1.bind_returns _ _ _ hr
      have hcz := I1.array_index_preserves I1.CanonDigest empty he level z hz
      obtain ⟨updated,hu,hr⟩ := I1.bind_returns _ _ _ hr
      have hcu := I1.array_update_preserves I1.CanonDigest frontier hf level z hcz updated hu
      cases Result.ok_injective hr
      exact ⟨hcu,hcp⟩
    · cases Result.ok_injective hr
      exact ⟨hf,hc⟩
  · cases Result.ok_injective hr
    exact ⟨hf,hc⟩

/-- Partial correctness at every starting level: all returned frontier and carry
words are canonical. This is not a totality or whole-loop result specification. -/
theorem append_loop_canonical (index : U64)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (carry : Array aspis_core.field.M31 8#usize) (level : Usize)
    (he : CanonicalDigests empty) (hf : CanonicalDigests frontier) (hc : I1.CanonDigest carry) :
    I1.Returns (fun x => CanonicalDigests x.1 ∧ I1.CanonDigest x.2.1)
      (append_one_core_v1_loop index empty frontier carry level) := by
  unfold append_one_core_v1_loop
  apply I1.loop_return_invariant
    (fun x => append_one_core_v1_loop.body index empty x.1 x.2.1 x.2.2)
    (fun x => CanonicalDigests x.1 ∧ I1.CanonDigest x.2.1)
    (fun x => CanonicalDigests x.1 ∧ I1.CanonDigest x.2.1) ?_
    (frontier,carry,level) ⟨hf,hc⟩
  rintro ⟨fr,ca,lv⟩ ⟨hfr,hca⟩
  dsimp only at *
  intro r hr
  have h := append_step_canonical index empty fr ca lv he hfr hca r hr
  cases r <;> exact h

#print axioms append_step_canonical
#print axioms append_loop_canonical
end PTOP.R2L.Compile
