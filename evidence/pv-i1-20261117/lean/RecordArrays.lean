import ValueEntries
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- Explicit std law, restricted to return-only invariant transport. -/
def StdFromFnPreserves : Prop :=
  ∀ (α C : Type) (n : Usize) (inst : core.ops.function.FnMut C Usize α)
    (P : α → Prop) (Inv : C → Prop) (c : C) (out : Array α n),
    Inv c →
    (∀ c i x c', Inv c → inst.call_mut c i = ok (x, c') → P x ∧ Inv c') →
    core.array.from_fn n inst c = ok out → ∀ x ∈ out.val, P x

theorem raw_conversion_closure (std : StdFromFnPreserves) : RawConversionClosure := by
  intro d out hd h
  unfold raw at h
  apply std _ _ _ _ CanonM CanonDigest d out hd ?_ h
  intro c i x c' hc he
  change (do
    let m ← Array.index_usize c i
    ok (m, c)) = ok (x, c') at he
  obtain ⟨m, hm, he⟩ := bind_returns _ _ _ he
  have cm := array_index_preserves CanonM c hc i m hm
  have eq := Result.ok_injective he
  cases eq
  exact ⟨cm, hc⟩

#print axioms raw_conversion_closure
end I1
