import Site37n
import CorollaryFinal36
import CompilerRowBindEntry32b
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The compile return's bank of the semantic trace is `Inv37`: every one of the 16 columns has length 1024 and canonical
entries (the `I1.BankShape` content). -/
theorem inv37_of_bank38 (t : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (h : I1.BankShape t.c1) : Inv37 t := by
  intro i hi
  have hlen : t.c1.val.length = 16 := t.c1.property
  have hh : t.c1[i]! = t.c1.val[i] := by
    rw [Array.getElem!_Nat_eq]; exact getElem!_pos _ i (by omega)
  have hmem : t.c1.val[i] ∈ t.c1.val := List.getElem_mem _
  obtain ⟨h1, h2⟩ := h _ hmem
  rw [hh]
  exact ⟨h1, fun x hx => h2 x hx⟩

/-- Premise (0): `Inv37 compiled.semantic_c1` is derived from the compile return (`I1.i1_target`, both entries). -/
theorem inv37_of_compile38 (platform : I1.PlatformWord64) (payment : Payment32) (compiled : I1.Compilation)
    (h : CompileReturn32 payment compiled) : Inv37 compiled.semantic_c1 := by
  cases payment with
  | PrivateTransfer p =>
    obtain ⟨w, ctx, s, he⟩ := h
    exact inv37_of_bank38 _ ((I1.i1_target platform).1 p w ctx s compiled he).2.2
  | Withdrawal p =>
    obtain ⟨w, ctx, s, he⟩ := h
    exact inv37_of_bank38 _ ((I1.i1_target platform).2 p w ctx s compiled he).2.2

#print axioms inv37_of_compile38
end I3
