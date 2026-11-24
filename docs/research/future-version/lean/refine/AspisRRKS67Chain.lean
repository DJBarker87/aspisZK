import AspisRRKS63Cut

/-! The accepted nodeC path, read from root to leaf, is a linked chain. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS67
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.BinMerkle32Path

theorem path_chain_aux (H : Bytes → State) {slots : List (Fin 2)}
    (path : Path slots) (a : Bytes) (suffix : List Bytes)
    (hs : AspisRR.RoundKS63.linked H (a :: suffix)) :
    AspisRR.RoundKS63.linked H
      ((AspisRR.RoundKS23.trace path (H a) H).reverse ++ (a :: suffix)) := by
  induction path generalizing a suffix with
  | nil => simpa [AspisRR.RoundKS23.trace] using hs
  | @cons slot slots s path ih =>
    let n := AspisRR.RoundKS23.node (fillChild slot s (H a))
    have step : AspisRR.RoundKS63.linked H (n :: a :: suffix) := by
      refine ⟨⟨(fillChild slot s (H a)) 0, (fillChild slot s (H a)) 1, slot, ?_, ?_⟩, hs⟩
      · rfl
      · fin_cases slot <;> simp [fillChild]
    simpa only [AspisRR.RoundKS23.trace, List.reverse_cons, List.append_assoc,
      List.singleton_append, n] using ih n (a :: suffix) step

theorem path_chain (H : Bytes → State) {slots : List (Fin 2)}
    (path : Path slots) (a : Bytes) :
    AspisRR.RoundKS63.linked H
      ((a :: AspisRR.RoundKS23.trace path (H a) H).reverse) := by
  simpa using path_chain_aux H path a [] (by simp [AspisRR.RoundKS63.linked])

theorem path_top (H : Bytes → State) {slots : List (Fin 2)}
    (path : Path slots) (v : State) (hne : slots ≠ []) :
    ∃ top rest, (AspisRR.RoundKS23.trace path v H).reverse = top :: rest ∧
      H top = AspisRR.RoundKS23.fold path v H := by
  induction path generalizing v with
  | nil => exact False.elim (hne rfl)
  | @cons slot slots s path ih =>
    let n := AspisRR.RoundKS23.node (fillChild slot s v)
    cases slots with
    | nil =>
      cases path
      refine ⟨n, [], ?_, ?_⟩ <;> rfl
    | cons t ts =>
      obtain ⟨top, rest, ht, hf⟩ := ih (H n) (by simp)
      refine ⟨top, rest ++ [n], ?_, hf⟩
      simp only [AspisRR.RoundKS23.trace, List.reverse_cons, ht, List.cons_append, n]

#print axioms path_top
#print axioms path_chain_aux
#print axioms path_chain
end AspisRR.RoundKS67
end
