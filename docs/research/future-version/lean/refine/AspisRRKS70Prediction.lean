import AspisRRKS70Top

/-! Prediction for the top input of a nodeC path. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS70
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 AspisR1.BinMerkle32Path

theorem take_one_append_singleton {α : Type} (xs : List α) (a : α) (h : xs ≠ []) :
    (xs ++ [a]).take 1 = xs.take 1 := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons x xs => rfl

theorem top_in_head {slots : List (Fin 2)} (path : Path slots)
    (child : Bytes) (H : Bytes → State) :
    top path child H ∈ ((AspisRR.RoundKS23.trace path (H child) H).reverse ++ [child]).take 1 := by
  induction path generalizing child with
  | nil => simp [top, AspisRR.RoundKS23.trace]
  | @cons slot slots s p ih =>
    let next := AspisRR.RoundKS23.node (fillChild slot s (H child))
    have hn : ((AspisRR.RoundKS23.trace p (H next) H).reverse ++ [next]) ≠ [] := by simp
    have hm := ih next
    rw [← take_one_append_singleton _ child hn] at hm
    simpa [top, AspisRR.RoundKS23.trace, next, List.reverse_cons, List.append_assoc] using hm

theorem path_top_in_cut_or_hit {O : Type} {B : Nat}
    (P : Program Bytes State O) (H : Bytes → State) (iv : State)
    (pred : Fin B → Bytes → Option State) (Q : Nat) (j : Fin B) (frame child : Bytes)
    {slots : List (Fin 2)} (path : Path slots)
    (budget : firstReads emptyTable (eval H P).1 ≤ Q)
    (reads : ∀ a ∈ child :: AspisRR.RoundKS23.trace path (H child) H,
      Read (eval H P).1 a)
    (frameRead : Read (eval H P).1 frame)
    (target : pred j frame = some (AspisRR.RoundKS23.fold path (H child) H)) :
    (∀ a ∈ ((AspisRR.RoundKS23.trace path (H child) H).reverse ++ [child]).take 1,
      Read (BinRawByteCutRecovery.cut (eval H P).1 frame) a) ∨
    hitsBad (AllAddressCollision.bad iv pred Q) emptyTable (eval H P).1 := by
  have hr := reads _ (top_mem path child H)
  have ht : pred j frame = some (H (top path child H)) := by simpa only [top_output path child H] using target
  rcases AspisRR.RoundKS69.prediction_in_cut_or_hit P H iv pred Q j frame
      (top path child H) budget hr frameRead ht with cut | hit
  · left
    intro a ha
    have tophead := top_in_head path child H
    have same : a = top path child H := by
      cases hx : ((AspisRR.RoundKS23.trace path (H child) H).reverse ++ [child]) with
      | nil => simp [hx] at ha
      | cons x xs =>
        simp [hx] at ha tophead
        exact ha.trans tophead.symm
    simpa [same] using cut
  · exact Or.inr hit

#print axioms take_one_append_singleton
#print axioms top_in_head
#print axioms path_top_in_cut_or_hit
end AspisRR.RoundKS70
end
