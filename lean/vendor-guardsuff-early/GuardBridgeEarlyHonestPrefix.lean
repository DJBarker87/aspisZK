import GuardBridgeEarlyDRounds2

/-! Exact indexed-round formula for the existing honestRounds producer.
This joins suffix-polynomial calculations to the specification's actual
round recursion, without an added prefix/source equation. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyHonestPrefix
open PTOP.EarlyRows
variable {F : Type*} [Field F]

theorem honestRounds_at (encode : (F → F) →ₗ[F] Wire F) (n : Nat)
    (alpha : Fin n → F) (O : List F → F) (i : Fin n) :
    honestRounds encode n alpha O i =
      encode (fun X => cube (n-1-i.val)
        (fun s => O ((List.ofFn alpha).take i.val++X::s))) := by
  induction n generalizing O with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [honestRounds]
    · change honestRounds encode n (fun i => alpha i.succ)
        (fun s => O (alpha 0::s)) j = _
      rw [ih]
      have hs : n-1-j.val=n+1-1-(j.val+1) := by omega
      simp only [Fin.val_succ]
      rw [← hs]
      congr 1
      funext X
      apply congrArg (cube (n-1-j.val))
      funext s
      simp [List.ofFn_succ]

theorem prefix_length (n : Nat) (alpha : Fin n → F) (i : Fin n) :
    ((List.ofFn alpha).take i.val).length=i.val := by
  simp [List.length_take, min_eq_left (Nat.le_of_lt i.isLt)]

#print axioms honestRounds_at
#print axioms prefix_length
end PTOP.GuardBridgeEarlyHonestPrefix
