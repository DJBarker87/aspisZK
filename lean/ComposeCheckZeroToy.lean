import ComposeCheckZeroSemantic

/-! Adversarial GENERIC semantic suffix, not an instance23 whole-tape result.
All callbacks here are explicitly displayed; no pole branch is possible. -/
noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw PTOP.ComposeSeparation34P
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable

def oneQ : Semantic.Q := fun _ => 1

theorem add_zeroQ (q : Semantic.Q) : Semantic.add q Semantic.zero = q := by
  funext i
  apply Fin.ext
  exact Nat.mod_eq_of_lt (q i).isLt

theorem zero_addQ (q : Semantic.Q) : Semantic.add Semantic.zero q = q := by
  funext i
  apply Fin.ext
  change (0 + (q i).val) % 2147483647 = (q i).val
  simpa only [Nat.zero_add] using Nat.mod_eq_of_lt (q i).isLt

theorem fold_zeroQ (q : Semantic.Q) (n : Nat) :
    (List.replicate n Semantic.zero).foldl Semantic.add q = q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.foldl_cons, add_zeroQ, ih]

def oneRaw : List Semantic.Q := oneQ :: List.replicate 1023 Semantic.zero

theorem oneRaw_length : oneRaw.length = 1024 := by
  simp only [oneRaw, List.length_cons, List.length_replicate]

theorem oneRaw_sum : Semantic.sum oneRaw = oneQ := by
  simp only [Semantic.sum, oneRaw, List.foldl_cons, zero_addQ, fold_zeroQ]

theorem oneQ_ne_zero : oneQ ≠ Semantic.zero := by
  intro h
  have e := congrArg (fun q : Semantic.Q => (q 0).val) h
  change (1 : Nat) = 0 at e
  omega

theorem padding_zero_any (raw : List Semantic.Q) (hlen : raw.length = 1024) :
    Semantic.applyPadding zeroPadding34 raw = .ok raw := by
  have zz (xs : List Semantic.Q) : xs.zipWith Semantic.add
      (List.replicate xs.length Semantic.zero) = xs := by
    induction xs with
    | nil => rfl
    | cons q xs ih => simp only [List.length_cons, List.replicate_succ,
        List.zipWith_cons_cons, add_zeroQ, ih]
  have mp : (List.finRange 1024).map (fun _ => Semantic.zero) =
      List.replicate 1024 Semantic.zero := by simp
  have fn (xs : List (Fin 1024)) :
      xs.filterMap (fun _ => (none : Option Semantic.Q)) = [] := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.filterMap_cons, ih]
  simp only [Semantic.applyPadding, zeroPadding34, hlen, ne_eq,
    not_true_eq_false, exists_const, ite_true, Semantic.sum]
  rw [mp]
  simp only [fn, List.foldl_nil, not_true_eq_false, true_and, false_or, ite_false]
  rw [← hlen, zz]

/-- Every oracle makes the displayed legal generic helper/padding callbacks
trip helperSum; this is not a defensive malformed-data branch. -/
theorem generic_helperSum_fires (x : AspisRR.Public) (H : Hash)
    (a : Nat) (coins : Coins) (store : Store) (r : Ready) (s : State)
    (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    (semanticFrom3 x H a coins store r s prior (fun _ _ => .ok oneRaw)
      (Semantic.applyPadding zeroPadding34) enc mask).outcome = .stopped .helperSum := by
  simp only [semanticFrom3, padding_zero_any oneRaw oneRaw_length,
    oneRaw_length, ne_eq, not_true_eq_false, ite_false, oneRaw_sum,
    oneQ_ne_zero, not_false_eq_true, ite_true]

/-- No pole can be returned by this particular helper callback. -/
theorem generic_helper_no_pole (lambda chi : Semantic.Q) :
    (fun _ _ : Semantic.Q => (Except.ok oneRaw : Except Semantic.HelperError (List Semantic.Q))) lambda chi ≠
      .error .activePole := by
  intro h
  cases h

/-- Generic validity and this suffix failure coexist. The displayed helper is
not helper23: this result tests the generic interface, not the headline instance. -/
theorem generic_validCov_with_helperSum
    {F E A B Ch C : Type*} [Field F] [Field E] [AddCommGroup A] [AddCommGroup B]
    {n m nq : Nat} (pivot : Fin n → Bool) (base : Subfield F)
    (aSource : A →+ EarlyRows.Columns F n) (bSource : B →+ EarlyRows.Columns F n)
    (bTyped : ∀ b, bSource b ∈ TypedSpecPivot.typedColumns base)
    (issued : C → SpecAttempt.Public F E Ch n m nq)
    (cov : Prop) (clear : C → Prop) (W : C → EarlyRows.Columns F n)
    (x : AspisRR.Public) (H : Hash) (a : Nat) (coins : Coins) (store : Store)
    (r : Ready) (s : State) (prior : List EEvent) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) :
    ComposeFinalW.validCov pivot base aSource bSource (fun _ _ _ => 0)
      bTyped issued cov clear W ∧
    (semanticFrom3 x H a coins store r s prior (fun _ _ => .ok oneRaw)
      (Semantic.applyPadding zeroPadding34) enc mask).outcome = .stopped .helperSum := by
  exact ⟨validCov_zero_terminal pivot base aSource bSource bTyped issued cov clear W,
    generic_helperSum_fires x H a coins store r s prior enc mask⟩

#print axioms oneRaw_sum
#print axioms padding_zero_any
#print axioms generic_helperSum_fires
#print axioms generic_helper_no_pole
#print axioms generic_validCov_with_helperSum
end PTOP.ComposeCheckZero
end
