import F2AverageSealOrder
import F2AverageDecision
import F2NightOwnerKey
import F2MorningCallerNotes

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation

open M31AcceptFiber (Word)
abbrev Tape := List RawFillCell

def little (b : ExactBytes 4) : Word :=
  let v := b.val.foldr (fun x acc => x.val + 256 * acc) 0
  ⟨v % 2^32,Nat.mod_lt _ (by decide)⟩

def word (x : RawFillCell) : Option Word := (x 4).map little

theorem suffix (raw : Raw) (n : Nat) :
    (readWords raw n).2.IsSuffix raw ∧
    (∀ xs, (readWords raw n).1 = .returned xs → (readWords raw n).2.length + n ≤ raw.length) := by
  induction raw generalizing n with
  | nil => cases n <;> simp [readWords]
  | cons w t ih =>
    cases n with
    | zero => simp [readWords]
    | succ n =>
      rw [readWords]
      cases nativeWordDecode w with
      | entropyError => exact ⟨List.suffix_cons _ _,fun _ h => by cases h⟩
      | reject =>
        obtain ⟨hs,hl⟩ := ih (n+1)
        exact ⟨hs.trans (List.suffix_cons _ _),fun xs h => (hl xs h).trans (Nat.le_succ _)⟩
      | accepted a =>
        obtain ⟨hs,hl⟩ := ih n
        refine ⟨hs.trans (List.suffix_cons _ _),?_⟩
        cases hy : readWords t n with
        | mk out tail =>
          rw [hy] at hl
          cases out with
          | entropyError | exhausted => intro _ h; cases h
          | returned xs =>
            intro _ _
            exact Nat.succ_le_succ (hl xs rfl)

theorem salt_bounds (a : Tuple) (k : Nat) (raw : Raw) :
    let out := run poseidonPermutation (slot a k raw)
    out.2.IsSuffix raw ∧
    (out.1 = .triggered → out.2.length + 8*k ≤ raw.length) ∧
    (∀ s cm, out.1 = .selected s cm →
      out.2.length + 8 ≤ raw.length ∧ a.commit s = cm ∧ cm 7 ≠ 0) := by
  induction k generalizing raw with
  | zero => simp [slot,run]
  | succ k ih =>
    obtain ⟨hs,hl⟩ := suffix raw 8
    rw [slot]
    cases hy : readWords raw 8 with
    | mk out t =>
      rw [hy] at hs hl
      cases out with
      | entropyError | exhausted => exact ⟨hs,(by intro h; cases h),fun _ _ h => by cases h⟩
      | returned xs =>
        have hlen : t.length + 8 ≤ raw.length := hl xs rfl
        have hc : run poseidonPermutation (noteCommitmentQ a.owner a.value.val a.asset (saltOf xs)) =
            a.commit (saltOf xs) :=
          (congrArg Prod.fst (eval_noteCommitment poseidonPermutation a.owner a.value.val a.asset
            (saltOf xs))).trans (noteCommitmentP_fst _ _ _ _)
        dsimp only
        rw [run_bind,hc]
        split
        · obtain ⟨ht,hk,ho⟩ := ih t
          refine ⟨ht.trans hs,fun h => ?_,fun s cm he => ?_⟩
          · have := hk h
            omega
          · obtain ⟨hz,hm⟩ := ho s cm he
            exact ⟨hz.trans (by omega),hm⟩
        · rename_i hn
          refine ⟨hs,(by intro h; cases h),fun s cm he => ?_⟩
          cases he
          exact ⟨hlen,rfl,hn⟩

theorem enough (a : Tuple) (raw : Raw) :
    (run poseidonPermutation (slot a (raw.length+1) raw)).1 ≠ .triggered := by
  intro h
  have := (salt_bounds a (raw.length+1) raw).2.1 h
  omega

#print axioms suffix
#print axioms salt_bounds
#print axioms enough
end AspisE2E.F2Average.Browser
