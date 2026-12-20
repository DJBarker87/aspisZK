import F2AverageCursor

/-! Exactly k rejections in source order, ending at a specified suffix.
Neither an unavailable limb nor an earlier accepted note can satisfy it. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open Classical F2Morning WitnessHardnessN1
open M31RetryOutputFiber (Value)
open AspisV8R15.ExactTowerBase (P)

def reads : Raw → List Value → Raw → Prop
  | t, [], r => t = r
  | [], _::_, _ => False
  | w::t, v::vs, r =>
    match nativeWordDecode w with
    | .entropyError => False
    | .reject => reads t (v::vs) r
    | .accepted a => a = v ∧ reads t vs r

theorem reads_append (t : Raw) (a b : List Value) (r : Raw) :
    reads t (a ++ b) r ↔ ∃ u, reads t a u ∧ reads u b r := by
  induction t generalizing a with
  | nil => cases a <;> simp [reads]
  | cons w t ih =>
    cases a with
    | nil => simp [reads]
    | cons x xs =>
      cases he : nativeWordDecode w <;> simp [reads,he,ih,and_assoc,exists_and_left]
      exact ih (x::xs)

theorem readWords_iff (t : Raw) {n : Nat} (xs : Fin n → Value) (r : Raw) :
    readWords t n = (.returned xs,r) ↔ reads t (List.ofFn xs) r := by
  induction t generalizing n with
  | nil =>
    cases n with
    | zero => simp [readWords,reads,Subsingleton.elim xs Fin.elim0,eq_comm]
    | succ n => simp [readWords,reads,List.ofFn_succ]
  | cons w t ih =>
    cases n with
    | zero => simp [readWords,reads,Subsingleton.elim xs Fin.elim0]
    | succ n =>
      rw [readWords,List.ofFn_succ,reads]
      cases he : nativeWordDecode w with
      | entropyError => simp
      | reject => simpa only [List.ofFn_succ] using ih xs
      | accepted a =>
        have e := ih (Fin.tail xs)
        cases hy : readWords t n with
        | mk o rest =>
          rw [hy] at e
          change _ ↔ a = xs 0 ∧ reads t (List.ofFn (Fin.tail xs)) r
          rw [← e]
          cases o with
          | entropyError | exhausted => simp [addHead]
          | returned ys =>
            have hc : (Fin.cons a ys : Fin (n+1) → Value) = xs ↔ a = xs 0 ∧ ys = Fin.tail xs := by
              constructor
              · rintro rfl; simp
              · rintro ⟨rfl,rfl⟩; exact Fin.cons_self_tail _
            simp [addHead,hc,and_assoc]

def limbs (s : Key) (j : Fin 8) : Value := (ZMod.finEquiv P).symm (s j)

theorem blocks_order {k : Nat} (t : Fin k → Key) :
    List.ofFn ((blocks k).symm t) =
      (List.ofFn fun i => List.ofFn (limbs (t i))).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have e : ∀ (h : i.val * 8 + j.val < k*8),
      (⟨i.val*8+j.val,h⟩ : Fin (k*8)) = finProdFinEquiv (i,j) := by
    intro h
    apply Fin.ext
    change _ = j.val + 8*i.val
    ring
  rw [e]
  change (ZMod.finEquiv P).symm (t (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2) = _
  rw [Equiv.symm_apply_apply]
  rfl

def saltPrefix (c : Key → Key) : Nat → Raw → Raw → Prop
  | 0, t, r => t = r
  | k+1, t, r => ∃ s u, readWords t 8 = (.returned (limbs s),u) ∧
      rejects c s ∧ saltPrefix c k u r

theorem saltPrefix_iff (c : Key → Key) (k : Nat) (t r : Raw) :
    saltPrefix c k t r ↔ ∃ v : Fin k → Key,
      readWords t (k*8) = (.returned ((blocks k).symm v),r) ∧ allReject c v := by
  simp_rw [readWords_iff,blocks_order]
  induction k generalizing t with
  | zero =>
    simp [saltPrefix,reads,allReject]
  | succ k ih =>
    constructor
    · rintro ⟨s,u,hu,hs,ht⟩
      obtain ⟨v,hv,hr⟩ := (ih u).mp ht
      refine ⟨Fin.cons s v,?_,?_⟩
      · simp only [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.flatten_cons]
        exact (reads_append _ _ _ _).mpr ⟨u,(readWords_iff _ _ _).mp hu,hv⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hs
        · simpa using hr j
    · rintro ⟨v,hv,hr⟩
      rw [List.ofFn_succ,List.flatten_cons,reads_append] at hv
      obtain ⟨u,hu,ht⟩ := hv
      exact ⟨v 0,u,(readWords_iff _ _ _).mpr hu,hr 0,(ih u).mpr
        ⟨fun j => v j.succ,ht,fun j => hr j.succ⟩⟩

#print axioms reads_append
#print axioms readWords_iff
#print axioms blocks_order
#print axioms saltPrefix_iff
end AspisE2E.F2Average
