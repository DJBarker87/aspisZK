import F2AverageProduction
import F2NightObservedWidth

/-! Stop immediately before a selected query. Preserve the exact
ordered prefix and do not ask for the selected answer. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open IdealKeyRecovery F2WitnessIdeal F2CountExt WitnessHardnessN1
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P

variable {X Y R : Type}

def peek : Nat → QProg X Y R → QProg X Y (Option X)
  | _, .ret _ => .ret none
  | 0, .query x _ => .ret (some x)
  | n+1, .query x k => .query x (fun y => peek n (k y))

theorem peek_run (F : X → Y) (n : Nat) (p : QProg X Y R) :
    run F (peek n p) = (qs F p)[n]? ∧ qs F (peek n p) = (qs F p).take n := by
  induction n generalizing p with
  | zero => cases p <;> simp [peek,qs,run]
  | succ n ih =>
    cases p with
    | ret => simp [peek,qs,run]
    | query x k =>
      obtain ⟨hr,hq⟩ := ih (k (F x))
      simp only [peek,qs,run,List.getElem?_cons_succ,List.take_succ_cons,hr,hq,and_self]

def ownerState (k : Key) : PState := absorb (spongeInit 0x4153_0001 8) k

theorem owner_state_key (k : Key) : digestOf (ownerState k) = k := by
  funext i
  let j : Fin 16 := ⟨i.val,by omega⟩
  have h8 : j ≠ 8 := by intro e; have h := congrArg Fin.val e; change i.val = 8 at h; omega
  have h9 : j ≠ 9 := by intro e; have h := congrArg Fin.val e; change i.val = 9 at h; omega
  change absorb (spongeInit 0x4153_0001 8) k j = _
  rw [absorb,dite_eq_left (show j.val < 8 from i.isLt),spongeInit,ite_eq_right h8,ite_eq_right h9,zero_add]

def readKey (n : Nat) (p : PermQ M31Exact R) : PermQ M31Exact Key :=
  (peek n p).map (fun o => (o.map digestOf).getD 0)

theorem readKey_prefix (F : PState → PState) (n : Nat) (p : PermQ M31Exact R) :
    qs F (readKey n p) = (qs F p).take n := by
  rw [readKey,qs_map,(peek_run F n p).2]

theorem readKey_at (F : PState → PState) (n : Nat) (p : PermQ M31Exact R) (k : Key)
    (h : (qs F p)[n]? = some (ownerState k)) :
    run F (readKey n p) = k := by
  rw [readKey,run_map,(peek_run F n p).1,h]
  exact owner_state_key k

theorem readKey_mem (F : PState → PState) (p : PermQ M31Exact R) (k : Key)
    (h : ownerState k ∈ qs F p) (N : Nat) (hb : (qs F p).length ≤ N) :
    ∃ n : Fin N, run F (readKey n.val p) = k ∧
      (qs F (readKey n.val p)).length = n.val := by
  obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp h
  refine ⟨⟨n,lt_of_lt_of_le hn hb⟩,readKey_at F n p k ?_,?_⟩
  · rw [List.getElem?_eq_getElem hn,he]
  · rw [readKey_prefix,List.length_take,min_eq_left hn.le]

#print axioms peek_run
#print axioms owner_state_key
#print axioms readKey_prefix
#print axioms readKey_at
#print axioms readKey_mem
end AspisE2E.F2Average
