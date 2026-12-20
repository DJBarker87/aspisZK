import F2AverageOnline

/-! Challenge-only selector. Run the supplied preparation, then expose
the selected state before its answer, enforcing a shared hard budget.
No candidate produced by the checked scan is an input to the selector. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average
open IdealKeyRecovery F2WitnessIdeal F2CountExt WitnessHardnessN1
open AspisV8R15.ExactTowerBase (M31Exact)
open R0P (poseidonPermutation)

def capKey : Nat → PermQ M31Exact Key → PermQ M31Exact Key
  | _, .ret v => .ret v
  | 0, .query _ _ => .ret 0
  | n+1, .query x k => .query x (fun y => capKey n (k y))

theorem capKey_exact (F : PState → PState) (N : Nat) (p : PermQ M31Exact Key) :
    qs F (capKey N p) = (qs F p).take N ∧
      ((qs F p).length ≤ N → run F (capKey N p) = run F p) := by
  induction N generalizing p with
  | zero => cases p <;> simp [capKey,qs,run]
  | succ n ih =>
    cases p with
    | ret => simp [capKey,qs,run]
    | query x k =>
      obtain ⟨hq,hr⟩ := ih (k (F x))
      simp only [capKey,qs,run,List.take_succ_cons,List.length_cons,Nat.succ_le_succ_iff,hq]
      exact ⟨trivial,hr⟩

structure Prepare (A : Type) where
  salts : A → List Key
  build : A → Key → List Key → PermQ M31Exact (PermQ M31Exact Unit)

namespace Prepare
variable {A : Type} (p : Prepare A)

def select (N j : Nat) : KeyRecoveryAlg A where
  salts := p.salts
  run := fun F pk ns a =>
    let t := capKey N ((p.build a pk ns).bind (readKey j))
    (run F t,(qs F t).length)

theorem count (N j : Nat) : (p.select N j).CountLe N := by
  intro pk ns a
  change (qs poseidonPermutation (capKey N ((p.build a pk ns).bind (readKey j)))).length ≤ _
  rw [(capKey_exact _ _ _).1,List.length_take]
  exact min_le_left _ _

def pre (a : A) (k : Key) :=
  p.build a (R0P.ownerKey k) ((p.salts a).map (R0P.nullifierHash k))

def inputs (a : A) (k : Key) : List PState :=
  qs poseidonPermutation (run poseidonPermutation (p.pre a k))

def cost (a : A) (k : Key) := (qs poseidonPermutation (p.pre a k)).length

theorem select_trace (N j : Nat) (a : A) (k : Key) :
    let t := capKey N ((p.pre a k).bind (readKey j))
    qs poseidonPermutation t =
      (qs poseidonPermutation (p.pre a k) ++ (p.inputs a k).take j).take N := by
  dsimp only
  rw [(capKey_exact _ _ _).1,qs_bind,readKey_prefix]
  rfl

theorem selects (N j : Nat) (a : A) (k : Key)
    (hb : p.cost a k + j ≤ N)
    (ht : (p.inputs a k)[j]? = some (ownerState k)) :
    ((p.select N j).output k a).1 = k := by
  let t := (p.pre a k).bind (readKey j)
  have hc : (qs poseidonPermutation t).length ≤ N := by
    unfold t
    rw [qs_bind,readKey_prefix,List.length_append,List.length_take]
    exact (Nat.add_le_add_left (min_le_left _ _) _).trans hb
  change run poseidonPermutation (capKey N t) = k
  rw [(capKey_exact _ _ _).2 hc]
  unfold t
  rw [run_bind]
  exact readKey_at _ _ _ _ ht

def reaches (N : Nat) (a : A) (k : Key) :=
  ∃ j : Fin 8000, p.cost a k + j.val ≤ N ∧ (p.inputs a k)[j.val]? = some (ownerState k)

theorem reaches_of_mem (N : Nat) (a : A) (k : Key)
    (ht : ownerState k ∈ p.inputs a k) (hl : (p.inputs a k).length ≤ 8000)
    (hb : p.cost a k + (p.inputs a k).length ≤ N + 1) :
    p.reaches N a k := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ht
  refine ⟨⟨j,hj.trans_le hl⟩,by dsimp; omega,?_⟩
  rw [List.getElem?_eq_getElem hj,he]

end Prepare
#print axioms capKey_exact
#print axioms Prepare.count
#print axioms Prepare.select_trace
#print axioms Prepare.selects
#print axioms Prepare.reaches_of_mem
end AspisE2E.F2Average
