import AspisHonestNodeTrace
import AspisHonestPathTrace
import AspisHonestSpend

/-! Membership-node hash outputs and path rows share one symbolic recurrence.
The existing fixed node-block schedule is retained. Only the anchor binding
is established here; the other public digest calls and the copy registry
are separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMembershipTrace
open R0P
variable {K : Type} [Field K]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

def level (block : Fin 57) : Fin 24 :=
  if h : 4 ≤ block.val ∧ block.val < 25 then ⟨block.val-4, by omega⟩
  else if h : 54 ≤ block.val then ⟨21+(block.val-54), by omega⟩ else 0

theorem level_nodeBlock (i : Fin 24) : level (nodeBlock i) = i := by
  by_cases h : i.val < 21
  · have hb : nodeBlock i = ⟨4+i.val, by omega⟩ := by simp [nodeBlock, h]
    rw [hb, level, dite_eq_left (show 4 ≤ 4+i.val ∧ 4+i.val < 25 by omega)]
    apply Fin.ext
    change 4+i.val-4 = i.val
    omega
  · have hb : nodeBlock i = ⟨54+(i.val-21), by omega⟩ := by simp [nodeBlock, h]
    rw [hb, level, dite_eq_right (show ¬ (4 ≤ 54+(i.val-21) ∧ 54+(i.val-21) < 25) by omega),
      dite_eq_left (show 54 ≤ 54+(i.val-21) by omega)]
    apply Fin.ext
    change 21+(54+(i.val-21)-54) = i.val
    omega

def current (leaf : Digest K) (path : Fin 24 → Bool × Digest K) : Fin 24 → Digest K :=
  fun i => merkleRootAux leaf path i.val

def left (leaf : Digest K) (path : Fin 24 → Bool × Digest K) (block : Fin 57) : Digest K :=
  if (path (level block)).1 then (path (level block)).2 else current leaf path (level block)

def right (leaf : Digest K) (path : Fin 24 → Bool × Digest K) (block : Fin 57) : Digest K :=
  if (path (level block)).1 then current leaf path (level block) else (path (level block)).2

def trace (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) : Trace K :=
  HonestNodeTrace.trace pub (HonestPathTrace.fill A (current leaf path) path)
    (left leaf path) (right leaf path)

/-- Each node output is exactly the next current digest used by membership. -/
theorem node_output (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 24) :
    digestOf (poseidonState (trace pub A leaf path) (nodeBlock i) 11) =
      merkleRootAux leaf path (i.val+1) := by
  rw [trace, HonestNodeTrace.output pub _ _ _ _ (nodeBlock_node i)]
  simp only [left, right, level_nodeBlock, current, merkleRootAux, dite_eq_left i.isLt]
  cases (path i).1 <;> rfl

/-- The final node occupies the actual anchor digest address, block 56 row 11. -/
theorem anchor_output (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) (i : Fin 8) :
    trace pub A leaf path (i.castAdd 21) 907 = merkleRoot leaf path i := by
  have h := congrFun (node_output pub A leaf path ⟨23, by omega⟩) i
  exact h

theorem preserves_late (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) (c : Fin 29) (b : Fin 1024)
    (hb : 57 ≤ b.val/16) :
    trace pub A leaf path c b = HonestPathTrace.fill A (current leaf path) path c b := by
  rw [trace, HonestNodeTrace.trace, HonestScheduleTrace.preserves_late _ _ _ _ hb]
  simp only [HonestNodeTrace.seed, dif_neg (show ¬ (b.val/16 < 57 ∧ ScheduleNode (b.val/16)) by omega)]

/-- Path residuals and hash outputs are now attached to the same trace. -/
theorem path_holds (pub : Public K) (A : Trace K) (leaf : Digest K)
    (path : Fin 24 → Bool × Digest K) : Holds pathFamily pub (trace pub A leaf path) := by
  have hp := (path_holds_iff pub (HonestPathTrace.fill A (current leaf path) path)).mp
    (HonestPathTrace.path_holds pub A (current leaf path) path)
  rw [path_holds_iff]
  intro b hb
  have hb' := hb
  unfold PathRow at hb'
  have hlt : b.val+1 < 1024 := by omega
  have hd : (b.val+1)/16 = b.val/16 := by omega
  have hread (c : Fin 29) : trace pub A leaf path c b =
      HonestPathTrace.fill A (current leaf path) path c b :=
    preserves_late _ _ _ _ _ _ hb'.1
  have hsucc (c : Fin 29) : trace pub A leaf path c (succRow b) =
      HonestPathTrace.fill A (current leaf path) path c (succRow b) := by
    apply preserves_late
    simpa only [succRow, Nat.mod_eq_of_lt hlt, hd] using hb'.1
  simpa only [hread, hsucc] using hp b hb

/-- The chosen spend's actual public anchor, without a digest-binding premise. -/
theorem chosen_anchor (d : HonestSpend.Data) (A : Trace HonestSpend.M31) (i : Fin 8) :
    trace (HonestSpend.statement d) A (HonestSpend.inputCommitment d) HonestSpend.path
      (i.castAdd 21) 907 = (HonestSpend.statement d).anchor i :=
  anchor_output _ _ _ _ i

#print axioms level_nodeBlock
#print axioms node_output
#print axioms anchor_output
#print axioms preserves_late
#print axioms path_holds
#print axioms chosen_anchor
end AspisRefine.HonestMembershipTrace
