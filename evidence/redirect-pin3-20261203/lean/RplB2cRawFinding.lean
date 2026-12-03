import RplB2cRaw

/-! Finding: raw-H closure cannot be inferred for an arbitrary programmed
starting state. This uses actual treeTasks/readTasks and a finite prior patch
list, not an alternate reader. It is a read-phase counterexample; it does not
assert a success-mass lower bound or construct payment-side premises. -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ManySpend.Rpl.B2c
open HonestCall HonestCall.Rev2
open PVSim PVSim.Causal PVSim.Prelude V1Close PTOP.ComposeReplayX
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3

theorem execute_constant (w : State) (tasks : List Task) :
    (execute (fun _ => w) tasks (fun _ _ => w)).1 = (fun _ _ => w) := by
  induction tasks with
  | nil => rfl
  | cons a rest ih =>
    have set : setLabel (fun _ _ => w) a.target w = (fun _ _ => w) := by
      funext b n
      simp [setLabel]
    change (execute (fun _ => w) rest (setLabel (fun _ _ => w) a.target w)).1 = _
    rw [set]
    exact ih

theorem execute_oracle_congr (K H : Bytes → State) (tasks : List Task) (before : TreeReader)
    (agree : ∀ e ∈ (execute K tasks before).2, H e.2.1 = K e.2.1) :
    execute H tasks before = execute K tasks before := by
  induction tasks generalizing before with
  | nil => rfl
  | cons a rest ih =>
    have first := agree (a,a.address before,K (a.address before)) List.mem_cons_self
    dsimp only [execute]
    rw [first,ih _ (fun e he => agree e (List.mem_cons_of_mem _ he))]

/-- Every listed prior patch has the same answer and owner; repeats are harmless. -/
theorem findPatch_constant (w : State) (addresses : List Bytes) (a : Bytes) (ha : a ∈ addresses) :
    findPatch (addresses.map (fun b => (b,w,0))) a = some (w,0) := by
  induction addresses with
  | nil => cases ha
  | cons b rest ih =>
    by_cases eq : b = a
    · simp only [List.map_cons,findPatch,eq,ite_true]
    · rw [List.map_cons,findPatch,if_neg eq]
      exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm eq))

def priorPatches (w : State) (pub : PVSim.Causal.Publication) : List (Bytes × State × Nat) :=
  ((execute (fun _ => w) (treeTasks pub) (fun _ _ => w)).2.map (fun e => e.2.1)).map (fun a => (a,w,0))

theorem execute_effective_constant (v w : State) (pub : PVSim.Causal.Publication) :
    (execute (effective (priorPatches w pub) (fun _ => v)) (treeTasks pub) (fun _ _ => w)).1 =
      (fun _ _ => w) := by
  rw [execute_oracle_congr (fun _ => w) _ _ _ (by
    intro e he
    rw [effective,priorPatches,findPatch_constant w _ e.2.1 (List.mem_map.mpr ⟨e,he,rfl⟩)])]
  exact execute_constant w (treeTasks pub)

theorem digest_constant {n : Nat} (node : State → State → Bytes) (v : State) (p : WOpening Bytes State n) :
    p.digest node (fun _ => v) = v := by cases p <;> rfl

/-- An exact below-root read phase with finite prior patches can close under
its effective oracle and fail to close at the same patch under raw H. -/
theorem raw_closing_counterexample (v w : State) (different : v ≠ w)
    (pub : PVSim.Causal.Publication) (q : QueryOpening8) (hq : q ∈ pub.openings) (t : Fin 3) :
    let K := effective (priorPatches w pub) (fun _ => v)
    let after := (execute K (treeTasks pub) (fun _ _ => w)).1
    ¬ ProviderClosingPoint (fun _ => v) (rootPatch after t) (labels after t 18 0)
      (subtree after pub t 0) (subtree after pub t 1) (own after pub t) := by
  dsimp only
  rw [execute_effective_constant v w pub]
  intro h
  have close := h.2 _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
  change (path (leafAddress (opening q t)) (fun _ => w) 18 (opening q t).position).address node (fun _ => v) =
    node w w at close
  rw [path] at close
  split at close
  · simp only [Opening.address,digest_constant] at close
    exact different ((PTOP.ComposeSeparation34P.parent_operands34 v w w w).mp close).1
  · simp only [Opening.address,digest_constant] at close
    exact different ((PTOP.ComposeSeparation34P.parent_operands34 w v w w).mp close).2

#print axioms execute_constant
#print axioms execute_oracle_congr
#print axioms findPatch_constant
#print axioms execute_effective_constant
#print axioms raw_closing_counterexample
end ManySpend.Rpl.B2c
