import AspisRRSalt147Observed
import AspisRRSalt127Coupling

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt147
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt146

def executedReply {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (H : Bytes → State) : Reply :=
  reply D m.val (tapeOf s m.val)
    (eval (installed D s v H) (call D m.val (tapeOf s m.val)))

/-- The adversary after the actual honest call sees the actual published reply
and its own oracle answers. No honest internal read log is delivered. -/
def afterCall {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) : View Bytes State Input :=
  eval (installed D s v H) (post (executedReply D s v m H))

def selectedOldLeaf {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (H : Bytes → State) : Leaf :=
  familyLeaf f (selectedPayload D v m k f H) (saltsAt v m k f) i.val

def selectedNewLeaf {Private : Type} {n : Nat} (D : OrderedData Private)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) : Leaf :=
  familyLeaf f (selectedPayload D v m k f H) (Function.update (saltsAt v m k f) i r) i.val

/-- An event on adversary-origin reads only. All three possible changed inputs
are explicit, including the replacement leaf address. -/
def readsThree {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3)
    (i : Fin 262144) (r : State) (H : Bytes → State) (z : View Bytes State Input) : Prop :=
  derivAddress (inventoryData D) s (coordinate m k f i) ∈ z.1.map Prod.fst ∨
    (selectedOldLeaf D v m k f i H).address ∈ z.1.map Prod.fst ∨
    (selectedNewLeaf D v m k f i r H).address ∈ z.1.map Prod.fst

/-- Deterministic no-read branch on the corrected one-call interface.
This is execution equality, not yet an averaged good-submass estimate. -/
theorem after_call_no_read_swap {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
      .accepted k.val →
      ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i)
    (unread : ¬ readsThree D s v m k f i r H (afterCall D s v m H post)) :
    afterCall D s v m H post =
      afterCall D s (Function.update v (coordinate m k f i) r) m
        (H ∘ leafSwap D v m k f i r H) post := by
  have replyEq : executedReply D s (Function.update v (coordinate m k f i) r) m
      (H ∘ leafSwap D v m k f i r H) = executedReply D s v m H :=
    observed_corrected_call_reply_swap D shown factors s distinct v m k f i r H old fresh unshown
  let pr := post (executedReply D s v m H)
  have d := fun h => unread (Or.inl h)
  have a := fun h => unread (Or.inr (Or.inl h))
  have b := fun h => unread (Or.inr (Or.inr h))
  have coupled := RoundSalt127.installed_swap_submission (inventoryData D) s distinct
    v (Function.update v (coordinate m k f i) r) (coordinate m k f i)
    (fun j ne => by simp only [Function.update_of_ne ne]) H pr
    (selectedOldLeaf D v m k f i H).address
    (selectedNewLeaf D v m k f i r H).address d a b
  unfold afterCall
  rw [replyEq]
  exact Prod.ext coupled.1 coupled.2

/-- Both branches are kept for every adversary: it reads one of the three
inputs, or its complete submission view and output agree in the two worlds. -/
theorem queried_or_actual_view_equal {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (factors : PublishFactors D shown)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (v : Values n) (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (r : State) (H : Bytes → State) (post : Reply → Program Bytes State Input)
    (old : Function.Injective v)
    (fresh : Function.Injective (Function.update v (coordinate m k f i) r))
    (unshown : (eval (installed D s v H) (enrichedCall D m.val (tapeOf s m.val))).2.exit =
      .accepted k.val →
      ∀ j ∈ shown m.val k.val (rootsOf (builtAt D v m k H)) f, j ≠ i) :
    readsThree D s v m k f i r H (afterCall D s v m H post) ∨
      afterCall D s v m H post =
        afterCall D s (Function.update v (coordinate m k f i) r) m
          (H ∘ leafSwap D v m k f i r H) post := by
  classical
  by_cases hread : readsThree D s v m k f i r H (afterCall D s v m H post)
  · exact Or.inl hread
  · exact Or.inr (after_call_no_read_swap D shown factors s distinct v m k f i r H post
      old fresh unshown hread)

#print axioms after_call_no_read_swap
#print axioms queried_or_actual_view_equal
end AspisRR.RoundSalt147
end
