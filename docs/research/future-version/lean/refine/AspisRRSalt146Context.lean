import AspisRRSalt146Reply

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt146
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4 AspisRR.Round196
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt3 AspisRR.RoundSalt143 AspisRR.RoundSalt144 AspisRR.RoundSalt145

def contextBuilt (f : Fin 3) (a b : FamilyTrace) (cs : List State) (t : FamilyTrace) : Built :=
  if f = 0 then ⟨t,a,cs,b⟩ else if f = 1 then ⟨a,t,cs,b⟩ else ⟨a,b,cs,t⟩

def contextRoots (f : Fin 3) (a b : FamilyTrace) (cs : List State) (t : FamilyTrace) :
    List State :=
  let c := contextBuilt f a b cs t
  [c.first.tree.2,c.second.tree.2,c.folded.tree.2] ++ c.received

private theorem context_attempt_congr (f : Fin 3) (a b t u : FamilyTrace)
    (cs : List State) (shown : ShowPlan) (m k : Nat)
    (root : t.tree.2 = u.tree.2)
    (hr : familyReplay f (shown m k (contextRoots f a b cs t) f) t =
      familyReplay f (shown m k (contextRoots f a b cs t) f) u) :
    attemptReplay shown m k ⟨some true,some (contextBuilt f a b cs t)⟩ =
      attemptReplay shown m k ⟨some true,some (contextBuilt f a b cs u)⟩ := by
  fin_cases f <;>
    simp_all [contextRoots,contextBuilt,attemptReplay]

def contextCall (f : Fin 3) (a b : FamilyTrace) (cs : List State) (k : Nat)
    (before after : List (Nat × AttemptTrace)) (t : FamilyTrace) : CallTrace :=
  ⟨.accepted k,before ++ [(k,⟨some true,some (contextBuilt f a b cs t)⟩)] ++ after⟩

private theorem context_call_congr (shown : ShowPlan) (m k : Nat)
    (before after : List (Nat × AttemptTrace)) (t u : AttemptTrace)
    (ht : attemptReplay shown m k t = attemptReplay shown m k u) :
    publicCallReplay shown m ⟨.accepted k,before ++ [(k,t)] ++ after⟩ =
      publicCallReplay shown m ⟨.accepted k,before ++ [(k,u)] ++ after⟩ := by
  unfold publicCallReplay publicReplay
  congr 1
  induction before with
  | nil => simpa using congrArg some ht
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons]
    split <;> simp_all

/-- Reply swap derived from A1 and a serialiser of the defined public data.
The surrounding attempt material is explicit data, not a full-view callback.
Transporting an actual ordered call to this context is A2's remaining task. -/
theorem serialised_context_reply_swap (f : Fin 3) (a b : FamilyTrace)
    (cs : List State) (shown : ShowPlan) (m k : Nat)
    (before after : List (Nat × AttemptTrace))
    (g : Nat → Option AttemptReplay → Input)
    (pay : Nat → Bytes) (salts : Fin 262144 → State)
    (selected : Fin 262144) (replacement : State) (H : Bytes → State)
    (unshown : ∀ i ∈ shown m k
      (contextRoots f a b cs (installedTrace f pay salts H)) f, i ≠ selected)
    (oldDistinct : Function.Injective salts)
    (newDistinct : Function.Injective (Function.update salts selected replacement)) :
    let fresh := Function.update salts selected replacement
    let e := Equiv.swap (familyLeaf f pay salts selected.val).address
      (familyLeaf f pay fresh selected.val).address
    serialiseCall g m (publicCallReplay shown m
      (contextCall f a b cs k before after (installedTrace f pay fresh (H ∘ e)))) =
    serialiseCall g m (publicCallReplay shown m
      (contextCall f a b cs k before after (installedTrace f pay salts H))) := by
  dsimp only
  have hr := family_replay_swap f pay salts selected replacement
    (shown m k (contextRoots f a b cs (installedTrace f pay salts H)) f)
    unshown oldDistinct newDistinct H
  have root := congrArg Prod.fst hr
  have ha := context_attempt_congr f a b _ _ cs shown m k root.symm hr.symm
  apply congrArg (serialiseCall g m)
  exact (context_call_congr shown m k before after _ _ ha).symm

#print axioms serialised_context_reply_swap
end AspisRR.RoundSalt146
end
