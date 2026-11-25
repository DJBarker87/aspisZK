import AspisRR335Reduction
import AspisRRSalt7Shape2

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round336
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round331
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round196.sampleN Round196.inputsN

/-- An issued owning leaf read, on a full log rather than a selected outcome.
The offset and received answer are the existing node-parametric receipts. -/
def OwningLeafRead (node : NodeAddress) (log : List (Bytes × State))
    (v : Invocation SRun) (event : Nat) (t : Tree) (l : Leaf) : Prop :=
  ∃ fallback pole commit origin,
    v.call.privateRun.eventAt event = some (.commit t l fallback pole commit origin) ∧
    Round321.receivedAt node v.publicInput v.history v.call.privateRun event l.address fallback = l.label ∧
    log[Round325.Semantics.readOffset node v event]? = some (l.address,l.label)

/-- All origins are included. Start is precisely the invocation-history
boundary used by round 335's prestart alternative. The leaf count is explicit. -/
def PrestartLeafRead (node : NodeAddress) (N : Nat)
    (log : List (Bytes × State)) (visits : List (Invocation SRun)) : Prop :=
  ∃ (a : Nat) (v : Invocation SRun) (position : Fin N) (event : Nat)
    (t : Tree) (l : Leaf) (i : Nat) (answer : State),
    visits[a]? = some v ∧ OwningLeafRead node log v event t l ∧
    l.position = position.val ∧ i < v.history.log.length ∧
    log[i]? = some (l.address,answer)

/-- Generic sampler, code, decision and node; no entropy or independence is
asserted by this semantic event definition. -/
def campaignPrestartLeafRead {s n k : Nat} (node : NodeAddress) (N : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) : Prop :=
  PrestartLeafRead node N (run H (campaign sample code nc pc D decision C)).1
    (run H (campaign sample code nc pc D decision C)).2.2.2

/-- The actual history passed to invoke, after the sampler, with arbitrary
incoming history. This is not the history before the CALL constructor. -/
def invocationHistory (tape : Nat → State) (H : Bytes → State) (a : Nat)
    (h : History) : History :=
  Round196.stepHx (eval H (Round196.sampleN tape a 0)) h

theorem tracked_history (P : Program Bytes State Public) (H : Bytes → State)
    (h : History) :
    (eval H (track P h)).2.2 = Round196.stepHx (eval H P) h := by
  rw [track_eval]
  rfl

theorem invocationHistory_eq (tape : Nat → State) (H : Bytes → State) (a : Nat)
    (h : History) :
    (eval H (track (Round196.sampleN tape a 0) h)).2.2 = invocationHistory tape H a h :=
  tracked_history (Round196.sampleN tape a 0) H h

/-- Every salt derivation is already cached at the invocation-start boundary.
No adversary read, seed disclosure or colliding seed vector is needed. -/
theorem derivation_cached_at_invocation (tape : Nat → State) (H : Bytes → State)
    (a : Nat) (h : History) (p : Fin 262144) :
    (invocationHistory tape H a h).table (Round196.deriveN tape a p.val) =
      some (H (Round196.deriveN tape a p.val)) := by
  unfold invocationHistory
  have mem := RoundSalt7.addr_mem_N tape H a p.val p.isLt
  have keys : Round196.deriveN tape a p.val ∈
      (eval H (Round196.sampleN tape a 0)).1.map Prod.fst :=
    List.mem_map.mpr ⟨_,mem,rfl⟩
  exact (Round196.foldl_put_val H _ h.table
    (FS.eval_consistent H _) _).trans (ite_eq_left keys)

/-- The salt consumed by the honest code is that cached sampler answer. -/
theorem salt_drawn_at_invocation (tape : Nat → State) (H : Bytes → State)
    (a : Nat) (h : History) (p : Fin 262144) :
    Round196.saltsN tape (invocationHistory tape H a h) (Round196.baseN a) p.val =
      H (Round196.deriveN tape a p.val) := by
  unfold invocationHistory
  exact RoundSalt7.salt_stop_N tape H a h p.val p.isLt

/-- The first derivation is strictly before invocation start, even from the
initial empty history. The argument is symbolic in the sampler log. -/
theorem derivation_before_invocation (tape : Nat → State) (H : Bytes → State)
    (a : Nat) (h : History) :
    ∃ j, j < (invocationHistory tape H a h).log.length ∧
      (invocationHistory tape H a h).log[j]? =
        some (Round196.deriveN tape a 0,H (Round196.deriveN tape a 0)) := by
  have mem := RoundSalt7.addr_mem_N tape H a 0 (by omega)
  have member : (Round196.deriveN tape a 0,H (Round196.deriveN tape a 0)) ∈
      (invocationHistory tape H a h).log := by
    unfold invocationHistory
    exact List.mem_append_right _ mem
  obtain ⟨j,found⟩ := List.getElem?_of_mem member
  exact ⟨j,List.getElem?_eq_some_iff.mp found |>.1,found⟩

/-- In particular, an all-origin derivation-read exception before invocation
is certain for one call, under every oracle and every seed. -/
theorem invocation_freshness_false (tape : Nat → State) (H : Bytes → State)
    (a : Nat) (h : History) :
    ¬ (∀ p : Fin 262144,
      (invocationHistory tape H a h).table (Round196.deriveN tape a p.val) = none) := by
  intro fresh
  have hit := derivation_cached_at_invocation tape H a h 0
  rw [fresh 0] at hit
  cases hit

/-- Seed averaging cannot make the actual sampler's own derivation reads rare. -/
theorem seed_averaged_invocation_freshness_false (H : Bytes → State) :
    mean (fun t : Fin 1 → State => if
      (∀ p : Fin 262144, (invocationHistory (Round196.extTape t) H 0
        Round168.Fixed.initial).table (Round196.deriveN (Round196.extTape t) 0 p.val) = none)
      then (0:ℚ) else 1) = 1 := by
  have eq : (fun t : Fin 1 → State => if
      (∀ p : Fin 262144, (invocationHistory (Round196.extTape t) H 0
        Round168.Fixed.initial).table (Round196.deriveN (Round196.extTape t) 0 p.val) = none)
      then (0:ℚ) else 1) = fun _ => 1 := by
    funext t
    exact ite_eq_right (invocation_freshness_false _ H 0 Round168.Fixed.initial)
  rw [eq]
  exact mean_const 1

#print axioms tracked_history
#print axioms invocationHistory_eq
#print axioms derivation_cached_at_invocation
#print axioms salt_drawn_at_invocation
#print axioms derivation_before_invocation
#print axioms invocation_freshness_false
#print axioms seed_averaged_invocation_freshness_false
end AspisRR.Round336
end
