import AspisRR123SeedGuessBound

/-! The ONE round123 deliverable, composed at the named source-attachment
boundary. No source attachment or Rust entropy law is claimed discharged. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round123
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance FS FS2 AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

/-- HW-SPEC R1: eight prover attempts per request, including rejected/aborted
attempts. Wallet cap: two requests per honest payment session. S_h is named,
separate from coverage k and from the entropy generator's raw-fill retries. -/
def SessionCaps (a H S_h : Nat) : Prop := a ≤ 8*H ∧ H ≤ 2*S_h

theorem attempts_sixteen (a H S_h : Nat) (caps : SessionCaps a H S_h) : a ≤ 16*S_h := by
  obtain ⟨ha,hh⟩ := caps
  omega

theorem session_caps_satisfier (S_h : Nat) : SessionCaps (16*S_h) (2*S_h) S_h := by
  constructor <;> omega

theorem session_caps_violator (S_h : Nat) : ¬ SessionCaps (16*S_h+1) (2*S_h) S_h := by
  intro h
  have := attempts_sixteen _ _ _ h
  omega

/-- Campaign census allows each read its OWN public context; a run need
not have a single public statement. Cross-context separation uses round84's
context-independent signatures. -/
def OtherHonestFramesAny (reads : List Bytes) : Prop :=
  ∀ q ∈ reads, (∃ x k, k ≠ Round84.Kind.tagged ∧ Round84.Frame x k q) ∨
    ∃ k tail, k ≠ (6 : Fin 8) ∧ q = Round84.privateTag k ++ tail

theorem frames_separate_cross {x y : Public} {k j : Round84.Kind} {a b : Bytes}
    (ha : Round84.Frame x k a) (hb : Round84.Frame y j b) (ne : k ≠ j) : a ≠ b := by
  intro eq
  subst b
  exact ne (Round84.signatures_separate k j a (Round84.frame_signature ha) (Round84.frame_signature hb))

theorem any_frames_satisfier (x : Public) (s : State) :
    OtherHonestFramesAny [Fixed.challengeInput s] := by
  intro q mem
  have eq := List.mem_singleton.mp mem
  subst q
  exact Or.inl ⟨x,.squeeze,(by intro h; cases h),Round84.Frame.squeeze s⟩

theorem any_frames_violator (x : Public) (a n s : State)
    (tag : Fin 256) (i : Fin (2^32)) :
    ¬ OtherHonestFramesAny [Round121.saltFrame a n tag i s] := by
  intro h
  rcases h (Round121.saltFrame a n tag i s) (by simp) with
    ⟨y,k,ne,frame⟩ | ⟨k,tail,ne,eq⟩
  · exact frames_separate_cross (salt_frame x a n s tag i) frame (Ne.symm ne) rfl
  · exact salt_other_tag a n s tag i k tail ne eq

/-- The layout theorem now consumes the EXISTING round95 ledger clause;
nonce injectivity is derived, not another campaign-freshness premise. -/
theorem ledger_salt_inputs_distinct {a c : Nat} (x : Public)
    (calls : List (Invocation SRun)) (binding nonce seed : Fin a → State)
    (nonceId : State → Nat) (callIndex : Fin a → Nat)
    (inv : Fin a → Invocation SRun) (id : Fin a → CommitmentId)
    (ledger : Round95.InstancePerCall calls)
    (attach : NonceAttachment calls nonce nonceId callIndex inv id)
    (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (inventory : CoordinateInventory owner tag index)
    (otherReads : List Bytes) (frames : OtherHonestFramesAny otherReads) :
    SaltInputsDistinct (fun i => Round121.saltFrame (binding (owner i))
      (nonce (owner i)) (tag i) (index i) (seed (owner i))) otherReads := by
  have base := salt_inputs_distinct x binding nonce seed owner tag index inventory
    (nonce_distinct calls nonce nonceId callIndex inv id ledger attach) []
    (by intro q mem; cases mem)
  refine ⟨base.1,?_⟩
  intro i q mem
  rcases frames q mem with ⟨y,k,ne,frame⟩ | ⟨k,tail,ne,eq⟩
  · exact frames_separate_cross (salt_frame x _ _ _ _ _) frame (Ne.symm ne)
  · rw [eq]
    exact salt_other_tag _ _ _ _ _ k tail ne

/-- Full exact-event mass in the shared byte-oracle model, at the requested
16*S_h budget. Source program, entropy and ledger attachment remain explicit. -/
theorem ledger_seedGuess_bound {a c : Nat} {O : Type} (x : Public)
    (calls : List (Invocation SRun)) (binding nonce : Fin a → State)
    (nonceId : State → Nat) (callIndex : Fin a → Nat)
    (inv : Fin a → Invocation SRun) (id : Fin a → CommitmentId)
    (ledger : Round95.InstancePerCall calls)
    (attach : NonceAttachment calls nonce nonceId callIndex inv id)
    (owner : Fin c → Fin a) (tag : Fin c → Fin 256) (index : Fin c → Fin (2^32))
    (inventory : CoordinateInventory owner tag index)
    (otherReads : List Bytes) (frames : OtherHonestFramesAny otherReads)
    (p : Program (Sum (Fin c) Bytes) State O) (Q_H Q_S H S_h : Nat)
    (budget : CandidateBudget p (Q_H+Q_S)) (caps : SessionCaps a H S_h) :
    SeedGuessReal binding nonce owner tag index p ≤
      ((Q_H+Q_S : Nat) : ℚ)*16*S_h/(2:ℚ)^256 := by
  exact real_seedGuess_bound x binding nonce owner tag index inventory
    (nonce_distinct calls nonce nonceId callIndex inv id ledger attach)
    [] (by intro q mem; cases mem) p Q_H Q_S S_h budget (attempts_sixteen a H S_h caps)

#print axioms frames_separate_cross
#print axioms any_frames_satisfier
#print axioms any_frames_violator
#print axioms attempts_sixteen
#print axioms session_caps_satisfier
#print axioms session_caps_violator
#print axioms ledger_salt_inputs_distinct
#print axioms ledger_seedGuess_bound
end AspisRR.Round123
end
