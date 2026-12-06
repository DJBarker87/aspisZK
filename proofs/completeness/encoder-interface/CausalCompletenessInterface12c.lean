import CausalActualRecovery10
import CausalCallFacts8

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- One event, on the evaluated guarded honest call. -/
def callFailure12c {C D : Type} (s : CallInputs7 C D) (H : Hash) (store : Store) : Prop :=
  ¬ ∃ k p, (eval H (honestCallGuarded s store)).2.outcome = .published k p

def refusal12c (o : AttemptOutcome7) : Prop := ∃ why, o = .refused why

/-- Exactly the constructors accepted by the retry branch. The nested tag is the prelude rejection type; actual mapping is
preludeFailure7 (maskExhausted/dExhausted only). -/
theorem refusal_reasons12c (o : AttemptOutcome7) : refusal12c o ↔
    (∃ why, o = .refused (.preludeSampler why)) ∨
    o = .refused .helperPole ∨ o = .refused .helperPublic ∨
    (∃ r, o = .refused (.extraMask r)) ∨
    o = .refused .equalCirclePoints ∨ o = .refused .variant ∨
    o = .refused .queryExhausted ∨ o = .refused .publicGuard := by
  constructor
  · rintro ⟨why,rfl⟩; cases why <;> simp
  · intro h
    rcases h with ⟨why,rfl⟩ | rfl | rfl | ⟨r,rfl⟩ | rfl | rfl | rfl | rfl <;>
      exact ⟨_,rfl⟩

/-- A preludeSampler refusal can only be one of the two exhaustion tags. -/
theorem sampler_refusal_tags12c (pass : PublicChallenges7 → Bool) (d : AttemptData)
    (x : Public) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (rs : List (Bytes × State)) (o : Result6) (why : Rejection)
    (h : (finishAttempt7 pass d x helper padding enc mask rs o).outcome =
      .refused (.preludeSampler why)) : why = .maskExhausted ∨ why = .dExhausted := by
  let p := prefixRun7 d x rs helper padding enc mask
  change (match p.1.outcome,p.2 with
    | .Rejected r,_ => preludeFailure7 r
    | .Accepted _,none => .privateCheckFailed .missingData
    | .Accepted _,some run => _) = _ at h
  cases hp : p.1.outcome with
  | Rejected r => cases r <;> simp_all [preludeFailure7]
  | Accepted ready =>
    cases hs : p.2 with
    | none => simp [hp,hs] at h
    | some run =>
      simp only [hp,hs] at h
      cases hr : run.outcome with
      | stopped stop =>
        cases stop with
        | prelude r => cases r <;> simp_all [semanticFailure7,preludeFailure7]
        | helper r => cases r <;> simp_all [semanticFailure7]
        | padding => simp [hr,semanticFailure7] at h
        | helperLength => simp [hr,semanticFailure7] at h
        | helperSum => simp [hr,semanticFailure7] at h
      | success sem =>
        simp only [hr] at h
        repeat' (split at h)
        all_goals simp_all

/-- Exact per-attempt refusal union, including both sampler exhaustion tags. -/
theorem actual_refusal_reasons12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (k : Nat) (store : Store) :
    let o := (closedAttempt7 H s k store).2.outcome
    refusal12c o ↔
    o = .refused (.preludeSampler .maskExhausted) ∨
    o = .refused (.preludeSampler .dExhausted) ∨
    o = .refused .helperPole ∨ o = .refused .helperPublic ∨
    (∃ r, o = .refused (.extraMask r)) ∨
    o = .refused .equalCirclePoints ∨ o = .refused .variant ∨
    o = .refused .queryExhausted ∨ o = .refused .publicGuard := by
  intro o
  rw [refusal_reasons12c]
  constructor
  · rintro (⟨why,h⟩ | h)
    · have ht : why = .maskExhausted ∨ why = .dExhausted :=
        sampler_refusal_tags12c s.pass (attemptData7 s.data k store) s.publicInput
          s.helper s.padding s.encodeC2 s.maskSum _ _ why h
      rcases ht with rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inl ⟨_,h⟩
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr h

/-- Threading is by actual returned stores, including failed reservations.
This definition also gives hypothetical later candidates after a terminal stop;
all uses below require that the earlier candidates refused. -/
def threadedStore12c {C D : Type} (H : Hash) (s : CallInputs7 C D) :
    Nat → Store → Nat → Store
  | _,store,0 => store
  | k,store,n+1 => threadedStore12c H s (k+1) (closedAttempt7 H s k store).2.store n

def candidate12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (start : Nat) (store : Store) (j : Nat) :=
  closedAttempt7 H s (start+j) (threadedStore12c H s start store j)

theorem candidate_zero12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (k : Nat) (store : Store) : candidate12c H s k store 0 = closedAttempt7 H s k store := rfl

theorem candidate_succ12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (k j : Nat) (store : Store) : candidate12c H s k store (j+1) =
      candidate12c H s (k+1) (closedAttempt7 H s k store).2.store j := by
  simp only [candidate12c,threadedStore12c,Nat.add_assoc,Nat.add_comm 1 j]

def refusedPrefix12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (start : Nat) (store : Store) (n : Nat) : Prop :=
  ∀ j < n, refusal12c (candidate12c H s start store j).2.outcome

theorem prefix_succ12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (k n : Nat) (store : Store) : refusedPrefix12c H s k store (n+1) ↔
      refusal12c (closedAttempt7 H s k store).2.outcome ∧
      refusedPrefix12c H s (k+1) (closedAttempt7 H s k store).2.store n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    simpa only [candidate_succ12c] using h (j+1) (by omega)
  · rintro ⟨h0,ht⟩ j hj
    cases j with
    | zero => exact h0
    | succ j => simpa only [candidate_succ12c] using ht j (by omega)

def terminalOutcome12c (k : Nat) : AttemptOutcome7 → CallOutcome7
  | .refused _ => .exhausted
  | .published p => .published k p
  | .privateCheckFailed why => .privateCheckFailed why
  | .environment why => .environment why

/-- Exhaustion or the first non-refusal, with its exact evaluator/store. -/
theorem loop_split12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel start : Nat) (store : Store) :
    ((closedCall7 H s fuel start store).2.outcome = .exhausted ∧
      refusedPrefix12c H s start store fuel) ∨
    ∃ j, j < fuel ∧ refusedPrefix12c H s start store j ∧
      ¬ refusal12c (candidate12c H s start store j).2.outcome ∧
      (closedCall7 H s fuel start store).2.outcome =
        terminalOutcome12c (start+j) (candidate12c H s start store j).2.outcome := by
  induction fuel generalizing start store with
  | zero => exact Or.inl ⟨rfl,by intro j hj; omega⟩
  | succ n ih =>
    cases ho : (closedAttempt7 H s start store).2.outcome with
    | refused why =>
      have eq : (closedCall7 H s (n+1) start store).2.outcome =
          (closedCall7 H s n (start+1) (closedAttempt7 H s start store).2.store).2.outcome := by
        simp only [closedCall7,ho,prependAttempt7]
      rcases ih (start+1) (closedAttempt7 H s start store).2.store with h | ⟨j,hj,hp,hn,he⟩
      · exact Or.inl ⟨eq.trans h.1,(prefix_succ12c ..).mpr ⟨⟨why,ho⟩,h.2⟩⟩
      · refine Or.inr ⟨j+1,by omega,(prefix_succ12c ..).mpr ⟨⟨why,ho⟩,hp⟩,?_,?_⟩
        · simpa only [candidate_succ12c] using hn
        · simpa only [candidate_succ12c,Nat.add_assoc,Nat.add_comm 1 j] using eq.trans he
    | privateCheckFailed why =>
      exact Or.inr ⟨0,by omega,by intro j hj; omega,by simp [candidate12c,threadedStore12c,refusal12c,ho],by simp [closedCall7,ho,terminalCall7,terminalOutcome12c,candidate12c,threadedStore12c]⟩
    | environment why =>
      exact Or.inr ⟨0,by omega,by intro j hj; omega,by simp [candidate12c,threadedStore12c,refusal12c,ho],by simp [closedCall7,ho,terminalCall7,terminalOutcome12c,candidate12c,threadedStore12c]⟩
    | published p =>
      exact Or.inr ⟨0,by omega,by intro j hj; omega,by simp [candidate12c,threadedStore12c,refusal12c,ho],by simp [closedCall7,ho,terminalCall7,terminalOutcome12c,candidate12c,threadedStore12c]⟩

/-- A non-refusal following only refusals has a unique position. -/
theorem first_unique12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (start : Nat) (store : Store) (i j : Nat)
    (hi : refusedPrefix12c H s start store i)
    (hj : refusedPrefix12c H s start store j)
    (ni : ¬ refusal12c (candidate12c H s start store i).2.outcome)
    (nj : ¬ refusal12c (candidate12c H s start store j).2.outcome) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (ni (hj i h))
  · exact h
  · exact False.elim (nj (hi j h))

theorem first_result12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel start : Nat) (store : Store) (j : Nat) (hj : j < fuel)
    (hp : refusedPrefix12c H s start store j)
    (hn : ¬ refusal12c (candidate12c H s start store j).2.outcome) :
    (closedCall7 H s fuel start store).2.outcome =
      terminalOutcome12c (start+j) (candidate12c H s start store j).2.outcome := by
  rcases loop_split12c H s fuel start store with h | ⟨i,hi,hip,hin,he⟩
  · exact False.elim (hn (h.2 j hj))
  · have h := first_unique12c H s start store i j hip hp hin hn
    subst i
    exact he

theorem exhausted_iff12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel start : Nat) (store : Store) :
    (closedCall7 H s fuel start store).2.outcome = .exhausted ↔
      refusedPrefix12c H s start store fuel := by
  constructor
  · intro he
    rcases loop_split12c H s fuel start store with h | ⟨j,hj,hp,hn,hr⟩
    · exact h.2
    · rw [he] at hr
      cases ho : (candidate12c H s start store j).2.outcome <;>
        simp [ho,refusal12c] at hn <;> simp [ho,terminalOutcome12c] at hr
  · intro hp
    rcases loop_split12c H s fuel start store with h | ⟨j,hj,_,hn,_⟩
    · exact h.1
    · exact False.elim (hn (hp j hj))

/-- Every call-ending nonpublication constructor, with missingData removed. -/
def terminalFailure12c (o : AttemptOutcome7) : Prop :=
  o = .privateCheckFailed .padding ∨ o = .privateCheckFailed .helperLength ∨
  o = .privateCheckFailed .helperSum ∨
  (∃ r, o = .privateCheckFailed (.boundary r)) ∨
  o = .privateCheckFailed .terminal ∨
  o = .environment .entropyOS ∨ o = .environment .entropyZero ∨
  o = .environment .reservation ∨ o = .environment .weightsAllocation ∨
  o = .environment .evaluationAllocation

theorem terminalFailure_cases12c (o : AttemptOutcome7)
    (hm : o ≠ .privateCheckFailed .missingData) :
    (¬ refusal12c o ∧ ¬ ∃ p, o = .published p) ↔ terminalFailure12c o := by
  cases o with
  | refused why => simp [refusal12c,terminalFailure12c]
  | published p => simp [refusal12c,terminalFailure12c]
  | privateCheckFailed why => cases why <;> simp_all [refusal12c,terminalFailure12c]
  | environment why => cases why <;> simp [refusal12c,terminalFailure12c]

theorem candidate_no_missing12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (start j : Nat) (store : Store) :
    (candidate12c H s start store j).2.outcome ≠ .privateCheckFailed .missingData := by
  unfold candidate12c
  rw [← runAttempt7_eval]
  exact actual_attempt_no_missingData10 H s _ _

theorem terminalFailure_not_published12c (k : Nat) (o : AttemptOutcome7)
    (h : terminalFailure12c o) :
    ¬ ∃ j p, terminalOutcome12c k o = .published j p := by
  rcases h with rfl | rfl | rfl | ⟨r,rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [terminalOutcome12c]

/-- ITEM A: no probabilities, validity, or arithmetic assumptions. -/
theorem callFailure_decomposition12c {C D : Type} (s : CallInputs7 C D)
    (H : Hash) (store : Store) : callFailure12c s H store ↔
    sourcePublicCheck s.publicInput = false ∨
    refusedPrefix12c H s 0 store 8 ∨
    ∃ k, k < 8 ∧ refusedPrefix12c H s 0 store k ∧
      terminalFailure12c (candidate12c H s 0 store k).2.outcome := by
  rw [callFailure12c,honestCallGuarded_eval]
  cases hg : sourcePublicCheck s.publicInput with
  | false => simp
  | true =>
    simp only [ite_true,Bool.true_eq_false,false_or]
    constructor
    · intro hf
      rcases loop_split12c H s 8 0 store with h | ⟨k,hk,hp,hn,he⟩
      · exact Or.inl h.2
      · refine Or.inr ⟨k,hk,hp,(terminalFailure_cases12c _ (candidate_no_missing12c H s 0 k store)).mp ⟨hn,?_⟩⟩
        rintro ⟨p,hpub⟩
        exact hf ⟨k,p,by simpa [hpub,terminalOutcome12c] using he⟩
    · intro h
      rcases h with hp | ⟨k,hk,hp,hbad⟩
      · rw [(exhausted_iff12c ..).mpr hp]
        simp
      · have hn : ¬ refusal12c (candidate12c H s 0 store k).2.outcome := by
          exact ((terminalFailure_cases12c _ (candidate_no_missing12c H s 0 k store)).mpr hbad).1
        rw [first_result12c H s 8 0 store k hk hp hn]
        simpa only [Nat.zero_add] using terminalFailure_not_published12c k _ hbad

/-- Non-failure identifies a unique first publishing candidate. The returned
Publication is exactly that candidate's publication, not a reassembly. -/
theorem published_attempt12c {C D : Type} (s : CallInputs7 C D) (H : Hash)
    (store : Store) (hf : ¬ callFailure12c s H store) :
    ∃! k, k < 8 ∧ refusedPrefix12c H s 0 store k ∧
      ∃ pub, (candidate12c H s 0 store k).2.outcome = .published pub ∧
        (eval H (honestCallGuarded s store)).2.outcome = .published k pub := by
  have hex : ∃ k p, (eval H (honestCallGuarded s store)).2.outcome = .published k p :=
    Classical.not_not.mp hf
  obtain ⟨k,p,hpub⟩ := hex
  have hg : sourcePublicCheck s.publicInput = true := by
    cases he : sourcePublicCheck s.publicInput
    · simp [honestCallGuarded_eval,he] at hpub
    · rfl
  have hclosed : (closedCall7 H s 8 0 store).2.outcome = .published k p := by
    simpa [honestCallGuarded_eval,hg] using hpub
  rcases loop_split12c H s 8 0 store with h | ⟨j,hj,hp,hn,he⟩
  · rw [h.1] at hclosed
    cases hclosed
  · have ho : (candidate12c H s 0 store j).2.outcome = .published p ∧ j = k := by
      rw [hclosed] at he
      cases hc : (candidate12c H s 0 store j).2.outcome <;>
        simp [hc,refusal12c] at hn <;> simp [hc,terminalOutcome12c] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    obtain ⟨hc,rfl⟩ := ho
    refine ⟨j,⟨hj,hp,p,hc,hpub⟩,?_⟩
    rintro i ⟨_,hip,pi,hpi,_⟩
    exact first_unique12c H s 0 store i j hip hp
      (by simp [hpi,refusal12c]) (by simp [hc,refusal12c])

/-- The selected candidate is the actual receipt at that list position, with
its exact reads and result; no equality of publications substitutes for a run. -/
theorem candidate_receipt12c {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel start : Nat) (store : Store) (j : Nat) (hj : j < fuel)
    (hp : refusedPrefix12c H s start store j)
    (hn : ¬ refusal12c (candidate12c H s start store j).2.outcome) :
    (closedCall7 H s fuel start store).2.attempts[j]? =
      some ⟨start+j,(candidate12c H s start store j).1,
        (candidate12c H s start store j).2⟩ := by
  induction j generalizing fuel start store with
  | zero =>
    cases fuel with
    | zero => omega
    | succ n =>
      cases ho : (closedAttempt7 H s start store).2.outcome
      · exact False.elim (hn ⟨_,ho⟩)
      all_goals simp [closedCall7,ho,terminalCall7,candidate12c,threadedStore12c]
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have pre := (prefix_succ12c H s start j store).mp hp
      obtain ⟨why,ho⟩ := pre.1
      have he := ih n (start+1) (closedAttempt7 H s start store).2.store
        (by omega) pre.2 (by simpa only [candidate_succ12c] using hn)
      simpa only [closedCall7,ho,prependAttempt7,List.getElem?_cons_succ,
        candidate_succ12c,Nat.add_assoc,Nat.add_comm 1 j] using he

/-- Exact inputs used by candidate k: actual store threading and preassigned
coins. The nonce is NOT generated by incrementing a store counter. -/
def nonceUsed12c {C D : Type} (s : CallInputs7 C D) (_initialStore : Store)
    (k : Nat) : State := (s.data k).coins.1

theorem publishing_inputs12c {C D : Type} (s : CallInputs7 C D) (H : Hash)
    (store : Store) (k : Nat) :
    candidate12c H s 0 store k =
      eval H (runAttempt7 s k (threadedStore12c H s 0 store k)) ∧
    (attemptData7 s.data k (threadedStore12c H s 0 store k)).store =
      threadedStore12c H s 0 store k ∧
    (attemptData7 s.data k (threadedStore12c H s 0 store k)).coins.1 =
      nonceUsed12c s store k := by
  refine ⟨?_,rfl,rfl⟩
  simpa only [candidate12c,Nat.zero_add] using
    (runAttempt7_eval H s k (threadedStore12c H s 0 store k)).symm

#print axioms actual_refusal_reasons12c
#print axioms sampler_refusal_tags12c
#print axioms refusal_reasons12c
#print axioms loop_split12c
#print axioms first_unique12c
#print axioms callFailure_decomposition12c
#print axioms published_attempt12c
#print axioms candidate_receipt12c
#print axioms publishing_inputs12c
end PVSim.Causal
end
