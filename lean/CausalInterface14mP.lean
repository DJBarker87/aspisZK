import CausalPrefix14m
import ComposeStatementP
import CausalSlicing14m
import ComposeTransfer14m
import CausalClassified
import CausalCompletenessInterface12c
import CausalPackFacts13p
/- Pass 36 pivot port of lean/CausalInterface14m.lean (sha256 d6234d650c3c23b8): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- One event, on the evaluated guarded honest call. -/
def callFailure14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m) (H : Hash) (store : Store) : Prop :=
  ¬ ∃ k p, (eval H (honestCallGuarded14m s padding store)).2.outcome = .published k p

def refusal14m (o : AttemptOutcome7) : Prop := ∃ why, o = .refused why

/-- Exactly the constructors accepted by the retry branch. The nested tag is the prelude rejection type; actual mapping is
preludeFailure7 (maskExhausted/dExhausted only). -/
theorem refusal_reasons14m (o : AttemptOutcome7) : refusal14m o ↔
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

def refusalUnion14m (o : AttemptOutcome7) : Prop :=
    o = .refused (.preludeSampler .maskExhausted) ∨
    o = .refused (.preludeSampler .dExhausted) ∨
    o = .refused .helperPole ∨ o = .refused .helperPublic ∨
    (∃ r, o = .refused (.extraMask r)) ∨
    o = .refused .equalCirclePoints ∨ o = .refused .variant ∨
    o = .refused .queryExhausted ∨ o = .refused .publicGuard

theorem actual_refusal_reasons14m {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (padding : Padding14m) (k : Nat) (store : Store) :
    let o := (eval H (attemptCode14m s padding k store)).2.outcome
    refusal14m o ↔ refusalUnion14m o := by
  apply attempt_transfer14m H s padding k store
    (fun r => refusal14m r.2.outcome ↔ refusalUnion14m r.2.outcome)
  intro p
  have old := actual_refusal_reasons12c H {s with padding := p} k store
  rw [← runAttempt7_eval] at old
  exact old


/-- Threading is by actual returned stores, including failed reservations.
This definition also gives hypothetical later candidates after a terminal stop;
all uses below require that the earlier candidates refused. -/
def threadedStore14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m) :
    Nat → Store → Nat → Store
  | _,store,0 => store
  | k,store,n+1 => threadedStore14m H s padding (k+1) (attemptAnswers14m H s padding k store).2.store n

def candidate14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (start : Nat) (store : Store) (j : Nat) :=
  attemptAnswers14m H s padding (start+j) (threadedStore14m H s padding start store j)

theorem candidate_zero14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (k : Nat) (store : Store) : candidate14m H s padding k store 0 = attemptAnswers14m H s padding k store := rfl

theorem candidate_succ14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (k j : Nat) (store : Store) : candidate14m H s padding k store (j+1) =
      candidate14m H s padding (k+1) (attemptAnswers14m H s padding k store).2.store j := by
  simp only [candidate14m,threadedStore14m,Nat.add_assoc,Nat.add_comm 1 j]

def refusedPrefix14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (start : Nat) (store : Store) (n : Nat) : Prop :=
  ∀ j < n, refusal14m (candidate14m H s padding start store j).2.outcome

theorem prefix_succ14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (k n : Nat) (store : Store) : refusedPrefix14m H s padding k store (n+1) ↔
      refusal14m (attemptAnswers14m H s padding k store).2.outcome ∧
      refusedPrefix14m H s padding (k+1) (attemptAnswers14m H s padding k store).2.store n := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro j hj
    simpa only [candidate_succ14m] using h (j+1) (by omega)
  · rintro ⟨h0,ht⟩ j hj
    cases j with
    | zero => exact h0
    | succ j => simpa only [candidate_succ14m] using ht j (by omega)

def terminalOutcome14m (k : Nat) : AttemptOutcome7 → CallOutcome7
  | .refused _ => .exhausted
  | .published p => .published k p
  | .privateCheckFailed why => .privateCheckFailed why
  | .environment why => .environment why

/-- Exhaustion or the first non-refusal, with its exact evaluator/store. -/
theorem loop_split14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (fuel start : Nat) (store : Store) :
    ((callAnswers14m H s padding fuel start store).2.outcome = .exhausted ∧
      refusedPrefix14m H s padding start store fuel) ∨
    ∃ j, j < fuel ∧ refusedPrefix14m H s padding start store j ∧
      ¬ refusal14m (candidate14m H s padding start store j).2.outcome ∧
      (callAnswers14m H s padding fuel start store).2.outcome =
        terminalOutcome14m (start+j) (candidate14m H s padding start store j).2.outcome := by
  induction fuel generalizing start store with
  | zero => exact Or.inl ⟨rfl,by intro j hj; omega⟩
  | succ n ih =>
    cases ho : (attemptAnswers14m H s padding start store).2.outcome with
    | refused why =>
      have eq : (callAnswers14m H s padding (n+1) start store).2.outcome =
          (callAnswers14m H s padding n (start+1) (attemptAnswers14m H s padding start store).2.store).2.outcome := by
        simp only [callAnswers14m,ho,prependAttempt7]
      rcases ih (start+1) (attemptAnswers14m H s padding start store).2.store with h | ⟨j,hj,hp,hn,he⟩
      · exact Or.inl ⟨eq.trans h.1,(prefix_succ14m ..).mpr ⟨⟨why,ho⟩,h.2⟩⟩
      · refine Or.inr ⟨j+1,by omega,(prefix_succ14m ..).mpr ⟨⟨why,ho⟩,hp⟩,?_,?_⟩
        · simpa only [candidate_succ14m] using hn
        · simpa only [candidate_succ14m,Nat.add_assoc,Nat.add_comm 1 j] using eq.trans he
    | privateCheckFailed why =>
      exact Or.inr ⟨0,by omega,by intro j hj; omega,by simp [candidate14m,threadedStore14m,refusal14m,ho],by simp [callAnswers14m,ho,terminalCall7,terminalOutcome14m,candidate14m,threadedStore14m]⟩
    | environment why =>
      exact Or.inr ⟨0,by omega,by intro j hj; omega,by simp [candidate14m,threadedStore14m,refusal14m,ho],by simp [callAnswers14m,ho,terminalCall7,terminalOutcome14m,candidate14m,threadedStore14m]⟩
    | published p =>
      exact Or.inr ⟨0,by omega,by intro j hj; omega,by simp [candidate14m,threadedStore14m,refusal14m,ho],by simp [callAnswers14m,ho,terminalCall7,terminalOutcome14m,candidate14m,threadedStore14m]⟩

/-- A non-refusal following only refusals has a unique position. -/
theorem first_unique14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (start : Nat) (store : Store) (i j : Nat)
    (hi : refusedPrefix14m H s padding start store i)
    (hj : refusedPrefix14m H s padding start store j)
    (ni : ¬ refusal14m (candidate14m H s padding start store i).2.outcome)
    (nj : ¬ refusal14m (candidate14m H s padding start store j).2.outcome) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (ni (hj i h))
  · exact h
  · exact False.elim (nj (hi j h))

theorem first_result14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (fuel start : Nat) (store : Store) (j : Nat) (hj : j < fuel)
    (hp : refusedPrefix14m H s padding start store j)
    (hn : ¬ refusal14m (candidate14m H s padding start store j).2.outcome) :
    (callAnswers14m H s padding fuel start store).2.outcome =
      terminalOutcome14m (start+j) (candidate14m H s padding start store j).2.outcome := by
  rcases loop_split14m H s padding fuel start store with h | ⟨i,hi,hip,hin,he⟩
  · exact False.elim (hn (h.2 j hj))
  · have h := first_unique14m H s padding start store i j hip hp hin hn
    subst i
    exact he

theorem exhausted_iff14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (fuel start : Nat) (store : Store) :
    (callAnswers14m H s padding fuel start store).2.outcome = .exhausted ↔
      refusedPrefix14m H s padding start store fuel := by
  constructor
  · intro he
    rcases loop_split14m H s padding fuel start store with h | ⟨j,hj,hp,hn,hr⟩
    · exact h.2
    · rw [he] at hr
      cases ho : (candidate14m H s padding start store j).2.outcome <;>
        simp [ho,refusal14m] at hn <;> simp [ho,terminalOutcome14m] at hr
  · intro hp
    rcases loop_split14m H s padding fuel start store with h | ⟨j,hj,_,hn,_⟩
    · exact h.1
    · exact False.elim (hn (hp j hj))

/-- Every call-ending nonpublication constructor, with missingData removed. -/
def terminalFailure14m (o : AttemptOutcome7) : Prop :=
  o = .privateCheckFailed .padding ∨ o = .privateCheckFailed .helperLength ∨
  o = .privateCheckFailed .helperSum ∨
  (∃ r, o = .privateCheckFailed (.boundary r)) ∨
  o = .privateCheckFailed .terminal ∨
  o = .environment .entropyOS ∨ o = .environment .entropyZero ∨
  o = .environment .reservation ∨ o = .environment .weightsAllocation ∨
  o = .environment .evaluationAllocation

theorem terminalFailure_cases14m (o : AttemptOutcome7)
    (hm : o ≠ .privateCheckFailed .missingData) :
    (¬ refusal14m o ∧ ¬ ∃ p, o = .published p) ↔ terminalFailure14m o := by
  cases o with
  | refused why => simp [refusal14m,terminalFailure14m]
  | published p => simp [refusal14m,terminalFailure14m]
  | privateCheckFailed why => cases why <;> simp_all [refusal14m,terminalFailure14m]
  | environment why => cases why <;> simp [refusal14m,terminalFailure14m]

theorem candidate_no_missing14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (start j : Nat) (store : Store) :
    (candidate14m H s padding start store j).2.outcome ≠ .privateCheckFailed .missingData := by
  unfold candidate14m
  rw [← attemptCode_eval14m]
  exact actual_attempt_no_missingData14m H s padding _ _

theorem terminalFailure_not_published14m (k : Nat) (o : AttemptOutcome7)
    (h : terminalFailure14m o) :
    ¬ ∃ j p, terminalOutcome14m k o = .published j p := by
  rcases h with rfl | rfl | rfl | ⟨r,rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [terminalOutcome14m]

/-- ITEM A: no probabilities, validity, or arithmetic assumptions. -/
theorem callFailure_decomposition14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m)
    (H : Hash) (store : Store) : callFailure14m s padding H store ↔
    sourcePublicCheck s.publicInput = false ∨
    refusedPrefix14m H s padding 0 store 8 ∨
    ∃ k, k < 8 ∧ refusedPrefix14m H s padding 0 store k ∧
      terminalFailure14m (candidate14m H s padding 0 store k).2.outcome := by
  rw [callFailure14m,honestCallGuarded_eval14m]
  cases hg : sourcePublicCheck s.publicInput with
  | false => simp
  | true =>
    simp only [ite_true,Bool.true_eq_false,false_or]
    constructor
    · intro hf
      rcases loop_split14m H s padding 8 0 store with h | ⟨k,hk,hp,hn,he⟩
      · exact Or.inl h.2
      · refine Or.inr ⟨k,hk,hp,(terminalFailure_cases14m _ (candidate_no_missing14m H s padding 0 k store)).mp ⟨hn,?_⟩⟩
        rintro ⟨p,hpub⟩
        exact hf ⟨k,p,by simpa [hpub,terminalOutcome14m] using he⟩
    · intro h
      rcases h with hp | ⟨k,hk,hp,hbad⟩
      · rw [(exhausted_iff14m ..).mpr hp]
        simp
      · have hn : ¬ refusal14m (candidate14m H s padding 0 store k).2.outcome := by
          exact ((terminalFailure_cases14m _ (candidate_no_missing14m H s padding 0 k store)).mpr hbad).1
        rw [first_result14m H s padding 8 0 store k hk hp hn]
        simpa only [Nat.zero_add] using terminalFailure_not_published14m k _ hbad

/-- Non-failure identifies a unique first publishing candidate. The returned
Publication is exactly that candidate's publication, not a reassembly. -/
theorem published_attempt14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m) (H : Hash)
    (store : Store) (hf : ¬ callFailure14m s padding H store) :
    ∃! k, k < 8 ∧ refusedPrefix14m H s padding 0 store k ∧
      ∃ pub, (candidate14m H s padding 0 store k).2.outcome = .published pub ∧
        (eval H (honestCallGuarded14m s padding store)).2.outcome = .published k pub := by
  have hex : ∃ k p, (eval H (honestCallGuarded14m s padding store)).2.outcome = .published k p :=
    Classical.not_not.mp hf
  obtain ⟨k,p,hpub⟩ := hex
  have hg : sourcePublicCheck s.publicInput = true := by
    cases he : sourcePublicCheck s.publicInput
    · simp [honestCallGuarded_eval14m,he] at hpub
    · rfl
  have hclosed : (callAnswers14m H s padding 8 0 store).2.outcome = .published k p := by
    simpa [honestCallGuarded_eval14m,hg] using hpub
  rcases loop_split14m H s padding 8 0 store with h | ⟨j,hj,hp,hn,he⟩
  · rw [h.1] at hclosed
    cases hclosed
  · have ho : (candidate14m H s padding 0 store j).2.outcome = .published p ∧ j = k := by
      rw [hclosed] at he
      cases hc : (candidate14m H s padding 0 store j).2.outcome <;>
        simp [hc,refusal14m] at hn <;> simp [hc,terminalOutcome14m] at he
      rcases he with ⟨rfl,rfl⟩
      exact ⟨rfl,rfl⟩
    obtain ⟨hc,rfl⟩ := ho
    refine ⟨j,⟨hj,hp,p,hc,hpub⟩,?_⟩
    rintro i ⟨_,hip,pi,hpi,_⟩
    exact first_unique14m H s padding 0 store i j hip hp
      (by simp [hpi,refusal14m]) (by simp [hc,refusal14m])

/-- The selected candidate is the actual receipt at that list position, with
its exact reads and result; no equality of publications substitutes for a run. -/
theorem candidate_receipt14m {C D : Type} (H : Hash) (s : CallInputs7 C D) (padding : Padding14m)
    (fuel start : Nat) (store : Store) (j : Nat) (hj : j < fuel)
    (hp : refusedPrefix14m H s padding start store j)
    (hn : ¬ refusal14m (candidate14m H s padding start store j).2.outcome) :
    (callAnswers14m H s padding fuel start store).2.attempts[j]? =
      some ⟨start+j,(candidate14m H s padding start store j).1,
        (candidate14m H s padding start store j).2⟩ := by
  induction j generalizing fuel start store with
  | zero =>
    cases fuel with
    | zero => omega
    | succ n =>
      cases ho : (attemptAnswers14m H s padding start store).2.outcome
      · exact False.elim (hn ⟨_,ho⟩)
      all_goals simp [callAnswers14m,ho,terminalCall7,candidate14m,threadedStore14m]
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ n =>
      have pre := (prefix_succ14m H s padding start j store).mp hp
      obtain ⟨why,ho⟩ := pre.1
      have he := ih n (start+1) (attemptAnswers14m H s padding start store).2.store
        (by omega) pre.2 (by simpa only [candidate_succ14m] using hn)
      simpa only [callAnswers14m,ho,prependAttempt7,List.getElem?_cons_succ,
        candidate_succ14m,Nat.add_assoc,Nat.add_comm 1 j] using he

/-- Exact inputs used by candidate k: actual store threading and preassigned
coins. The nonce is NOT generated by incrementing a store counter. -/
def nonceUsed14m {C D : Type} (s : CallInputs7 C D) (_initialStore : Store)
    (k : Nat) : State := (s.data k).coins.1

theorem publishing_inputs14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m) (H : Hash)
    (store : Store) (k : Nat) :
    candidate14m H s padding 0 store k =
      eval H (attemptCode14m s padding k (threadedStore14m H s padding 0 store k)) ∧
    (attemptData7 s.data k (threadedStore14m H s padding 0 store k)).store =
      threadedStore14m H s padding 0 store k ∧
    (attemptData7 s.data k (threadedStore14m H s padding 0 store k)).coins.1 =
      nonceUsed14m s store k := by
  refine ⟨?_,rfl,rfl⟩
  simpa only [candidate14m,Nat.zero_add] using
    (attemptCode_eval14m H s padding k (threadedStore14m H s padding 0 store k)).symm



inductive PublishedBytesResult14m where
  | invalidPublic14m
  | retryExhausted14m
  | privateCheckFailed14m (why : PrivateFailure7)
  | environment14m (why : Environment7)
  | packFailure14m (why : PackError13p)
  | published14m (attempt : Nat) (publication : Publication) (body : Bytes)

/-- Composite honest-call body, before the further verifier self-check.
i.stored in OutputProperties (AspisHonestCompletenessStatement:66) is parsed
directly by parseSummed and is therefore the 55815-byte BODY. Candidate
account framing is outside this stored carrier and is not prepended here. -/
def honestPublishedBytes14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m) (a : ArithFinal13p)
    (store : Store) : Program Bytes State PublishedBytesResult14m :=
  bind (honestCallGuarded14m s padding store) fun call =>
  match call.outcome with
  | .invalidPublic => .done .invalidPublic14m
  | .exhausted => .done .retryExhausted14m
  | .privateCheckFailed why => .done (.privateCheckFailed14m why)
  | .environment why => .done (.environment14m why)
  | .published k pub => bind (packPost13p a s.publicInput pub) fun packed =>
    match packed with
    | .error13p why => .done (.packFailure14m why)
    | .packed13p cert slots => .done (.published14m k pub
        (encodeSummed12c s.publicInput pub (.packed13p cert slots)))

/-- No self-check is inserted. Both programs' chronological reads are retained. -/
theorem honestPublishedBytes_eval14m {C D : Type} (s : CallInputs7 C D) (padding : Padding14m)
    (a : ArithFinal13p) (store : Store) (H : Hash) (k : Nat) (p : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p)
    (call : (eval H (honestCallGuarded14m s padding store)).2.outcome = .published k p)
    (packed : (eval H (packPost13p a s.publicInput p)).2 = .packed13p cert slots) :
    eval H (honestPublishedBytes14m s padding a store) =
      ((eval H (honestCallGuarded14m s padding store)).1 ++
        (eval H (packPost13p a s.publicInput p)).1,
       .published14m k p (encodeSummed12c s.publicInput p (.packed13p cert slots))) := by
  simp [honestPublishedBytes14m,eval_bind,call,packed,eval]



/-- Success excludes the replay-error branch; this is a run consequence,
not an extra assumption that the honest replay checks pass. -/
theorem pack_success_reads14m (a : ArithFinal13p) (x : Public) (p : Publication)
    (H : Hash) (cert : Certificate13p) (slots : MergedSlots13p)
    (packed : (eval H (packPost13p a x p)).2 = .packed13p cert slots) :
    (eval H (packPost13p a x p)).1.length = 136 := by
  cases hr : (closedReplay13p a x p H 115 0 []).2 with
  | error why => simp [packPost13p_eval,closedPack13p,hr] at packed
  | ok vs => exact packPost13p_count a x p H vs hr

/-- Actual chronological count: earlier refusals are included in the prover
count; the post-processor adds 115 replay and 21 final reads. -/
theorem honestPublishedBytes_count14m {C D : Type} (s : CallInputs7 C D)
    (padding : Padding14m) (a : ArithFinal13p) (store : Store) (H : Hash)
    (k : Nat) (p : Publication) (cert : Certificate13p) (slots : MergedSlots13p)
    (call : (eval H (honestCallGuarded14m s padding store)).2.outcome = .published k p)
    (packed : (eval H (packPost13p a s.publicInput p)).2 = .packed13p cert slots) :
    (eval H (honestPublishedBytes14m s padding a store)).1.length =
      (eval H (honestCallGuarded14m s padding store)).1.length + 136 ∧
    (eval H (honestPublishedBytes14m s padding a store)).1.length ≤ 28427192 := by
  rw [honestPublishedBytes_eval14m s padding a store H k p cert slots call packed]
  simp only [List.length_append,pack_success_reads14m a s.publicInput p H cert slots packed]
  refine ⟨True.intro,?_⟩
  have bound := honestCallGuarded_slots14m H s padding store
  rw [call_capacity_numbers.2] at bound
  omega

#print axioms prefix_before_selector14m
#print axioms guarded_prefix_reads14m
#print axioms prefix_reads_equal14m
#print axioms prefix_reads14m
#print axioms prefix_classified14m
#print axioms actual_refusal_reasons14m
#print axioms loop_split14m
#print axioms callFailure_decomposition14m
#print axioms published_attempt14m
#print axioms candidate_receipt14m
#print axioms publishing_inputs14m
#print axioms honestPublishedBytes_eval14m
#print axioms pack_success_reads14m
#print axioms honestPublishedBytes_count14m
end PVSim.Causal
end
