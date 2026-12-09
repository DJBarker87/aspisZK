import PlatformWord
import R2LCompilePublicShape
import CpLinkRefusal

/-!
# CpAlign Part 1a: Precheck Discharge & Environment `Terminal21` Analysis (`CpAlignPrecheck`)

1. **`publicPrecheck21_attemptInput`** (unconditional):
   `publicPrecheck21 (attemptInput c pc) = true` for every `c : CompiledPayment` and `pc : PC50`.
2. **`FreshCallEnvOk c pc`**: pure environment / randomness hypothesis (OS `getrandom` available,
   nonzero nonce + at least one nonzero fill per attempt, pairwise distinct attempt nonces across
   the 8 attempts). Zero assumptions about Aspis code or the random oracle `H`.
3. **`callCode21_env_safe`**: under `FreshCallEnvOk c pc`, `honestCall21 (attemptInput c pc) []`
   never returns `.terminal .entropyOS`, `.terminal .entropyZero`, or `.terminal .reservation`.
4. **Explicit reachability witnesses** (`honestCall21_reaches_entropyOS`,
   `honestCall21_reaches_entropyZero`, `attemptCode21_reaches_reservation`): proves all 3
   environment outcomes are genuinely reachable when `FreshCallEnvOk` fails.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Causal
open PTOP.R2L PTOP.R2L.Repair
open PTOP.AspisPrivacyCertificate50P
open ManySpend.Multi ManySpend.Quick
open CpLink

attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## 1. Unconditional Discharge of `hPrecheck` -/

/-- `publicPrecheck21 (attemptInput c pc) = true` holds UNCONDITIONALLY for every
`c : CompiledPayment` and `pc : PC50`. -/
theorem publicPrecheck21_attemptInput (c : CompiledPayment) (pc : PC50) :
    publicPrecheck21 (attemptInput c pc) = true := by
  unfold publicPrecheck21
  have hv : (attemptInput c pc).variant = 2 := rfl
  have hp : (attemptInput c pc).publicInput =
      Compile.sourcePublic (I3.publicOf32 c.payment c.compiled) := rfl
  rw [hv, hp]
  simp only [decide_true, Bool.true_and]
  exact Compile.source_public_guard (I3.publicOf32 c.payment c.compiled)

/-! ## 2. Environment Hypothesis & Exclusion of `.entropyOS`, `.entropyZero`, `.reservation` -/

/-- Pure environment / randomness condition for a fresh-wallet 8-attempt call:
1. `entropy_avail`: OS `getrandom` does not fail on any of the `8 × 16` fill slots.
2. `coins_nonzero`: every attempt `k : Fin 8` has a nonzero nonce and at least one fill slot
   `i : Fin 16` with both `root` and `saltSeed` nonzero (failure probability under uniform `pc`
   is `≤ 8 * (2^-256 + (2 * 2^-256)^16)`).
3. `nonces_distinct`: the 8 attempt nonces drawn by `pc` are pairwise distinct (failure
   probability under uniform `pc` is `≤ 28 / 2^256`).
NONE of these three conditions is about Aspis code or the random oracle `H`. -/
structure FreshCallEnvOk (c : CompiledPayment) (pc : PC50) : Prop where
  entropy_avail : ∀ (k : Fin 8) (i : Fin 16), (c.effects.data k.val).available i = true
  coins_nonzero : ∀ k : Fin 8,
    PVSim.Prelude.nonzero (pc (k, .nonce)) ∧
    ∃ i : Fin 16, PVSim.Prelude.nonzero (pc (k, .root i)) ∧ PVSim.Prelude.nonzero (pc (k, .saltSeed i))
  nonces_distinct : Function.Injective (fun k : Fin 8 => pc (k, .nonce))

private theorem entropy_ok_of_avail_and_nonzero
    (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool)
    (hav : ∀ i : Fin 16, available i = true)
    (ls : List (Fin 16))
    (hex : ∃ i ∈ ls, PVSim.Prelude.nonzero (t i).1 ∧ PVSim.Prelude.nonzero (t i).2) :
    ∃ sec : Secrets, PVSim.Prelude.entropy nonce t available ls = .ok sec ∧ sec.nonce = nonce := by
  induction ls with
  | nil =>
    obtain ⟨_, hmem, _⟩ := hex
    simp at hmem
  | cons i rest ih =>
    unfold PVSim.Prelude.entropy
    rw [hav i]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hnz : PVSim.Prelude.nonzero (t i).1 ∧ PVSim.Prelude.nonzero (t i).2
    · rw [if_pos hnz]
      exact ⟨⟨nonce, (t i).1, (t i).2⟩, rfl, rfl⟩
    · rw [if_neg hnz]
      apply ih
      obtain ⟨j, hj, hjn⟩ := hex
      rcases List.mem_cons.mp hj with rfl | hrest
      · exact absurd hjn hnz
      · exact ⟨j, hrest, hjn⟩

theorem getSecrets_ok_of_env
    (c : CompiledPayment) (pc : PC50) (hEnv : FreshCallEnvOk c pc) (k : Fin 8) :
    ∃ sec : Secrets,
      PVSim.Prelude.getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec ∧
      sec.nonce = pc (k, .nonce) := by
  unfold PVSim.Prelude.getSecrets coinsOf50
  dsimp only
  rw [if_pos (hEnv.coins_nonzero k).1]
  apply entropy_ok_of_avail_and_nonzero _ _ _ (hEnv.entropy_avail k) (List.finRange 16)
  obtain ⟨i, hi⟩ := (hEnv.coins_nonzero k).2
  exact ⟨i, List.mem_finRange i, hi⟩

private theorem materialCode_outcome_and_store
    (H : Hash) (enc : Encoder480) (w : Witness) (ctx : Context) (s : Secrets) (ns : Store) :
    let r := (eval H (materialCode enc w ctx s ns)).2
    r.store = ns ∧
    r.outcome ≠ .Rejected .entropyOS ∧
    r.outcome ≠ .Rejected .entropyZero ∧
    r.outcome ≠ .Rejected .reservation := by
  dsimp only
  unfold materialCode
  rw [askAll_eval]; dsimp only
  rw [eval_bind]; dsimp only
  split
  · simp [eval]
  · rw [askAll_eval]; dsimp only
    rw [askAll_eval]; dsimp only
    rw [eval_bind]; dsimp only
    split
    · simp [eval]
    · simp [eval_bind, eval]

private theorem preludeCode_ok_no_env_rejection
    (H : Hash) (st : Statement) (w : Witness) (coins : Coins) (enc : Encoder480)
    (available : Fin 16 → Bool) (store : Store) (sec : Secrets)
    (hsec : PVSim.Prelude.getSecrets coins available = .ok sec)
    (hfresh : ∀ old ∈ store, old.2 ≠ sec.nonce) :
    let p := (eval H (preludeCode st w coins enc available store)).2
    (∃ dig : State, p.store = store ++ [(dig, sec.nonce)]) ∧
    p.outcome ≠ .Rejected .entropyOS ∧
    p.outcome ≠ .Rejected .entropyZero ∧
    p.outcome ≠ .Rejected .reservation := by
  dsimp only
  unfold preludeCode
  rw [hsec]
  rw [askAll_eval]; dsimp only
  rw [askAll_eval]; dsimp only
  set dig := answerAt (List.map H [(ExtraFrame.statement st.pub.pubBytes).address]) 0
  have hres : reserve dig sec.nonce store = some (store ++ [(dig, sec.nonce)]) := by
    unfold reserve
    rw [if_neg]
    rintro ⟨old, hold, heq⟩
    exact hfresh old hold heq
  rw [hres]
  rw [eval_bind]; dsimp only [eval]
  obtain ⟨hst, h1, h2, h3⟩ := materialCode_outcome_and_store H enc w _ sec (store ++ [(dig, sec.nonce)])
  exact ⟨⟨dig, hst⟩, h1, h2, h3⟩

private theorem semanticFrom3_ne_prelude_stop
    (x : AspisRR.Public) (H : Hash) (a : Nat) (c0 : Coins) (store : Store) (r : Ready)
    (s : State) (prior : List EEvent) (helper : Semantic.Helper) (pad : Semantic.Pad)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (why : Rejection) :
    (semanticFrom3 x H a c0 store r s prior helper pad enc mask).outcome ≠ .stopped (.prelude why) := by
  unfold semanticFrom3
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · simp

private theorem finishAttempt21_ne_env_terminal
    {C D : Type} (s : CallInputs21 C D) (d : AttemptData) (pad : Semantic.Padding)
    (rs : List (Bytes × State)) (o : Result6) (tag : Terminal21)
    (htag : tag = .entropyOS ∨ tag = .entropyZero ∨ tag = .reservation)
    (hnoOS : (eval (received rs) (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome ≠ .Rejected .entropyOS)
    (hnoZero : (eval (received rs) (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome ≠ .Rejected .entropyZero)
    (hnoRes : (eval (received rs) (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome ≠ .Rejected .reservation) :
    (finishAttempt21 s d pad rs o).outcome ≠ .terminal tag := by
  unfold finishAttempt21 prefixRun7
  dsimp only
  cases hpo : (eval (received rs) (preludeCode ⟨s.publicInput, d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2.outcome with
  | Rejected why =>
    cases why with
    | entropyOS => exact absurd hpo hnoOS
    | entropyZero => exact absurd hpo hnoZero
    | reservation => exact absurd hpo hnoRes
    | maskExhausted => simp [preludeFailure21]
    | dExhausted => simp [preludeFailure21]
  | Accepted r =>
    simp only [hpo, semanticCode_eval]
    cases hsem : (semanticFrom3 _ _ _ _ _ _ _ _ _ _ _ _).outcome with
    | stopped sw =>
      cases sw with
      | prelude rw => exact absurd hsem (semanticFrom3_ne_prelude_stop _ _ _ _ _ _ _ _ _ _ _ _ rw)
      | helper hw =>
        cases hw <;> rcases htag with rfl | rfl | rfl <;> simp [semanticFailure21]
      | padding => rcases htag with rfl | rfl | rfl <;> simp [semanticFailure21]
      | helperLength => rcases htag with rfl | rfl | rfl <;> simp [semanticFailure21]
      | helperSum => rcases htag with rfl | rfl | rfl <;> simp [semanticFailure21]
    | success sem =>
      simp only [hsem]
      cases o.priorResult.cut with
      | «prefix» => rcases htag with rfl | rfl | rfl <;> simp
      | sumcheck sw =>
        cases sw <;> rcases htag with rfl | rfl | rfl <;> simp
      | equalCirclePoints => simp
      | success =>
      cases ho : o.opening with
      | none => simp only [ho]; rcases htag with rfl | rfl | rfl <;> simp
      | some op =>
        simp only [ho]
        cases hoc : op.cut with
        | variant => simp only [hoc]; rcases htag with rfl | rfl | rfl <;> simp
        | weightsAllocation => simp only [hoc]; rcases htag with rfl | rfl | rfl <;> simp
        | evaluationAllocation => simp only [hoc]; rcases htag with rfl | rfl | rfl <;> simp
        | queryExhausted => simp only [hoc]; simp
        | success =>
          simp only [hoc]
          cases hsc : o.priorResult.sumcheck <;> cases hcir : o.priorResult.circle <;> simp only [hsc, hcir]
          · rcases htag with rfl | rfl | rfl <;> simp
          · rcases htag with rfl | rfl | rfl <;> simp
          · rcases htag with rfl | rfl | rfl <;> simp
          · rename_i sc circ
            cases hch : challenges7 sem sc circ op with
            | none => simp only [hch]; rcases htag with rfl | rfl | rfl <;> simp
            | some c7 =>
              simp only [hch]
              unfold postQuery21
              split_ifs <;> simp

theorem attemptCode21_env_safe
    (c : CompiledPayment) (pc : PC50) (hEnv : FreshCallEnvOk c pc)
    (H : Hash) (k : Fin 8) (store : Store)
    (hfresh : ∀ old ∈ store, old.2 ≠ pc (k, .nonce)) :
    let res := (eval H (attemptCode21 (attemptInput c pc) k.val store)).2
    (∃ dig : State, res.store = store ++ [(dig, pc (k, .nonce))]) ∧
    res.outcome ≠ .terminal .entropyOS ∧
    res.outcome ≠ .terminal .entropyZero ∧
    res.outcome ≠ .terminal .reservation := by
  obtain ⟨sec, hsec, hnonce⟩ := getSecrets_ok_of_env c pc hEnv k
  have hcoins : ((attemptData7 (backbone21 (attemptInput c pc)).data k.val store).coins) =
      coinsOf50 pc k := by
    simp [attemptData7, backbone21, attemptInput, withCoins50, k.isLt]
  have havail : ((attemptData7 (backbone21 (attemptInput c pc)).data k.val store).available) =
      (c.effects.data k.val).available := by
    simp [attemptData7, backbone21, attemptInput, withCoins50, k.isLt, rowOf_available]
  have hstore_eq : (attemptData7 (backbone21 (attemptInput c pc)).data k.val store).store = store := rfl
  have hfresh' : ∀ old ∈ store, old.2 ≠ sec.nonce := by
    rw [hnonce]; exact hfresh
  dsimp only
  simp only [attemptCode21, eval_bind, record_eval, eval]
  set d := attemptData7 (backbone21 (attemptInput c pc)).data k.val store
  set r := eval H (preludeProgram14m d (attemptInput c pc).publicInput)
  set pad := selectPadding14m (attemptInput c pc).fallbackPadding (padding21 (attemptInput c pc)) r.2
  set q := eval H (afterPrelude614m d (attemptInput c pc).publicInput (attemptInput c pc).history
    (attemptInput c pc).helper pad (backbone21 (attemptInput c pc)).encodeC2
    (backbone21 (attemptInput c pc)).maskSum (backbone21 (attemptInput c pc)).arith4
    (backbone21 (attemptInput c pc)).arith5 r)
  have hp := preludeCode_ok_no_env_rejection (received (r.1 ++ q.1))
    ⟨(attemptInput c pc).publicInput, d.variant⟩
    d.witness d.coins d.encoder d.available d.store sec
    (by rw [hcoins, havail]; exact hsec) (by rw [hstore_eq]; exact hfresh')
  obtain ⟨⟨dig, hst⟩, hnoOS, hnoZero, hnoRes⟩ := hp
  refine ⟨⟨dig, ?_⟩, ?_, ?_, ?_⟩
  · change (finishAttempt21 (attemptInput c pc) d pad (r.1 ++ q.1) q.2).store = _
    unfold finishAttempt21 prefixRun7
    dsimp only
    rw [hst, hstore_eq, hnonce]
  · exact finishAttempt21_ne_env_terminal _ d pad (r.1 ++ q.1) q.2 .entropyOS (Or.inl rfl) hnoOS hnoZero hnoRes
  · exact finishAttempt21_ne_env_terminal _ d pad (r.1 ++ q.1) q.2 .entropyZero (Or.inr (Or.inl rfl)) hnoOS hnoZero hnoRes
  · exact finishAttempt21_ne_env_terminal _ d pad (r.1 ++ q.1) q.2 .reservation (Or.inr (Or.inr rfl)) hnoOS hnoZero hnoRes

theorem callCode21_env_safe
    (c : CompiledPayment) (pc : PC50) (hEnv : FreshCallEnvOk c pc)
    (H : Hash) (fuel k0 : Nat) (hbound : fuel + k0 ≤ 8) (store : Store)
    (hprior : ∀ old ∈ store, ∃ j : Fin 8, j.val < k0 ∧ old.2 = pc (j, .nonce)) :
    let out := (eval H (callCode21 (attemptInput c pc) fuel k0 store)).2.outcome
    out ≠ .terminal .entropyOS ∧
    out ≠ .terminal .entropyZero ∧
    out ≠ .terminal .reservation := by
  induction fuel generalizing k0 store with
  | zero =>
    simp [callCode_eval21, callAnswers21]
  | succ n ih =>
    have hk : k0 < 8 := by omega
    let kf : Fin 8 := ⟨k0, hk⟩
    have hfresh : ∀ old ∈ store, old.2 ≠ pc (kf, .nonce) := by
      intro old hold heq
      obtain ⟨j, hjlt, hjeq⟩ := hprior old hold
      have hkf : j = kf := hEnv.nonces_distinct (hjeq.symm.trans heq)
      have hval : j.val = k0 := congrArg Fin.val hkf
      omega
    obtain ⟨⟨dig, hst⟩, hnoOS, hnoZero, hnoRes⟩ :=
      attemptCode21_env_safe c pc hEnv H kf store hfresh
    dsimp only
    rw [callCode_eval21]; dsimp only [callAnswers21]
    cases ho : (attemptAnswers21 H (attemptInput c pc) k0 store).2.outcome with
    | refused _ =>
      dsimp only [prependAttempt21]
      have hprior' : ∀ old ∈ (attemptAnswers21 H (attemptInput c pc) k0 store).2.store,
          ∃ j : Fin 8, j.val < k0 + 1 ∧ old.2 = pc (j, .nonce) := by
        intro old hold
        have hold' : old ∈ store ++ [(dig, pc (kf, .nonce))] := by
          change old ∈ (eval H (attemptCode21 (attemptInput c pc) k0 store)).2.store at hold
          rwa [hst] at hold
        rcases List.mem_append.mp hold' with hmem | hmem
        · obtain ⟨j, hjlt, hjeq⟩ := hprior old hmem
          exact ⟨j, by omega, hjeq⟩
        · simp only [List.mem_singleton] at hmem
          subst hmem
          exact ⟨kf, by dsimp [kf]; omega, rfl⟩
      have htail := ih (k0 + 1) (by omega)
        (attemptAnswers21 H (attemptInput c pc) k0 store).2.store hprior'
      simpa only [callCode_eval21] using htail
    | terminal why =>
      simp only [terminalCall21, terminalOutcome21, ho]
      refine ⟨?_, ?_, ?_⟩
      · intro heq; have := CallOutcome21.terminal.inj heq; subst this; exact hnoOS ho
      · intro heq; have := CallOutcome21.terminal.inj heq; subst this; exact hnoZero ho
      · intro heq; have := CallOutcome21.terminal.inj heq; subst this; exact hnoRes ho
    | published _ =>
      simp only [terminalCall21, terminalOutcome21, ho]
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; cases h)

/-! ## 3. Explicit Reachability Witnesses for the 3 Environment Outcomes -/

/-- Reachability witness 1: if OS `getrandom` is unavailable on `(attempt 0, fill 0)` and
`pc (0, .nonce)` is nonzero, `honestCall21 (attemptInput c pc) []` returns `.terminal .entropyOS`. -/
theorem honestCall21_reaches_entropyOS
    (c : CompiledPayment) (pc : PC50) (H : Hash)
    (hnz : PVSim.Prelude.nonzero (pc (0, .nonce)))
    (hunavail : (c.effects.data 0).available 0 = false) :
    (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .entropyOS := by
  have hgs : PVSim.Prelude.getSecrets (coinsOf50 pc 0) (c.effects.data 0).available = .error true := by
    unfold PVSim.Prelude.getSecrets coinsOf50
    dsimp only
    rw [if_pos hnz]
    have hfr : List.finRange 16 = 0 :: (List.finRange 16).tail := by decide
    rw [hfr]
    simp [PVSim.Prelude.entropy, hunavail]
  have h0 : (eval H (attemptCode21 (attemptInput c pc) 0 [])).2.outcome = .terminal .entropyOS := by
    simp only [attemptCode21, eval_bind, record_eval, eval, finishAttempt21, prefixRun7]
    unfold preludeCode
    have hcoins : (attemptData7 (backbone21 (attemptInput c pc)).data 0 []).coins = coinsOf50 pc 0 := by
      simp [attemptData7, backbone21, attemptInput, withCoins50]
    have hav : (attemptData7 (backbone21 (attemptInput c pc)).data 0 []).available =
        (c.effects.data 0).available := by
      simp [attemptData7, backbone21, attemptInput, withCoins50, rowOf_available]
    rw [hcoins, hav, hgs]
    simp [eval, preludeFailure21]
  unfold honestCall21
  rw [callCode_eval21]
  dsimp only [callAnswers21, attemptAnswers21]
  simp [h0, terminalCall21, terminalOutcome21]

/-- Reachability witness 2: if attempt 0 has an all-zero nonce (`¬ nonzero (pc (0, .nonce))`),
`honestCall21 (attemptInput c pc) []` returns `.terminal .entropyZero`. -/
theorem honestCall21_reaches_entropyZero
    (c : CompiledPayment) (pc : PC50) (H : Hash)
    (hzero : ¬ PVSim.Prelude.nonzero (pc (0, .nonce))) :
    (eval H (honestCall21 (attemptInput c pc) [])).2.outcome = .terminal .entropyZero := by
  have hgs : PVSim.Prelude.getSecrets (coinsOf50 pc 0) (c.effects.data 0).available = .error false := by
    unfold PVSim.Prelude.getSecrets coinsOf50
    dsimp only
    rw [if_neg hzero]
  have h0 : (eval H (attemptCode21 (attemptInput c pc) 0 [])).2.outcome = .terminal .entropyZero := by
    simp only [attemptCode21, eval_bind, record_eval, eval, finishAttempt21, prefixRun7]
    unfold preludeCode
    have hcoins : (attemptData7 (backbone21 (attemptInput c pc)).data 0 []).coins = coinsOf50 pc 0 := by
      simp [attemptData7, backbone21, attemptInput, withCoins50]
    have hav : (attemptData7 (backbone21 (attemptInput c pc)).data 0 []).available =
        (c.effects.data 0).available := by
      simp [attemptData7, backbone21, attemptInput, withCoins50, rowOf_available]
    rw [hcoins, hav, hgs]
    simp [eval, preludeFailure21]
  unfold honestCall21
  rw [callCode_eval21]
  dsimp only [callAnswers21, attemptAnswers21]
  simp [h0, terminalCall21, terminalOutcome21]

/-- Reachability witness 3: if `store` already contains `pc (k, .nonce)` and `getSecrets` succeeds
at attempt `k`, then `attemptCode21 (attemptInput c pc) k.val store` returns `.terminal .reservation`. -/
theorem attemptCode21_reaches_reservation
    (c : CompiledPayment) (pc : PC50) (H : Hash) (k : Fin 8) (store : Store)
    (sec : Secrets)
    (hsec : PVSim.Prelude.getSecrets (coinsOf50 pc k) (c.effects.data k.val).available = .ok sec)
    (hdup : ∃ old ∈ store, old.2 = pc (k, .nonce)) :
    (eval H (attemptCode21 (attemptInput c pc) k.val store)).2.outcome = .terminal .reservation := by
  have hnonce : sec.nonce = pc (k, .nonce) := (get_secrets_fields50 _ _ _ hsec).1
  simp only [attemptCode21, eval_bind, record_eval, eval, finishAttempt21, prefixRun7]
  unfold preludeCode
  have hcoins : (attemptData7 (backbone21 (attemptInput c pc)).data k.val store).coins =
      coinsOf50 pc k := by
    simp [attemptData7, backbone21, attemptInput, withCoins50, k.isLt]
  have hav : (attemptData7 (backbone21 (attemptInput c pc)).data k.val store).available =
      (c.effects.data k.val).available := by
    simp [attemptData7, backbone21, attemptInput, withCoins50, k.isLt, rowOf_available]
  have hst : (attemptData7 (backbone21 (attemptInput c pc)).data k.val store).store = store := rfl
  rw [hcoins, hav, hst, hsec]
  rw [askAll_eval]; dsimp only
  rw [askAll_eval]; dsimp only
  set dig := answerAt (List.map _ [(ExtraFrame.statement (attemptInput c pc).publicInput.pubBytes).address]) 0
  have hres : reserve dig sec.nonce store = none := by
    unfold reserve
    rw [if_pos]
    rwa [hnonce]
  rw [hres]
  simp [eval, preludeFailure21]

#print axioms publicPrecheck21_attemptInput
#print axioms callCode21_env_safe
#print axioms honestCall21_reaches_entropyOS
#print axioms honestCall21_reaches_entropyZero
#print axioms attemptCode21_reaches_reservation

end CpAlign
end
