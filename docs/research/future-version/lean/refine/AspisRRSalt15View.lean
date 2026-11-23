import AspisRRSalt14Call
import AspisRRSalt9View

/-! RR-SALT round 15, item 1 (part 1): the view before call `m` of `genR3`.

`genR3` is `VisitTrace.experiment` over `VisitTrace.game` with the sampler `sampleR D.P D.acc tape`
and the code `callCodeR3 D tape`. Round 6's block functions (`canonS`, `viewS`) are generic in the
sampler and the code, so they apply to it directly. This module proves, for that pair:

* `canonS_consistent`: every log entry of the blocks before call `m` is an answer of the oracle.
* `histBC` and `canonS_split`: the history at the start of call `m` (before its sampler) as a
  function of the oracle, and the exact block form of the run at call `m`: the blocks before it,
  then call `m`'s block, whose sampler log is `eval K (sampleR .. m 0)` and whose code log is
  the run of `callCodeR3` on `hxS .. K m (histBC ..)`.
* `histBC_oracle`: two oracles that agree on every entry of the view before call `m` give the same
  history at call `m`; with `viewS_oracle` (round 9), the same view.
* `genR3_log_split`: the log of `genR3` is the view before call `m`, the sampler log of call `m`,
  the log of the code of call `m` (its tree stages), the later blocks and the verifier tail.
* `ovO`, `viewR3_ov`: the oracle `K` overridden at the derivation addresses of call `m` by any
  salt matrix `omega` has the same view and the same history at call `m` as `K`, provided the view
  of `K` contains no derivation address of call `m` (`NoTouch`). `NoTouch` is an event of the
  view; it is not a restriction on the adversary and is charged separately (TouchLab).
* `viewR3_congr`, `viewR3_update`: the view is a function of the tape coordinates below `m` only.
* `cacheLogR3`, `kfullR3`, `cacheLog_sufSub`, `cacheLog_length`: the cache log before the tree
  stages of call `m`, `view ++ sampler log`, has its key suffixes inside the omega-independent list
  `kfullR3` (the view keys, one derivation address per attempt, and the tail read), and its length is
  at most the view length plus `8 * 786432 + 1`.

Nothing restricts what the adversary submits or queries; the only budget is a count of log entries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt15
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11 AspisRR.RoundSalt12
open AspisRR.RoundSalt13 AspisRR.RoundSalt14 AspisRR.RoundSalt6
attribute [local instance] Classical.propDecidable
attribute [local irreducible] TT3

/-! ### Consistency of the blocks before call `m` -/

theorem canonS_consistent (smp : SampFam) (cd : CodeS) (K : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k → k ≤ m →
      ∀ e ∈ (before (m - k) (canonS smp cd K k C h)).flatMap Blk.log, e.2 = K e.1 := by
  intro n C
  induction C with
  | submit P =>
    intro k h hk km e he
    simp only [canonS, before, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Blk.log] at he
    exact FS.eval_consistent K P e he
  | ask a f ih =>
    intro k h hk km e he
    simp only [canonS, before, List.flatMap_cons, Blk.log, List.mem_append,
      List.mem_singleton] at he
    rcases he with rfl | he
    · rfl
    · exact ih (K a) k ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ hk km e he
  | call f ih =>
    intro k h hk km e he
    by_cases lt : k < m
    · have idx : m - k = (m - (k + 1)) + 1 := by omega
      rw [idx, canonS_call_eq] at he
      simp only [before, List.flatMap_cons, Blk.log, List.mem_append] at he
      rcases he with (he | he) | he
      · exact FS.eval_consistent K _ e he
      · exact FS.eval_consistent K _ e he
      · exact ih _ (k + 1) _ (hnS_replies smp cd K k h hk) (by omega) e he
    · have kk : m - k = 0 := by omega
      rw [kk, canonS_call_eq] at he
      simp only [before, List.flatMap_nil] at he
      exact absurd he List.not_mem_nil

theorem before_zero_call (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List Blk) :
    before 0 (Blk.call S CL v :: bs) = [] := rfl

/-! ### The history at call `m` -/

/-- The history at the start of call `m` (before its sampler), along the blocks of the game of
`smp` and `cd` under the oracle `K`, from call index `k` and history `h`. -/
def histBC (smp : SampFam) (cd : CodeS) (K : Bytes → State) (m : Nat) :
    {n : Nat} → Nat → CampN n → History → History
  | _, _, .submit _, h => h
  | _, k, .ask a f, h =>
      histBC smp cd K m k (f (K a)) ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩
  | _, k, .call f, h =>
      if m ≤ k then h
      else histBC smp cd K m (k + 1) (f (cS smp cd K k h).2.reply) (hnS smp cd K k h)

theorem histBC_replies (smp : SampFam) (cd : CodeS) (K : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k → k ≤ m →
      m < k + n → (histBC smp cd K m k C h).replies.length = m := by
  intro n C
  induction C with
  | submit P => intro k h hk km lt; omega
  | ask a f ih =>
    intro k h hk km lt
    simp only [histBC]
    exact ih (K a) k ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ hk km lt
  | call f ih =>
    intro k h hk km lt
    by_cases hmk : m ≤ k
    · simp only [histBC, if_pos hmk]
      omega
    · simp only [histBC, if_neg hmk]
      exact ih _ (k + 1) _ (hnS_replies smp cd K k h hk) (by omega) (by omega)

/-- The blocks of the game split at call `m`: the blocks before it, then its own block. -/
theorem canonS_split (smp : SampFam) (cd : CodeS) (K : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k → k ≤ m →
      m < k + n →
      ∃ post : List Blk,
        canonS smp cd K k C h =
          before (m - k) (canonS smp cd K k C h) ++
          Blk.call (eval K (smp m 0)).1 (cS smp cd K m (histBC smp cd K m k C h)).1
            ⟨(eval K (smp m 0)).2, hxS smp K m (histBC smp cd K m k C h),
              (cS smp cd K m (histBC smp cd K m k C h)).2,
              post.flatMap Blk.log⟩ :: post := by
  intro n C
  induction C with
  | submit P => intro k h hk km lt; omega
  | ask a f ih =>
    intro k h hk km lt
    obtain ⟨post, e⟩ := ih (K a) k ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ hk km lt
    refine ⟨post, ?_⟩
    simp only [canonS, histBC, before, List.cons_append]
    rw [← e]
  | call f ih =>
    intro k h hk km lt
    by_cases hmk : m ≤ k
    · have mk : m = k := by omega
      subst mk
      refine ⟨canonS smp cd K (m + 1) (f (cS smp cd K m h).2.reply) (hnS smp cd K m h), ?_⟩
      rw [canonS_call_eq]
      simp only [histBC, if_pos le_rfl, Nat.sub_self, before_zero_call, List.nil_append]
    · obtain ⟨post, e⟩ := ih (cS smp cd K k h).2.reply (k + 1) (hnS smp cd K k h)
        (hnS_replies smp cd K k h hk) (by omega) (by omega)
      refine ⟨post, ?_⟩
      have idx : m - k = (m - (k + 1)) + 1 := by omega
      rw [idx, canonS_call_eq]
      simp only [before, histBC, if_neg hmk, List.cons_append]
      congr 1

/-- Two oracles that agree on every entry of the view before call `m` give the same history at
call `m`. -/
theorem histBC_oracle (smp : SampFam) (cd : CodeS) (K K' : Bytes → State) (m : Nat) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k → k ≤ m →
      (∀ e ∈ (before (m - k) (canonS smp cd K k C h)).flatMap Blk.log, K' e.1 = e.2) →
      histBC smp cd K' m k C h = histBC smp cd K m k C h := by
  intro n C
  induction C with
  | submit P => intro k h hk km ag; rfl
  | ask a f ih =>
    intro k h hk km ag
    simp only [canonS, before, List.flatMap_cons, Blk.log, List.mem_append,
      List.mem_singleton] at ag
    have hKa : K' a = K a := ag (a, K a) (Or.inl rfl)
    simp only [histBC, hKa]
    exact ih (K a) k ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ hk km
      (fun e he => ag e (Or.inr he))
  | call f ih =>
    intro k h hk km ag
    by_cases lt : k < m
    · have idx : m - k = (m - (k + 1)) + 1 := by omega
      rw [idx] at ag
      rw [canonS_call_eq] at ag
      simp only [before, List.flatMap_cons, Blk.log, List.mem_append] at ag
      have agP : ∀ e ∈ (eval K (smp k 0)).1, K' e.1 = e.2 := fun e he =>
        ag e (Or.inl (Or.inl he))
      have agC : ∀ e ∈ (cS smp cd K k h).1, K' e.1 = e.2 := fun e he =>
        ag e (Or.inl (Or.inr he))
      have eP : eval K' (smp k 0) = eval K (smp k 0) := eval_congr_log K K' _ agP
      have hx : hxS smp K' k h = hxS smp K k h := by unfold hxS; rw [eP]
      have eC : cS smp cd K' k h = cS smp cd K k h := by
        unfold cS at agC ⊢
        rw [hx]
        exact eval_congr_log K K' _ agC
      have hn : hnS smp cd K' k h = hnS smp cd K k h := by unfold hnS; rw [hx, eC]
      have hr := hnS_replies smp cd K k h hk
      have hmk : ¬ m ≤ k := by omega
      simp only [histBC, if_neg hmk, eC, hn]
      exact ih (cS smp cd K k h).2.reply (k + 1) _ hr (by omega)
        (fun e he => ag e (Or.inr he))
    · have hmk : m ≤ k := by omega
      simp only [histBC, if_pos hmk]

/-! ### The log of `genR3` at call `m` -/

/-- The log of `genR3`: the view before call `m`, the sampler log of call `m`, the log of the code
of call `m` (its tree stages) run on the history at the call, the later blocks and the verifier
tail. -/
theorem genR3_log_split {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) (m : Nat) (hm : m < n) :
    ∃ (post : List Blk) (Vt : List (Bytes × State)),
      (run H (genR3 D tape C dec)).1 =
        (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H C m).1 ++
        (eval H (sampleR D.P D.acc tape m 0)).1 ++
        (eval H (callCodeR3 D tape 0 Round155.fixedPublic
          (hxS (sampleR D.P D.acc tape) H m
            (histBC (sampleR D.P D.acc tape) (callCodeR3 D tape) H m 0 C
              Round168.Fixed.initial)))).1 ++
        post.flatMap Blk.log ++ Vt := by
  have gb := genS_blocks (sampleR D.P D.acc tape) (callCodeR3 D tape) H
    (fun k => sampleR_public D.P D.acc tape H k 0) C dec
  obtain ⟨hlog, _⟩ := gb
  obtain ⟨post, e⟩ := canonS_split (sampleR D.P D.acc tape) (callCodeR3 D tape) H m C 0
    Round168.Fixed.initial rfl (Nat.zero_le _) (by omega)
  refine ⟨post, verLog dec H (run H (VisitTrace.game (sampleR D.P D.acc tape) (callCodeR3 D tape)
    Round155.tape Round155.tape (CampN.toAdv 0 C) 0 [] [] 0 Round168.Fixed.initial)).2.1, ?_⟩
  unfold genR3
  rw [hlog]
  have e2 := congrArg (List.flatMap Blk.log) e
  rw [List.flatMap_append, List.flatMap_cons] at e2
  simp only [viewS, Nat.sub_zero] at e2 ⊢
  rw [e2]
  simp only [Blk.log, List.append_assoc]
  rfl

/-! ### Override of the oracle at the derivation addresses of call `m` -/

/-- The oracle `K` overridden at the `24 * 2^18` derivation addresses of call `m` by the salt
matrix `ω`. -/
def ovO (D : R3Data) (tape : RTape) (m : Nat) (K : Bytes → State) (ω : Fin 24 → Om1) :
    Bytes → State :=
  fun a => if h : ∃ ju, derivA D tape m ju = a then
    ω (Classical.choose h).1 (Classical.choose h).2 else K a

theorem ovO_at (D : R3Data) (tape : RTape) (m : Nat) (hinj : DerivInj D tape m)
    (K : Bytes → State) (ω : Fin 24 → Om1) (ju : Fin 24 × Fin 262144) :
    ovO D tape m K ω (derivA D tape m ju) = ω ju.1 ju.2 := by
  unfold ovO
  have h : ∃ ju', derivA D tape m ju' = derivA D tape m ju := ⟨ju, rfl⟩
  rw [dif_pos h]
  have := hinj (Classical.choose_spec h)
  rw [this]

theorem ovO_off (D : R3Data) (tape : RTape) (m : Nat) (K : Bytes → State) (ω : Fin 24 → Om1)
    (a : Bytes) (h : ∀ ju, derivA D tape m ju ≠ a) : ovO D tape m K ω a = K a := by
  unfold ovO
  rw [dif_neg (fun ⟨ju, hj⟩ => h ju hj)]

/-- No entry of the list has a derivation address of call `m` as its key. -/
def NoTouch (D : R3Data) (tape : RTape) (m : Nat) (L : List (Bytes × State)) : Prop :=
  ∀ e ∈ L, ∀ ju, derivA D tape m ju ≠ e.1

/-- The view and the history at call `m` of `genR3` do not change when the oracle is overridden at
the derivation addresses of call `m`, if the view contains none of them. -/
theorem viewR3_ov {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (H : Bytes → State)
    (m : Nat) (ω : Fin 24 → Om1)
    (nt : NoTouch D tape m (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H C m).1) :
    viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) (ovO D tape m H ω) C m =
      viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H C m ∧
    histBC (sampleR D.P D.acc tape) (callCodeR3 D tape) (ovO D tape m H ω) m 0 C
        Round168.Fixed.initial =
      histBC (sampleR D.P D.acc tape) (callCodeR3 D tape) H m 0 C Round168.Fixed.initial := by
  have cons := canonS_consistent (sampleR D.P D.acc tape) (callCodeR3 D tape) H m C 0
    Round168.Fixed.initial rfl (Nat.zero_le _)
  have ag : ∀ e ∈ (before (m - 0) (canonS (sampleR D.P D.acc tape) (callCodeR3 D tape) H 0 C
      Round168.Fixed.initial)).flatMap Blk.log, ovO D tape m H ω e.1 = e.2 := by
    intro e he
    have hc := cons e he
    rw [ovO_off D tape m H ω e.1 (nt e he)]
    exact hc.symm
  refine ⟨(viewS_oracle (sampleR D.P D.acc tape) (callCodeR3 D tape) H (ovO D tape m H ω) C m
    ag).symm, ?_⟩
  exact histBC_oracle (sampleR D.P D.acc tape) (callCodeR3 D tape) H (ovO D tape m H ω) m C 0
    Round168.Fixed.initial rfl (Nat.zero_le _) ag

/-! ### The view depends on the tape coordinates below `m` only -/

theorem viewR3_congr {n : Nat} (D : R3Data) (tape tape' : RTape) (H : Bytes → State)
    (C : CampN n) (m : Nat) (agree : ∀ j, j < m → tape j = tape' j) :
    viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H C m =
      viewS (sampleR D.P D.acc tape') (callCodeR3 D tape') H C m :=
  viewS_congr _ _ _ _ H C m
    (fun k lt => by rw [sampleR_congr D.P D.acc tape tape' k (agree k lt) 0])
    (fun k lt hx hr => by
      rw [callCodeR3_congr D tape tape' hx (by rw [hr]; exact agree k lt) 0
        Round155.fixedPublic])

theorem viewR3_update {n : Nat} (D : R3Data) (tape : RTape) (H : Bytes → State) (C : CampN n)
    (m : Nat) (s : CallSeeds) :
    viewS (sampleR D.P D.acc (Function.update tape m s)) (callCodeR3 D (Function.update tape m s))
        H C m =
      viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) H C m :=
  viewR3_congr D _ _ H C m (fun j lt => by
    simp only [Function.update_apply, Nat.ne_of_lt lt, ite_false])

/-! ### The cache log before the tree stages of call `m` -/

/-- The log before the first tree stage of call `m`: the view and the sampler log. -/
def cacheLogR3 {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State)
    (m : Nat) : List (Bytes × State) :=
  (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) K C m).1 ++
    (eval K (sampleR D.P D.acc tape m 0)).1

/-- One derivation address per attempt and the tail read. -/
def samplerKeysR3 (D : R3Data) (tape : RTape) (m : Nat) : List Bytes :=
  (List.range 8).map (fun k => addrR D.P m (tape m) k 0 0) ++ [[]]

/-- The key list of the cache log: the view keys and the sampler keys; it does not depend on
the answers at the derivation addresses of call `m` other than through the view. -/
def kfullR3 {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n) (K : Bytes → State)
    (m : Nat) : List Bytes :=
  (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) K C m).1.map Prod.fst ++
    samplerKeysR3 D tape m

theorem loopLog_key (P : PubData) (acc : AccFn) (m : Nat) (s : CallSeeds) (H : Bytes → State) :
    ∀ (r k : Nat) (e : Bytes × State), e ∈ loopLog P acc m s H k r →
      ∃ i, k ≤ i ∧ i ≤ k + r ∧ e.1 ∈ attemptInputs P m s i := by
  intro r
  induction r with
  | zero =>
    intro k e he
    simp only [loopLog, attemptLog, List.mem_map] at he
    obtain ⟨z, hz, rfl⟩ := he
    exact ⟨k, le_rfl, by omega, hz⟩
  | succ r ih =>
    intro k e he
    simp only [loopLog, List.mem_append] at he
    rcases he with he | he
    · simp only [attemptLog, List.mem_map] at he
      obtain ⟨z, hz, rfl⟩ := he
      exact ⟨k, le_rfl, by omega, hz⟩
    · cases hq : acc m k ((attemptInputs P m s k).map H) with
      | true => simp only [hq] at he; exact absurd he List.not_mem_nil
      | false =>
        simp only [hq] at he
        obtain ⟨i, h1, h2, h3⟩ := ih (k + 1) e he
        exact ⟨i, by omega, by omega, h3⟩

theorem attemptInputs_suffix (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (z : Bytes)
    (hz : z ∈ attemptInputs P m s k) : AspisRR.Round123.seedSuffix z = bytes (s k) := by
  simp only [attemptInputs, famInputs, List.mem_append, List.mem_ofFn] at hz
  rcases hz with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> exact addrR_suffix _ _ _ _ _ _

/-- The key suffixes of the cache log before the tree stages of call `m`, under ANY oracle `K`, are
among those of `kfullR3 .. K`. -/
theorem cacheLog_sufSub {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (K : Bytes → State) (m : Nat) :
    SufSub ((cacheLogR3 D tape C K m).map Prod.fst) (kfullR3 D tape C K m) := by
  intro x hx
  simp only [cacheLogR3, List.map_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact ⟨x, by simp only [kfullR3, List.mem_append]; exact Or.inl hx, rfl⟩
  · rw [sampleR_eval] at hx
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hx
    rcases hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, _, hi, hmem⟩ := loopLog_key D.P D.acc m (tape m) K 7 0 e he
      refine ⟨addrR D.P m (tape m) i 0 0, ?_, ?_⟩
      · simp only [kfullR3, samplerKeysR3, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr (Or.inl ⟨i, by omega, rfl⟩)
      · rw [attemptInputs_suffix D.P m (tape m) i e.1 hmem, addrR_suffix]
    · refine ⟨[], ?_, by rw [hx]⟩
      simp [kfullR3, samplerKeysR3]

theorem cacheLog_length {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (K : Bytes → State) (m : Nat) :
    (cacheLogR3 D tape C K m).length ≤
      (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) K C m).1.length + (8 * 786432 + 1) := by
  unfold cacheLogR3
  rw [List.length_append]
  have := sampleR_length_le D.P D.acc tape K m 0
  omega

theorem kfull_length {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (K : Bytes → State) (m : Nat) :
    (kfullR3 D tape C K m).length =
      (viewS (sampleR D.P D.acc tape) (callCodeR3 D tape) K C m).1.length + 9 := by
  simp only [kfullR3, samplerKeysR3, List.length_append, List.length_map, List.length_range,
    List.length_singleton]

#print axioms canonS_consistent
#print axioms histBC_replies
#print axioms canonS_split
#print axioms histBC_oracle
#print axioms genR3_log_split
#print axioms ovO_at
#print axioms viewR3_ov
#print axioms viewR3_congr
#print axioms viewR3_update
#print axioms cacheLog_sufSub
#print axioms cacheLog_length
#print axioms kfull_length

end AspisRR.RoundSalt15
end
