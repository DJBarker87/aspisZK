import compose.Experiment
import compose.Replay

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace V2.Compose
open V2.Redirect V2.Redirect2 V2.Campaign V2Model
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10
open V2.Sound.RO.Exchange V2.Sound.Geom V2.Cost2
open V2.SimSound V2.ZK

/-- Explicit advantage assumption at a specified single-target work budget. -/
def level (t : ℕ) : ℝ := min 1 ((t : ℝ) / 2^128)

namespace Experiment
variable {R I V : Type} {h m Q k : ℕ} (E : Experiment R I V h m Q k)

def missed (s : Sample R h Q) :=
  ¬ Pin3.covered (E.queries s.1 s.2.1) Q (E.trace s)

theorem missed_le : mass E.law E.missed ≤ starkTerm Q k + shaTerm Q := by
  have pos : 0 ≤ starkTerm Q k + shaTerm Q := by
    unfold starkTerm shaTerm
    positivity
  unfold V2.Campaign.mass law
  rw [PMF.map_bind]
  refine yes_bind_le _ _ _ pos fun r _ => ?_
  rw [PMF.map_bind]
  refine yes_bind_le _ _ _ pos fun x _ => ?_
  rw [PMF.map_comp]
  change mass (uniformOfFintype (Words Q)) (fun y =>
    ¬ Pin3.covered (E.queries r x) Q (byteRun (E.queries r x) Q [] y)) ≤ _
  unfold V2.Campaign.mass
  rw [yes_map_bool_eq_chance, ← prob_eq_chance]
  exact (Rat.cast_le.mpr (V2.Sound.RO.Exchange.reduction v2EquivF_comp
    (E.queries r x) v2Geometry Pin3.pack
    (V2.Sound.RO.Exchange.book v2Geometry v2Codes Pin3.reader) v2_proximity Q)).trans (rounded Q k)

end Experiment

/-- Verifier execution on the concrete CPI context `(id, accounts)` of the Pool call: the
executed-CPI form of `Invoked`, which quantifies over every program id and account slice sharing
only `(q.data, q.ret)`. `Invoked` is the forgetful image (`invoked_of_invokedAt`). -/
def InvokedAt (id : PK) (accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo)
    (q : Query) (c : Call) : Prop :=
  ∃ vec,
    AspisV2.r1_pool_adapter_w24.process_w24 id accounts q.data = .ok (.Ok vec) ∧
    Aeneas.Std.alloc.vec.Vec.deref vec = q.ret ∧ VerifiedAt c id accounts q.data vec

theorem invoked_of_invokedAt {id : PK} {accounts : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo}
    {q : Query} {c : Call} (h : InvokedAt id accounts q c) : Invoked q c := by
  obtain ⟨vec, hrun, hret, hver⟩ := h
  exact ⟨id, accounts, vec, hrun, hret, hver⟩

/-- The CPI context of each settled spend. -/
abbrev CpiAt (R : Type) (h Q : ℕ) :=
  Sample R h Q → Query → PK × Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo

namespace Experiment
variable {R I V : Type} {h m Q k : ℕ} (E : Experiment R I V h m Q k)

/-- UNIFY10 restatement. `replay` was `∀ s q ∈ spends, ∀ c, Invoked q c → c.actual → ...`, which
quantifies over every program id and account slice with the same request and return vector and so
forced `TwoSliceAgreement` (the return vector omits the live tree and the proof bytes). It is now
stated for the verifier call of the executed CPI context only: some `cpi` assigns each settled
spend its executed context, a call executed there exists, and every call executed there is related
to the client submission and the recorded hash responses. `Runtime.ofReplayAll` shows that the old
premise implies the new one. -/
structure Runtime : Prop where
  sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl
  alloc : V2.Refine.Rev.VerifierAllocations
  history : ∀ s, HistoryW24 E.pool.pid E.pool.sys E.pool.vault E.pool.cb E.pool.cl
    (E.run s).initial (E.run s).final (E.run s).events
  /-- Relate the physical invocation on the executed CPI context to the client submission and the
  recorded hash responses. No model acceptance or extraction is assumed. -/
  replay : ∃ cpi : CpiAt R h Q,
    (∀ s q, q ∈ E.spends s → ∃ c, InvokedAt (cpi s q).1 (cpi s q).2 q c ∧ c.actual) ∧
    ∀ s q, q ∈ E.spends s → ∀ c, InvokedAt (cpi s q).1 (cpi s q).2 q c → c.actual →
      ∃ i, E.matchesCall s c i ∧ c.logged (E.trace s)

/-- The previous `Runtime` premise (replay for every `Invoked` call) gives the executed-CPI one. -/
theorem Runtime.ofReplayAll
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (alloc : V2.Refine.Rev.VerifierAllocations)
    (history : ∀ s, HistoryW24 E.pool.pid E.pool.sys E.pool.vault E.pool.cb E.pool.cl
      (E.run s).initial (E.run s).final (E.run s).events)
    (replay : ∀ s q, q ∈ E.spends s → ∀ c, Invoked q c → c.actual →
      ∃ i, E.matchesCall s c i ∧ c.logged (E.trace s)) : E.Runtime := by
  have hex : ∀ s q, q ∈ E.spends s → ∃ id accounts c, InvokedAt id accounts q c ∧ c.actual := by
    intro s q hq
    obtain ⟨c, ⟨id, accounts, vec, hrun, hret, hver⟩, hact⟩ :=
      invoked_of_accepted ((funds_pin5_w24 sdk (history s)).authorisation q hq)
    exact ⟨id, accounts, c, ⟨vec, hrun, hret, hver⟩, hact⟩
  let emptySlice : Aeneas.Std.Slice AspisV2.solana_account_info.AccountInfo :=
    Aeneas.Std.Slice.from [] (by simp)
  let cpi : CpiAt R h Q := fun s q =>
    if hq : q ∈ E.spends s then
      (Classical.choose (hex s q hq), Classical.choose (Classical.choose_spec (hex s q hq)))
    else (E.pool.pid, emptySlice)
  refine ⟨sdk, alloc, history, cpi, fun s q hq => ?_, fun s q hq c hc hact => ?_⟩
  · dsimp only [cpi]
    rw [dite_eq_left hq]
    obtain ⟨c, hc⟩ := Classical.choose_spec (Classical.choose_spec (hex s q hq))
    exact ⟨c, hc⟩
  · exact replay s q hq c (invoked_of_invokedAt hc) hact

theorem authorised_of_spend (rt : E.Runtime) (s : Sample R h Q) (q : Query)
    (mem : q ∈ E.spends s) : ∃ i, E.authorised s q i := by
  have ok := (funds_pin5_w24 rt.sdk (rt.history s)).authorisation q mem
  obtain ⟨cpi, hexec, hreplay⟩ := rt.replay
  obtain ⟨c, hinv, actual⟩ := hexec s q mem
  obtain ⟨i,mt,logged⟩ := hreplay s q mem c hinv actual
  exact ⟨i,mem,ok,c,invoked_of_invokedAt hinv,actual,mt,Call.recorded_of_actual actual logged⟩

theorem extract_of_authorised (vf : VerifierRefinesModel5) (rt : E.Runtime)
    {s : Sample R h Q} {q : Query} {i : Fin k}
    (auth : E.authorised s q i) (ok : ¬ E.missed s) :
    ∃ w, E.extracted s i w := by
  obtain ⟨_,_,c,_,_,⟨caller,bytes,valid⟩,accepted⟩ := auth
  have clean := Classical.not_not.mp ok
  have model := (vf (b := c.proof) (s := ()) rt.alloc caller (hygiene clean)).mp accepted
  rw [bytes] at model
  exact recover clean valid model

theorem sound (vf : VerifierRefinesModel5) (rt : E.Runtime) :
    mass E.law E.starkFailure ≤ starkTerm Q k + shaTerm Q := by
  refine le_trans (yes_pure_decide_le E.law E.starkFailure E.missed ?_) E.missed_le
  rintro s ⟨q,mem,fail⟩ clean
  obtain ⟨i,a⟩ := E.authorised_of_spend rt s q mem
  obtain ⟨w,g⟩ := E.extract_of_authorised vf rt a (fun bad => bad clean)
  exact fail ⟨i,w,a,g⟩

abbrev Program (R : Type) (Q k : ℕ) := R → Words Q → Extract10.Code k

def candidate (key salt : Program R Q k) (s : Sample R h Q) (i : Fin k) : Input20 :=
  let read := fun (c : Program R Q k) =>
    Extract10.read (c s.1 s.2.2) (Extract10.family ∘ s.2.1) i
  fun j => if hj : j.val < 10 then read key ⟨j.val,hj⟩ else read salt ⟨j.val-10,by omega⟩

theorem candidate_key (key salt : Program R Q k) (s : Sample R h Q) (i : Fin k) :
    keyPart (candidate key salt s i) =
      Extract10.read (key s.1 s.2.2) (Extract10.family ∘ s.2.1) i := by
  funext j
  simp [keyPart,candidate,j.isLt]

def collision (key salt : Program R Q k) (s : Sample R h Q) :=
  ∃ i, NullifierPair.valid ⟨candidate key salt s i,V2.Redirect2.input E.schedule s.2.1 E.target⟩

def billed (key salt : Program R Q k) (t : ℕ) :=
  ∀ r y, Extract10.bill (key r y).body + Extract10.bill (salt r y).body ≤ t

/-- The two programs output the opening of a fresh submission. They are
fixed before drawing the wallet keys and have a combined work allowance. -/
structure Reduction (t : ℕ) where
  code : Program R Q k
  salt : Program R Q k
  cost : billed code salt t
  reads : ∀ s q i w, E.authorised s q i → E.extracted s i w →
    Live.fresh (E.plan s.2.1).family (projectView (E.out s)) (E.offer s i) →
    candidate code salt s i = opening w

/-- For redirect resistance only the serial must agree, and only on a
covered fresh match. The separate extraction conclusion still uses runBatch. -/
structure SerialReduction (t : ℕ) where
  code : Program R Q k
  salt : Program R Q k
  cost : billed code salt t
  serialEq : ∀ s q i w, E.authorised s q i → E.extracted s i w →
    Live.fresh (E.plan s.2.1).family (projectView (E.out s)) (E.offer s i) →
    (E.offer s i).pay.nullifier = (publish E.schedule s.2.1).serial E.target →
    nf (candidate code salt s i) = (E.offer s i).pay.nullifier

def ofOpening {t : ℕ} (A : E.Reduction t) : E.SerialReduction t where
  code := A.code
  salt := A.salt
  cost := A.cost
  serialEq := by
    intro s q i w auth ext fresh _
    rw [A.reads s q i w auth ext fresh]
    obtain ⟨_,_,_,_,_,air,_⟩ := ext
    exact openedD1 air.1

def hit (t : ℕ) (A : E.SerialReduction t) (s : Sample R h Q) :=
  Extract10.hit (A.code s.1 s.2.2) s.2.1 (E.schedule.idx E.target)

/-- AUDITFIX F2. The nullifier-collision game: the wallet keys `x` and the oracle table `y` are
sampled uniformly and independently of the programs; for every pair of programs `key`, `salt`
(functions of `y` only) whose billed work is at most `t` on every table, the probability that one
of the `k` candidate openings `candidateAt key salt x y i` collides, under `NullifierPair.valid`,
with the target input of the schedule is at most `level (t + overhead h k)`. The statement mentions
only the schedule and the target; it does not mention `E.law`, `E.coins`, the client, the
pool execution or any other part of the experiment. The work meter is `Extract10.bill`
(the same billing as the games `Extract10.Pre` and `Extract10.PRF`). The previous field bounded
`mass E.law (E.collision key salt)` directly, i.e. the experiment's own law; it is recovered as
`Experiment.collision_le`. -/
def candidateAt (key salt : Words Q → Extract10.Code k) (x : Keys h) (y : Words Q) (i : Fin k) :
    Input20 :=
  let read := fun (c : Words Q → Extract10.Code k) =>
    Extract10.read (c y) (Extract10.family ∘ x) i
  fun j => if hj : j.val < 10 then read key ⟨j.val,hj⟩ else read salt ⟨j.val-10,by omega⟩

def gameLaw (h Q : ℕ) : PMF (Keys h × Words Q) :=
  (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
    (V2.ZK.uniformOfFintype (Words Q)).map fun y => (x, y)

def collisionAt {m : ℕ} (sched : Schedule h m) (target : Fin m)
    (key salt : Words Q → Extract10.Code k) (p : Keys h × Words Q) : Prop :=
  ∃ i, NullifierPair.valid ⟨candidateAt key salt p.1 p.2 i, V2.Redirect2.input sched p.1 target⟩

def NullifierGameD1 {m : ℕ} (sched : Schedule h m) (target : Fin m) (Q k t : ℕ) : Prop :=
  ∀ key salt : Words Q → Extract10.Code k,
    (∀ y, Extract10.bill (key y).body + Extract10.bill (salt y).body ≤ t) →
    mass (gameLaw h Q) (collisionAt sched target key salt) ≤ level (t + Extract10.overhead h k)

/-- The old per-experiment bound is a consequence of the game: average the game over the coins
of the experiment (the programs may depend on them). -/
theorem collision_le {t : ℕ} (G : NullifierGameD1 E.schedule E.target Q k t)
    (key salt : Program R Q k) (hb : billed key salt t) :
    mass E.law (E.collision key salt) ≤ level (t + Extract10.overhead h k) := by
  have pos : 0 ≤ level (t + Extract10.overhead h k) := by unfold level; positivity
  unfold V2.Campaign.mass law
  rw [PMF.map_bind]
  refine yes_bind_le _ _ _ pos fun r _ => ?_
  have g := G (key r) (salt r) (hb r)
  unfold V2.Campaign.mass at g
  have e : ((V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
      (V2.ZK.uniformOfFintype (Words Q)).map fun y => (r, x, y)).map
        (fun s => decide (E.collision key salt s)) =
      (gameLaw h Q).map (fun p => decide (collisionAt E.schedule E.target (key r) (salt r) p)) := by
    unfold gameLaw
    simp only [PMF.map_bind, PMF.map_comp]
    rfl
  rw [e]
  exact g

structure CryptoAssumptionsD1 (t : ℕ) : Prop where
  pre : Extract10.Pre owner (t + Extract10.overhead h k) (level (t + Extract10.overhead h k))
  prf : Extract10.PRF Extract10.family (t + Extract10.overhead h k) (level (t + Extract10.overhead h k))
  nullifier : NullifierGameD1 E.schedule E.target Q k t

structure GamesFor {t : ℕ} (A : E.SerialReduction t) : Prop where
  pre : Extract10.Pre owner (t + Extract10.overhead h k) (level (t + Extract10.overhead h k))
  prf : Extract10.PRF Extract10.family (t + Extract10.overhead h k) (level (t + Extract10.overhead h k))
  nullifier : NullifierGameD1 E.schedule E.target Q k t

theorem hit_le {t : ℕ} (A : E.SerialReduction t) (C : E.GamesFor A) :
    mass E.law (E.hit t A) ≤ 2 * level (t + Extract10.overhead h k) := by
  have pos : 0 ≤ 2 * level (t + Extract10.overhead h k) := by unfold level; positivity
  unfold V2.Campaign.mass law
  rw [PMF.map_bind]
  refine yes_bind_le _ _ _ pos fun r _ => ?_
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  change yes ((uniformOfFintype (Keys h)).bind (fun x =>
    (uniformOfFintype (Words Q)).bind fun y => PMF.pure (decide (E.hit t A (r,x,y))))) ≤ _
  rw [PMF.bind_comm]
  refine yes_bind_le _ _ _ pos fun y _ => ?_
  change mass (uniformOfFintype (Keys h))
    (fun x => Extract10.hit (A.code r y) x (E.schedule.idx E.target)) ≤ _
  unfold V2.Campaign.mass
  rw [yes_map_bool_eq_chance]
  have bound := Extract10.perSlot C.pre C.prf (A.code r y) ((Nat.le_add_right _ _).trans (A.cost r y)) (E.schedule.idx E.target)
  rw [two_mul]
  unfold V2.ZK.Honest.chance V2.ZK.avg
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]
  rw [mul_comm, ← div_eq_mul_inv]
  exact bound

theorem redirect_serial_le (vf : VerifierRefinesModel5) (rt : E.Runtime)
    {t : ℕ} (A : E.SerialReduction t) (C : E.GamesFor A) :
    mass E.law E.redirect ≤ starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k) := by
  have sub : ∀ s, E.redirect s → E.missed s ∨ E.collision A.code A.salt s ∨ E.hit t A s := by
    rintro s ⟨q,i,auth,fresh,serial⟩
    by_cases miss : E.missed s
    · exact .inl miss
    obtain ⟨w,ext⟩ := E.extract_of_authorised vf rt auth miss
    by_cases eq : candidate A.code A.salt s i = V2.Redirect2.input E.schedule s.2.1 E.target
    · refine .inr (.inr ⟨i,?_⟩)
      rw [← candidate_key A.code A.salt s i,eq,keyPart_input]
    exact .inr (.inl ⟨i,eq,(A.serialEq s q i w auth ext fresh serial).trans serial⟩)
  have union := splitMass E.law E.redirect E.missed (fun s => E.collision A.code A.salt s ∨ E.hit t A s) sub
  have rest := splitMass E.law (fun s => E.collision A.code A.salt s ∨ E.hit t A s) (E.collision A.code A.salt) (E.hit t A) (fun _ h => h)
  linarith only [union, rest, E.missed_le, E.collision_le C.nullifier A.code A.salt A.cost, E.hit_le A C]

theorem redirect_le (vf : VerifierRefinesModel5) (rt : E.Runtime)
    {t : ℕ} (A : E.Reduction t) (C : E.CryptoAssumptionsD1 t) :
    mass E.law E.redirect ≤ starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k) :=
  E.redirect_serial_le vf rt (E.ofOpening A) ⟨C.pre,C.prf,C.nullifier⟩

#print axioms redirect_serial_le
#print axioms missed_le
#print axioms sound
#print axioms redirect_le
end Experiment
end V2.Compose
