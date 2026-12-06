import AspisRRRealCoupling
import AspisRRKSC5Final

/-! The bridge from the interface's call-free soundness premise
(`CallFreeExtractionBound`, AspisRRRealCoupling.lean) to the campaign soundness
theorems of the model verifier (AspisRRKSC5Final.lean), SIMPLE form: every ownReads
read of a call-free program (caller, sim and iv segments alike) is charged as an
ordinary adversary read. Record: RR-REAL-KSBRIDGE-RECORD.md.

Instance: `Q := Bytes`, `A := State`, `Publication := Input` (statement, proof,
stored bytes), `verify := verifyI D` (the 40-row model verifier
`HitMass.verifier D (decision separatedNode)` as an interface program),
`stmt := Input.statement`, `Rel := RelS` (the spend relation on the parsed
public), extractor `extF D c` (the lane's node-C extractor on the table, with
the extractor coins `c` made explicit).

What is proved, and what is not:
* Step 1 (adversary map `advOf`): pointwise, for every oracle and every coin
  vector, an accepted failed submission of `P.run` is an accepted failed run of
  the lane campaign of `advOf pad P`, and `advReads` is at most the
  caller+sim+iv count (`bridge_step`, `reads_le`).
* Step 2 (event): the lane extractor takes coins; the bridge is stated for the
  coin AVERAGE of the oracle mass (`AvgCallFreeExtractionBoundOn`).
  `returned_valid` is used in the direction "a returned witness is valid", so
  `CFail` implies `extract = none` (`cfail_failList`).
* Step 3 (measure): the lane probability is lazy sampling over `Bytes → State`.
  The bridge needs, for the program at hand, that `olaw` realises it
  (`RealizesLazyFor`). The version for ALL programs, `OracleLawRealizesLazy`, is
  UNSATISFIABLE for every finite-weights law (`not_oracleLawRealizesLazy`), so
  the interface premise as stated (one `olaw`, every program) cannot be
  discharged this way; the guarded form is proved (`avgBound_instance`).
No existing file is edited. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RealKSBridge
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.MemoizedProgramLaw (eval lazyMean)
open AspisV8R19.OracleResampling (mean mean_congr mean_comm mean_const)
open AspisV8R19.CausalFirstHitUnionBound (indicator)

abbrev LProgram := AspisV8R19.MemoizedProgramLaw.Program
abbrev LView := AspisV8R19.MemoizedProgramLaw.View
abbrev Coins := AspisR1.GSConcreteByteDecoderBank.RawCoins
abbrev Decoder := AspisR1.LiteralByteProtocol.Decoder
abbrev dsep : AspisR1.OraclePortStoredExperimentC4.Decision :=
  AspisRR.RoundKS14.decision AspisRR.RoundKS14.separatedNode

/-! ## 0. Mean lemmas (finite uniform averages) -/
section Mean

theorem mean_add2 {X : Type} [Fintype X] (f g : X → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean; rw [Finset.sum_add_distrib, add_div]

theorem mean_mono2 {X : Type} [Fintype X] {f g : X → ℚ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem mean_const_mul {X : Type} [Fintype X] (a : ℚ) (f : X → ℚ) :
    mean (fun x => a * f x) = a * mean f := by
  unfold mean; rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_wsum {X T : Type} [Fintype X] (g : X → T → ℚ) : ∀ l : List (T × ℚ),
    mean (fun x => (l.map fun z => z.2 * g x z.1).sum) = (l.map fun z => z.2 * mean (fun x => g x z.1)).sum
  | [] => by unfold mean; simp
  | z :: l => by
    simp only [List.map_cons, List.sum_cons]
    rw [mean_add2, mean_const_mul, mean_wsum g l]

/-- Lazy sampling commutes with an average over an independent finite coin set. -/
theorem lazyMean_mean {I A O X : Type} [DecidableEq I] [Fintype A] [Fintype X]
    (p : AspisV8R19.MemoizedProgramLaw.Program I A O) (t : AspisV8PairedCommitment.Table I A)
    (f : X → AspisV8R19.MemoizedProgramLaw.View I A O → ℚ) :
    lazyMean p t (fun v => mean (fun x => f x v)) = mean (fun x => lazyMean p t (f x)) := by
  induction p generalizing t f with
  | done o => rfl
  | ask i next ih =>
    cases ht : t i with
    | some a =>
      simp only [lazyMean, ht]
      exact ih a t (fun x r => f x ((i, a) :: r.1, r.2))
    | none =>
      simp only [lazyMean, ht]
      rw [mean_congr (fun a => ih a (AspisV8PairedCommitment.put t i a) (fun x r => f x ((i, a) :: r.1, r.2)))]
      exact mean_comm _

end Mean

/-! ## 1. The instance: verifier, relation, extractor -/
section Instance

/-- A lane program as an interface program (same tree). -/
def toHC {O : Type} : LProgram Bytes State O → HonestCall.Program Bytes State O
  | .done o => .done o
  | .ask q next => .ask q (fun a => toHC (next a))

theorem progRun_toHC {O : Type} (H : Bytes → State) (p : LProgram Bytes State O) :
    progRun H (toHC p) = ((eval H p).2, (eval H p).1) := by
  induction p with
  | done o => rfl
  | ask q next ih => simp only [toHC, progRun, eval, ih]

/-- The interface verifier: the model's 40-row verifier with the node-C decision. -/
def verifyI (D : Decoder) (i : Input) : HonestCall.Program Bytes State Bool :=
  toHC (AspisR33.HitMass.verifier D dsep i)

/-- The spend relation on the parsed public statement. -/
def RelS (x : AspisR1.RawCutProverCompiler.Public) (w : AspisR1.SpendRelation.Wspend) : Prop :=
  ∃ dec, AspisR1.SemanticPublicWire.parsePublic x.pubBytes = some dec ∧ AspisR1.SpendRelation.Rspend dec w

/-- The lane extractor on a table, for a coin vector `c`: the node-C words are
recovered from the table and the submitted statement/proof, with verdict `true`
(the failure event only concerns accepted submissions). -/
def extF (D : Decoder) (c : Coins) :
    Extractor (Witness := AspisR1.SpendRelation.Wspend) (Publication := Input) (Q := Bytes) (A := State) :=
  fun T pub => AspisRR.RoundKS83.extractWords pub.statement
    (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (T, ((pub.statement, pub.proof), true))) c

/-- `returned_valid`: a returned witness is valid. -/
theorem extF_valid (D : Decoder) (c : Coins) (T : List (Bytes × State)) (pub : Input)
    (w : AspisR1.SpendRelation.Wspend) (h : extF D c T pub = some w) : RelS pub.statement w := by
  unfold extF AspisRR.RoundKS83.extractWords at h
  cases hp : AspisR1.SemanticPublicWire.parsePublic pub.statement.pubBytes with
  | none => rw [hp, Option.bind_none] at h; exact absurd h (by simp)
  | some dec =>
    rw [hp, Option.bind_some] at h
    exact ⟨dec, hp, AspisR1.GSByteJointSpendExtractor.returned_valid dec _ _ c w h⟩

end Instance

/-! ## 2. The adversary map -/
section AdvMap

/-- First recorded answer for `q` in a log. -/
def lookupLog (L : List (Bytes × State)) (q : Bytes) : State :=
  match L.find? (fun z => decide (z.1 = q)) with
  | some z => z.2
  | none => fun _ => 0

theorem lookupLog_graph (H : Bytes → State) (L : List (Bytes × State)) (hg : ∀ z ∈ L, z.2 = H z.1)
    (z : Bytes × State) (hz : z ∈ L) : lookupLog L z.1 = z.2 := by
  unfold lookupLog
  cases hf : L.find? (fun w => decide (w.1 = z.1)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf z hz
    simp at this
  | some w =>
    have hw1 : w.1 = z.1 := by simpa using List.find?_some hf
    have hw2 : w ∈ L := List.mem_of_find?_eq_some hf
    show w.2 = z.2
    rw [hg w hw2, hg z hz, hw1]

/-- Replay a call-free program along the recorded verdicts, answering its reads
from `look`; stops at the start of the segment after the last verdict. -/
def replay (look : Bytes → State) : CProg Input Bytes State → List Bool → CProg Input Bytes State
  | P, [] => P
  | .stop, _ :: _ => .stop
  | .ask _ q next, v :: vs => replay look (next (look q)) (v :: vs)
  | .submit _ next, v :: vs => replay look (next v) vs

/-- The live segment: the program's reads up to its next submission. -/
def liveSeg (pad : Input) : CProg Input Bytes State → LProgram Bytes State Input
  | .stop => .done pad
  | .ask _ q next => .ask q (fun a => liveSeg pad (next a))
  | .submit pub _ => .done pub

/-- THE ADVERSARY MAP. The lane adversary of a call-free program: from the log and
the verdicts so far, replay the program (answers from the log), then run its
next segment live. After the program stops it submits `pad` with no reads. -/
def advOf (pad : Input) (P : CProg Input Bytes State) : AspisRR.RoundKS2.Adv :=
  fun L h => liveSeg pad (replay (lookupLog L) P (h.map Prod.snd))

/-- The segment of a program on oracle `H`: its marked reads and what ends it. -/
def segWalk (H : Bytes → State) : CProg Input Bytes State →
    List (CASeg × Bytes × State) × Option (Input × (Bool → CProg Input Bytes State))
  | .stop => ([], none)
  | .ask g q next => ((g, q, H q) :: (segWalk H (next (H q))).1, (segWalk H (next (H q))).2)
  | .submit pub next => ([], some (pub, next))

def rpair (x : CASeg × Bytes × State) : Bytes × State := (x.2.1, x.2.2)
def rentry (x : CASeg × Bytes × State) : CEntry Input Bytes State := .read x.1.toSeg x.2.1 x.2.2

def outOf (pad : Input) : Option (Input × (Bool → CProg Input Bytes State)) → Input
  | none => pad
  | some x => x.1

def contOf (v : Bool) : Option (Input × (Bool → CProg Input Bytes State)) → CProg Input Bytes State
  | none => .stop
  | some x => x.2 v

def tailOf (verify : Input → HonestCall.Program Bytes State Bool) (H : Bytes → State) :
    Option (Input × (Bool → CProg Input Bytes State)) → List (CEntry Input Bytes State)
  | none => []
  | some x => CProg.run verify H (.submit x.1 x.2)

theorem resume_nil (look : Bytes → State) (P : CProg Input Bytes State) : replay look P [] = P := by
  cases P <;> rfl

theorem resume_append (look : Bytes → State) (v : Bool) : ∀ (P : CProg Input Bytes State) (vs : List Bool),
    replay look P (vs ++ [v]) = replay look (replay look P vs) [v] := by
  intro P
  induction P with
  | stop => intro vs; cases vs <;> rfl
  | ask g q next ih =>
    intro vs
    cases vs with
    | nil => rfl
    | cons w ws => exact ih (look q) (w :: ws)
  | submit pub next ih =>
    intro vs
    cases vs with
    | nil => rfl
    | cons w ws => exact ih w ws

theorem eval_seg (pad : Input) (H : Bytes → State) (P : CProg Input Bytes State) :
    eval H (liveSeg pad P) = ((segWalk H P).1.map rpair, outOf pad (segWalk H P).2) := by
  induction P with
  | stop => rfl
  | ask g q next ih => simp only [liveSeg, segWalk, eval, List.map_cons, ih, rpair]
  | submit pub next => rfl

theorem run_walk (verify : Input → HonestCall.Program Bytes State Bool) (H : Bytes → State)
    (P : CProg Input Bytes State) :
    P.run verify H = (segWalk H P).1.map rentry ++ tailOf verify H (segWalk H P).2 := by
  induction P with
  | stop => rfl
  | ask g q next ih => simp only [CProg.run, segWalk, List.map_cons, List.cons_append, ih, rentry]
  | submit pub next => rfl

theorem resume_walk (H look : Bytes → State) (v : Bool) (P : CProg Input Bytes State) :
    (∀ x ∈ (segWalk H P).1, look x.2.1 = x.2.2) → replay look P [v] = contOf v (segWalk H P).2 := by
  induction P with
  | stop => intro _; rfl
  | ask g q next ih =>
    intro hl
    have hq : look q = H q := hl (g, q, H q) (by simp [segWalk])
    show replay look (next (look q)) [v] = contOf v (segWalk H (next (H q))).2
    rw [hq]
    exact ih (H q) (fun x hx => hl x (by simp only [segWalk]; exact List.mem_cons.mpr (Or.inr hx)))
  | submit pub next => intro _; exact resume_nil look (next v)

theorem walk_graph (H : Bytes → State) (P : CProg Input Bytes State) :
    ∀ x ∈ (segWalk H P).1, x.2.2 = H x.2.1 := by
  induction P with
  | stop => intro x hx; simp [segWalk] at hx
  | ask g q next ih =>
    intro x hx
    simp only [segWalk, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact ih (H q) x hx
  | submit pub next => intro x hx; simp [segWalk] at hx

theorem eval_graph {O : Type} (H : Bytes → State) (p : LProgram Bytes State O) :
    ∀ z ∈ (eval H p).1, z.2 = H z.1 := by
  induction p with
  | done o => intro z hz; simp [eval] at hz
  | ask q next ih =>
    intro z hz
    simp only [eval, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · exact ih (H q) z hz

theorem run_submit (D : Decoder) (H : Bytes → State) (pub : Input) (next : Bool → CProg Input Bytes State) :
    CProg.run (verifyI D) H (.submit pub next) =
      (eval H (AspisR33.HitMass.verifier D dsep pub)).1.map (fun z => CEntry.read .verifier z.1 z.2) ++
        (.submitted pub (eval H (AspisR33.HitMass.verifier D dsep pub)).2 ::
          CProg.run (verifyI D) H (next (eval H (AspisR33.HitMass.verifier D dsep pub)).2)) := by
  simp only [CProg.run, verifyI, progRun_toHC]

theorem camp_runs_succ (D : Decoder) (d : AspisR1.OraclePortStoredExperimentC4.Decision)
    (A : AspisRR.RoundKS2.Adv) (H : Bytes → State) (n : Nat)
    (L : List (Bytes × State)) (h : List (Input × Bool)) :
    (eval H (AspisRR.RoundKS2.camp D d A (n+1) L h)).2 =
      (L ++ (eval H (AspisR33.HitMass.original D d (A L h))).1, (eval H (AspisR33.HitMass.original D d (A L h))).2) ::
      (eval H (AspisRR.RoundKS2.camp D d A n (L ++ (eval H (AspisR33.HitMass.original D d (A L h))).1)
        (h ++ [(eval H (AspisR33.HitMass.original D d (A L h))).2]))).2 := by
  simp only [AspisRR.RoundKS2.camp, AspisV8R19.OracleProgramOps.eval_bind,
    AspisR1.OracleProgramRecording.eval_record, eval, List.append_nil] <;> rfl

theorem advReads_succ (D : Decoder) (d : AspisR1.OraclePortStoredExperimentC4.Decision)
    (A : AspisRR.RoundKS2.Adv) (H : Bytes → State) (n : Nat)
    (L : List (Bytes × State)) (h : List (Input × Bool)) :
    AspisRR.RoundKS4.advReads D d A H (n+1) L h = (eval H (A L h)).1.length +
      AspisRR.RoundKS4.advReads D d A H n (L ++ (eval H (AspisR33.HitMass.original D d (A L h))).1)
        (h ++ [(eval H (AspisR33.HitMass.original D d (A L h))).2]) := rfl

/-- Own reads: caller + sim + iv. -/
def ownReads (R : List (CEntry Input Bytes State)) : Nat :=
  segCount .caller R + segCount .sim R + segCount .iv R

theorem own_append (R1 R2 : List (CEntry Input Bytes State)) : ownReads (R1 ++ R2) = ownReads R1 + ownReads R2 := by
  unfold ownReads; simp only [segCount_append]; omega

theorem own_walk (W : List (CASeg × Bytes × State)) : ownReads (W.map rentry) = W.length := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    rcases x with ⟨g, q, a⟩
    unfold ownReads at ih ⊢
    cases g <;> (simp [rentry, CASeg.toSeg, segCount]; try omega)

theorem own_ver (V : List (Bytes × State)) :
    ownReads (V.map (fun z => (CEntry.read .verifier z.1 z.2 : CEntry Input Bytes State))) = 0 := by
  unfold ownReads
  rw [segCount_map_ver_ne (g := .caller) (by decide), segCount_map_ver_ne (g := .sim) (by decide),
    segCount_map_ver_ne (g := .iv) (by decide)]

theorem own_sub (pub : Input) (v : Bool) (R : List (CEntry Input Bytes State)) :
    ownReads (.submitted pub v :: R) = ownReads R := rfl

theorem subCount_walk (W : List (CASeg × Bytes × State)) : subCount (W.map rentry) = 0 := by
  induction W with
  | nil => rfl
  | cons x W ih => simpa [rentry, subCount] using ih

/-! The failure event along a run, with the table accumulated so far. -/
def failList (D : Decoder) (c : Coins) : List (Bytes × State) → List (CEntry Input Bytes State) → Prop
  | _, [] => False
  | acc, .read _ q a :: R => failList D c (acc ++ [(q, a)]) R
  | acc, .submitted pub v :: R => (v = true ∧ extF D c acc pub = none) ∨ failList D c acc R

theorem failList_sub (D : Decoder) (c : Coins) (R : List (CEntry Input Bytes State)) :
    ∀ acc, failList D c acc R → 0 < subCount R := by
  induction R with
  | nil => intro acc h; exact (h : False).elim
  | cons x R ih =>
    intro acc h
    cases x with
    | read g q a => exact ih (acc ++ [(q, a)]) h
    | submitted pub v => show 0 < 1 + subCount R; omega

theorem failList_walk (D : Decoder) (c : Coins) (R : List (CEntry Input Bytes State)) :
    ∀ (W : List (CASeg × Bytes × State)) (acc : List (Bytes × State)),
      failList D c acc (W.map rentry ++ R) ↔ failList D c (acc ++ W.map rpair) R := by
  intro W
  induction W with
  | nil => intro acc; simp
  | cons x W ih =>
    intro acc
    rcases x with ⟨g, q, a⟩
    show failList D c (acc ++ [(q, a)]) (W.map rentry ++ R) ↔ _
    rw [ih]
    simp [rpair, List.append_assoc]

theorem failList_ver (D : Decoder) (c : Coins) (R : List (CEntry Input Bytes State)) :
    ∀ (V : List (Bytes × State)) (acc : List (Bytes × State)),
      failList D c acc (V.map (fun z => (CEntry.read .verifier z.1 z.2 : CEntry Input Bytes State)) ++ R) ↔
        failList D c (acc ++ V) R := by
  intro V
  induction V with
  | nil => intro acc; simp
  | cons z V ih =>
    intro acc
    show failList D c (acc ++ [(z.1, z.2)]) (V.map _ ++ R) ↔ _
    rw [ih]
    simp [List.append_assoc]

theorem failList_of_get (D : Decoder) (c : Coins) : ∀ (R : List (CEntry Input Bytes State))
    (acc : List (Bytes × State)) (pos : Nat) (pub : Input),
    R[pos]? = some (.submitted pub true) → extF D c (acc ++ ctable (R.take (pos+1))) pub = none →
      failList D c acc R := by
  intro R
  induction R with
  | nil => intro acc pos pub h; simp at h
  | cons x R ih =>
    intro acc pos pub hget hext
    cases x with
    | read g q a =>
      cases pos with
      | zero => simp at hget
      | succ p =>
        show failList D c (acc ++ [(q, a)]) R
        refine ih (acc ++ [(q, a)]) p pub (by simpa using hget) ?_
        simpa [ctable_cons_read, List.append_assoc] using hext
    | submitted pub' v =>
      cases pos with
      | zero =>
        simp at hget
        obtain ⟨rfl, rfl⟩ := hget
        exact Or.inl ⟨rfl, by simpa [ctable] using hext⟩
      | succ p =>
        exact Or.inr (ih acc p pub (by simpa using hget) (by simpa [ctable_cons_sub] using hext))

/-- STEP 2 (b): `CFail` (no returned witness valid for `RelS`) implies the lane's
`extract = none` event, by `returned_valid`. -/
theorem cfail_failList (D : Decoder) (c : Coins) (R : List (CEntry Input Bytes State))
    (hC : CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) R) :
    failList D c [] R := by
  obtain ⟨pos, pub, hget, hno⟩ := hC
  refine failList_of_get D c R [] pos pub hget ?_
  rw [List.nil_append]
  cases h : extF D c (ctable (R.take (pos+1))) pub with
  | none => rfl
  | some w => exact (hno ⟨w, h, extF_valid D c _ pub w h⟩).elim

theorem nodeFails_of (D : Decoder) (c : Coins) (T : List (Bytes × State)) (pub : Input) (v : Bool)
    (hv : v = true) (hx : extF D c T pub = none) : AspisRR.RoundKSC2.nodeFails D (T, (pub, v)) c := by
  subst hv
  unfold AspisRR.RoundKSC2.nodeFails
  exact ⟨rfl, hx⟩

/-- STEP 1, the induction over the campaign's submissions. Invariant: the
program's current residual `Pc` is what replaying from the root along the
verdicts gives, for every answer function agreeing with the log; the log is a
graph of `H`. Conclusions: the lane's adversary reads are at most the residual's
ownReads reads; and every accepted failed submission of the residual run (table
accumulated from `L`) is an accepted failed run of the lane campaign. -/
theorem bridge_step (D : Decoder) (pad : Input) (P0 : CProg Input Bytes State) (H : Bytes → State) :
    ∀ (n : Nat) (Pc : CProg Input Bytes State) (L : List (Bytes × State)) (h : List (Input × Bool)),
    (∀ look : Bytes → State, (∀ z ∈ L, look z.1 = z.2) → replay look P0 (h.map Prod.snd) = Pc) →
    (∀ z ∈ L, z.2 = H z.1) →
    AspisRR.RoundKS4.advReads D dsep (advOf pad P0) H n L h ≤ ownReads (Pc.run (verifyI D) H) ∧
    ∀ c : Coins, subCount (Pc.run (verifyI D) H) ≤ n → failList D c L (Pc.run (verifyI D) H) →
      ∃ r ∈ (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad P0) n L h)).2,
        AspisRR.RoundKSC2.nodeFails D r c := by
  intro n
  induction n with
  | zero =>
    intro Pc L h _ _
    refine ⟨Nat.zero_le _, fun c hs hf => ?_⟩
    have := failList_sub D c _ _ hf
    omega
  | succ n ih =>
    intro Pc L h hgood hgraph
    have hA : advOf pad P0 L h = liveSeg pad Pc := by
      show liveSeg pad (replay (lookupLog L) P0 (h.map Prod.snd)) = liveSeg pad Pc
      rw [hgood (lookupLog L) (fun z hz => lookupLog_graph H L hgraph z hz)]
    have hseg := eval_seg pad H Pc
    have hrun := run_walk (verifyI D) H Pc
    have hres := fun look v => resume_walk H look v Pc
    have hwg := walk_graph H Pc
    rw [camp_runs_succ, advReads_succ, hA, AspisR33.HitMass.original_eval, hseg]
    generalize segWalk H Pc = w at hseg hrun hres hwg ⊢
    rcases w with ⟨W, _ | ⟨pub, next⟩⟩
    · -- the program stops in this segment: `pad` is submitted with no ownReads read
      simp only [outOf, tailOf, List.append_nil] at hrun ⊢
      have hgraphV := eval_graph H (AspisR33.HitMass.verifier D dsep pad)
      generalize eval H (AspisR33.HitMass.verifier D dsep pad) = V at hgraphV ⊢
      have hgood' : ∀ look : Bytes → State, (∀ z ∈ L ++ (W.map rpair ++ V.1), look z.1 = z.2) →
          replay look P0 ((h ++ [(pad, V.2)]).map Prod.snd) = CProg.stop := by
        intro look hl
        rw [List.map_append, List.map_singleton, resume_append,
          hgood look (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))]
        exact hres look V.2 (fun x hx => hl (rpair x)
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))))))
      have hgraph' : ∀ z ∈ L ++ (W.map rpair ++ V.1), z.2 = H z.1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgraph z hz
        · rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            exact hwg x hx
          · exact hgraphV z hz
      obtain ⟨ihR, _⟩ := ih CProg.stop (L ++ (W.map rpair ++ V.1)) (h ++ [(pad, V.2)]) hgood' hgraph'
      have hstop : ownReads (CProg.run (verifyI D) H CProg.stop) = 0 := rfl
      refine ⟨?_, fun c _ hf => ?_⟩
      · rw [hrun, own_walk, List.length_map]
        omega
      · rw [hrun] at hf
        have := (failList_walk D c [] W L).mp (by rw [List.append_nil]; exact hf)
        exact (this : False).elim
    · -- the program submits `pub` at the end of this segment
      simp only [outOf, tailOf] at hrun ⊢
      rw [run_submit] at hrun
      have hgraphV := eval_graph H (AspisR33.HitMass.verifier D dsep pub)
      generalize eval H (AspisR33.HitMass.verifier D dsep pub) = V at hrun hgraphV ⊢
      have hgood' : ∀ look : Bytes → State, (∀ z ∈ L ++ (W.map rpair ++ V.1), look z.1 = z.2) →
          replay look P0 ((h ++ [(pub, V.2)]).map Prod.snd) = next V.2 := by
        intro look hl
        rw [List.map_append, List.map_singleton, resume_append,
          hgood look (fun z hz => hl z (List.mem_append.mpr (Or.inl hz)))]
        exact hres look V.2 (fun x hx => hl (rpair x)
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, hx, rfl⟩))))))
      have hgraph' : ∀ z ∈ L ++ (W.map rpair ++ V.1), z.2 = H z.1 := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hgraph z hz
        · rcases List.mem_append.mp hz with hz | hz
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            exact hwg x hx
          · exact hgraphV z hz
      obtain ⟨ihR, ihF⟩ := ih (next V.2) (L ++ (W.map rpair ++ V.1)) (h ++ [(pub, V.2)]) hgood' hgraph'
      refine ⟨?_, fun c hs hf => ?_⟩
      · rw [hrun, own_append, own_walk, own_append, own_ver, own_sub, List.length_map]
        omega
      · rw [hrun] at hs hf
        rw [subCount_append, subCount_walk, subCount_append, subCount_map_ver] at hs
        have hs' : subCount (CProg.run (verifyI D) H (next V.2)) ≤ n := by
          have e : subCount (CEntry.submitted pub V.2 :: CProg.run (verifyI D) H (next V.2)) =
              1 + subCount (CProg.run (verifyI D) H (next V.2)) := rfl
          omega
        rw [failList_walk, failList_ver] at hf
        rcases hf with ⟨hv, hx⟩ | hf
        · rw [List.append_assoc] at hx
          exact ⟨_, List.mem_cons.mpr (Or.inl rfl), nodeFails_of D c _ pub V.2 hv hx⟩
        · rw [List.append_assoc] at hf
          obtain ⟨r, hr, hn⟩ := ihF c hs' hf
          exact ⟨r, List.mem_cons.mpr (Or.inr hr), hn⟩

/-- STEP 1, read count at the root. -/
theorem reads_le (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State) (k : Nat) :
    AspisRR.RoundKS4.advReads D dsep (advOf pad P) H k [] [] ≤ ownReads (P.run (verifyI D) H) :=
  (bridge_step D pad P H k P [] [] (fun look _ => resume_nil look P) (fun z hz => by simp at hz)).1

/-- STEP 1 + 2, pointwise: every oracle, every coin vector. -/
theorem cfail_campaign (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (H : Bytes → State)
    (k : Nat) (c : Coins) (hk : subCount (P.run (verifyI D) H) ≤ k)
    (hC : CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) (P.run (verifyI D) H)) :
    ∃ r ∈ (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] [])).2, AspisRR.RoundKSC2.nodeFails D r c :=
  (bridge_step D pad P H k P [] [] (fun look _ => resume_nil look P) (fun z hz => by simp at hz)).2 c hk
    (cfail_failList D c _ hC)

end AdvMap

/-! ## 3. The measure -/
section Measure

/-- The oracle law realises the lane's lazily sampled oracle on the program `p`:
for every event of `p`'s view, the `olaw`-mass equals the lazy-sampling mean. -/
def RealizesLazyFor {O : Type} (olaw : HonestCall.Law (Bytes → State)) (p : LProgram Bytes State O) : Prop :=
  ∀ ev : LView Bytes State O → Prop,
    olaw.mass (fun H => ev (eval H p)) = lazyMean p (fun _ => none) (fun v => indicator (ev v))

/-- The same for every program. UNSATISFIABLE (`not_oracleLawRealizesLazy`). -/
def OracleLawRealizesLazy (olaw : HonestCall.Law (Bytes → State)) : Prop :=
  ∀ (O : Type) (p : LProgram Bytes State O), RealizesLazyFor olaw p

def collProg (x y : Bytes) : LProgram Bytes State (State × State) :=
  .ask x (fun a => .ask y (fun b => .done (a, b)))

theorem lazy_done {O : Type} (o : O) (t : AspisV8PairedCommitment.Table Bytes State)
    (obs : LView Bytes State O → ℚ) : lazyMean (.done o) t obs = obs ([], o) := rfl

theorem lazy_none {O : Type} (i : Bytes) (next : State → LProgram Bytes State O)
    (t : AspisV8PairedCommitment.Table Bytes State) (h : t i = none) (obs : LView Bytes State O → ℚ) :
    lazyMean (.ask i next) t obs =
      mean (fun a => lazyMean (next a) (AspisV8PairedCommitment.put t i a) (fun r => obs ((i, a) :: r.1, r.2))) := by
  simp only [lazyMean, h]

/-- A finite-weights law on `Bytes → State` cannot realise lazy sampling for
every program: `Bytes` is infinite, so two distinct addresses `x ≠ y` agree under
every function in the support; the two-read program comparing them has mass 1
under `olaw` and lazy mean `1/|State|`. -/
theorem not_oracleLawRealizesLazy (olaw : HonestCall.Law (Bytes → State)) : ¬ OracleLawRealizesLazy olaw := by
  intro hR
  have : Infinite Bytes := Infinite.of_injective (fun n : ℕ => List.replicate n (0 : Fin 256))
    (fun a b h => by simpa using congrArg List.length h)
  obtain ⟨x, y, hxy, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun q : Bytes => fun i : Fin olaw.weights.length => (olaw.weights.get i).1 q)
  have hall : ∀ z ∈ olaw.weights, z.1 x = z.1 y := by
    intro z hz
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hz
    exact congrFun hf i
  have h : olaw.mass (fun H => (eval H (collProg x y)).2.1 = (eval H (collProg x y)).2.2) =
      lazyMean (collProg x y) (fun _ => none) (fun v => indicator (v.2.1 = v.2.2)) :=
    hR (State × State) (collProg x y) (fun v => v.2.1 = v.2.2)
  have hl : olaw.mass (fun H => (eval H (collProg x y)).2.1 = (eval H (collProg x y)).2.2) = 1 := by
    unfold HonestCall.Law.mass
    rw [← olaw.normalized]
    congr 1
    apply List.map_congr_left
    intro z hz
    have hz' : (eval z.1 (collProg x y)).2.1 = (eval z.1 (collProg x y)).2.2 := hall z hz
    rw [if_pos hz']
  have hne : y ≠ x := Ne.symm hxy
  have inner : ∀ a : State, mean (fun b : State => indicator (a = b)) =
      1 / (Fintype.card State : ℚ) := by
    intro a
    have e : ∀ b : State, indicator (a = b) = if a = b then (1:ℚ) else 0 := by
      intro b
      unfold indicator
      by_cases hb : a = b
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb]
    rw [mean_congr e]
    unfold mean
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
  have hr : lazyMean (collProg x y) (fun _ => none) (fun v => indicator (v.2.1 = v.2.2)) =
      1 / (Fintype.card State : ℚ) := by
    unfold collProg
    rw [lazy_none x _ (fun _ => none) rfl]
    have step : ∀ a : State,
        lazyMean (.ask y (fun b => .done (a, b))) (AspisV8PairedCommitment.put (fun _ => none) x a)
          (fun r => indicator ((((x, a) :: r.1, r.2) : LView Bytes State (State × State)).2.1 =
            (((x, a) :: r.1, r.2) : LView Bytes State (State × State)).2.2)) =
        1 / (Fintype.card State : ℚ) := by
      intro a
      rw [lazy_none y _ (AspisV8PairedCommitment.put (fun _ => none) x a) (by simp [AspisV8PairedCommitment.put, hne])]
      simp only [lazy_done]
      exact inner a
    rw [mean_congr step, mean_const]
  rw [hl, hr] at h
  have hc : 1 < Fintype.card State := Fintype.one_lt_card_iff.mpr
    ⟨fun _ => 0, fun _ => 1, fun e => absurd (congrFun e 0) (by decide)⟩
  have hc' : (1:ℚ) < (Fintype.card State : ℚ) := by exact_mod_cast hc
  have : (1:ℚ) / (Fintype.card State : ℚ) < 1 := by
    rw [div_lt_one (by linarith)]; exact hc'
  linarith

/-! ### The guard is satisfiable program by program (carrier law) -/

/-- Every address a lane program can read, over all answers. Finite because
`State` is finite and the program tree is well founded. -/
def addrs {O : Type} : LProgram Bytes State O → Finset Bytes
  | .done _ => ∅
  | .ask i next => insert i (Finset.univ.biUnion (fun a => addrs (next a)))

theorem addrs_ask {O : Type} (i : Bytes) (next : State → LProgram Bytes State O) :
    addrs (.ask i next) = insert i (Finset.univ.biUnion (fun a => addrs (next a))) := by
  rw [addrs]

def extC (C : Finset Bytes) (g : C → State) : Bytes → State :=
  fun q => if h : q ∈ C then g ⟨q, h⟩ else fun _ => 0

/-- The uniform law on functions on a finite carrier `C` (fixed outside `C`). -/
def carrierLaw (C : Finset Bytes) : HonestCall.Law (Bytes → State) where
  weights := (Finset.univ : Finset (C → State)).toList.map
    (fun g => (extC C g, (1 : ℚ) / (Fintype.card (C → State) : ℚ)))
  nonnegative := by
    intro z hz
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hz
    positivity
  normalized := by
    rw [List.map_map, Finset.sum_map_toList]
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hN : (Fintype.card (C → State) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

theorem carrier_mass (C : Finset Bytes) (ev : (Bytes → State) → Prop) :
    (carrierLaw C).mass ev = mean (fun g : C → State => indicator (ev (extC C g))) := by
  unfold HonestCall.Law.mass carrierLaw mean indicator
  rw [List.map_map, Finset.sum_map_toList, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro g _
  simp only [Function.comp_apply]
  by_cases h : ev (extC C g)
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, zero_div]

theorem extC_update (C : Finset Bytes) (g : C → State) (i : Bytes) (hi : i ∈ C) (a : State) :
    extC C (Function.update g ⟨i, hi⟩ a) = Function.update (extC C g) i a := by
  funext q
  by_cases hq : q = i
  · subst hq
    simp [extC, hi]
  · rw [Function.update_of_ne hq]
    unfold extC
    by_cases hc : q ∈ C
    · rw [dif_pos hc, dif_pos hc, Function.update_of_ne (fun e => hq (congrArg Subtype.val e))]
    · rw [dif_neg hc, dif_neg hc]

/-- Exact law on a finite carrier: for a program reading only inside `C`, the
uniform law on `C → State` gives the lazy-sampling mean. -/
theorem carrier_law (C : Finset Bytes) {O : Type} (p : LProgram Bytes State O) :
    ∀ (t : AspisV8PairedCommitment.Table Bytes State) (obs : LView Bytes State O → ℚ), addrs p ⊆ C →
      mean (fun g : C → State => obs (eval (AspisV8R19.MemoizedProgramLaw.complete t (extC C g)) p)) =
        lazyMean p t obs := by
  induction p with
  | done o =>
    intro t obs _
    show mean (fun _ : C → State => obs ([], o)) = obs ([], o)
    exact mean_const _
  | ask i next ih =>
    intro t obs hsub
    rw [addrs_ask] at hsub
    obtain ⟨hi, hrest⟩ := Finset.insert_subset_iff.mp hsub
    have hnext : ∀ a, addrs (next a) ⊆ C := by
      intro a q hq
      apply hrest
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨a, hq⟩
    cases ht : t i with
    | some a =>
      rw [AspisV8R19.MemoizedProgramLaw.lazy_cached i next t a ht]
      rw [← ih a t (fun r => obs ((i, a) :: r.1, r.2)) (hnext a)]
      apply mean_congr
      intro g
      simp only [eval, AspisV8R19.MemoizedProgramLaw.complete_cached t _ i a ht]
    | none =>
      rw [lazy_none i next t ht]
      rw [AspisV8R19.OracleResampling.resample_cell (⟨i, hi⟩ : C)
        (fun g => obs (eval (AspisV8R19.MemoizedProgramLaw.complete t (extC C g)) (.ask i next)))]
      apply mean_congr
      intro a
      rw [← ih a (AspisV8PairedCommitment.put t i a) (fun r => obs ((i, a) :: r.1, r.2)) (hnext a)]
      apply mean_congr
      intro g
      rw [extC_update C g i hi a, AspisV8R19.MemoizedProgramLaw.complete_resample t (extC C g) i a ht]
      simp only [eval, AspisV8R19.MemoizedProgramLaw.complete_put_at]

/-- The guard is satisfiable for every single program: the carrier law on its
own read set realises lazy sampling on it. (The law depends on the program.) -/
theorem realizesLazyFor_carrier {O : Type} (p : LProgram Bytes State O) :
    RealizesLazyFor (carrierLaw (addrs p)) p := by
  intro ev
  rw [carrier_mass]
  exact carrier_law (addrs p) p (fun _ => none) (fun v => indicator (ev v)) (subset_refl _)

theorem guard_satisfiable (D : Decoder) (pad : Input) (P : CProg Input Bytes State) (k : Nat) :
    ∃ olaw : HonestCall.Law (Bytes → State),
      RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []) :=
  ⟨_, realizesLazyFor_carrier _⟩

end Measure

/-! ## 4. The bridge -/
section Bridge

/-- The coin-averaged, program-guarded form of `CallFreeExtractionBound`.
With `Coins := Unit` and `Good := fun _ _ => True` it is `CallFreeExtractionBound`
(`of_callFree`). -/
def AvgCallFreeExtractionBoundOn {Publication Public W' Q A Coins : Type} [Fintype Coins]
    (verify : Publication → HonestCall.Program Q A Bool) (stmt : Publication → Public)
    (Rel : Public → W' → Prop)
    (extract : Coins → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (olaw : HonestCall.Law (Q → A)) (Good : CProg Publication Q A → Nat → Prop) (K : Nat → Nat → Nat → ℚ) : Prop :=
  (∀ a a' b b' c c', a ≤ a' → b ≤ b' → c ≤ c' → K a b c ≤ K a' b' c') ∧
  ∀ (P : CProg Publication Q A) (Qn I k : Nat), Good P k →
    (∀ H, segCount .caller (P.run verify H) + segCount .sim (P.run verify H) ≤ Qn ∧
      segCount .iv (P.run verify H) ≤ I ∧ subCount (P.run verify H) ≤ k) →
    mean (fun c => olaw.mass (fun H => CFail stmt Rel (extract c) (P.run verify H))) ≤ K Qn I k

theorem of_callFree {Publication Public W' Q A : Type}
    (verify : Publication → HonestCall.Program Q A Bool) (stmt : Publication → Public) (Rel : Public → W' → Prop)
    (extract : Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (olaw : HonestCall.Law (Q → A)) (K : Nat → Nat → Nat → ℚ)
    (h : CallFreeExtractionBound verify stmt Rel extract olaw K) :
    AvgCallFreeExtractionBoundOn (Coins := Unit) verify stmt Rel (fun _ => extract) olaw (fun _ _ => True) K := by
  refine ⟨h.1, fun P Qn I k _ hb => ?_⟩
  have e : mean (fun _ : Unit => olaw.mass (fun H => CFail stmt Rel extract (P.run verify H))) =
      olaw.mass (fun H => CFail stmt Rel extract (P.run verify H)) := by
    unfold mean; simp
  rw [e]
  exact h.2 P Qn I k hb

/-- The right-hand side of `campaign_count_final`. -/
def Kcount (Q k : Nat) : ℚ :=
  6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
    AspisR1.BinCombinedMerkleCollision.kappa (Q+(k+1)*1111) +
    (Q:ℚ)*AspisPerStep.RowStarts.capMax + (k:ℚ)*AspisRowStarts40.verifierCharge40 + (k:ℚ)/(2:ℚ)^126

theorem Kcount_mono {Q Q' k k' : Nat} (hQ : Q ≤ Q') (hk : k ≤ k') : Kcount Q k ≤ Kcount Q' k' := by
  unfold Kcount AspisR1.BinCombinedMerkleCollision.kappa
  have hm : ((Q+(k+1)*1111 : Nat) : ℚ) ≤ ((Q'+(k'+1)*1111 : Nat) : ℚ) := by
    exact_mod_cast (show Q+(k+1)*1111 ≤ Q'+(k'+1)*1111 by omega)
  have hm0 : (0:ℚ) ≤ ((Q+(k+1)*1111 : Nat) : ℚ) := Nat.cast_nonneg _
  have hsq : ((Q+(k+1)*1111 : Nat) : ℚ)^2 ≤ ((Q'+(k'+1)*1111 : Nat) : ℚ)^2 := by
    rw [sq, sq]; exact mul_le_mul hm hm hm0 (le_trans hm0 hm)
  have hcap := AspisPerStep.RowStarts.capMax_nonneg
  have hvc : (0:ℚ) ≤ AspisRowStarts40.verifierCharge40 :=
    le_trans (by positivity) AspisNumeric.verifierCharge40_ge
  have hQq : (Q:ℚ) ≤ Q' := by exact_mod_cast hQ
  have hkq : (k:ℚ) ≤ k' := by exact_mod_cast hk
  have t1 : 6 * ((Q+(k+1)*1111 : Nat) : ℚ)^2 / (2:ℚ)^256 ≤ 6 * ((Q'+(k'+1)*1111 : Nat) : ℚ)^2 / (2:ℚ)^256 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t2 : 6 * ((Q+(k+1)*1111 : Nat) : ℚ)^2 / (256^32:ℚ) ≤ 6 * ((Q'+(k'+1)*1111 : Nat) : ℚ)^2 / (256^32:ℚ) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have t3 : (Q:ℚ) * AspisPerStep.RowStarts.capMax ≤ Q' * AspisPerStep.RowStarts.capMax :=
    mul_le_mul_of_nonneg_right hQq hcap
  have t4 : (k:ℚ) * AspisRowStarts40.verifierCharge40 ≤ k' * AspisRowStarts40.verifierCharge40 :=
    mul_le_mul_of_nonneg_right hkq hvc
  have t5 : (k:ℚ)/(2:ℚ)^126 ≤ k'/(2:ℚ)^126 := div_le_div_of_nonneg_right hkq (by positivity)
  linarith

/-- STEPS 1-3: the coin-averaged oracle mass of the interface failure is at most
the lane's campaign win probability, for a law realising lazy sampling on the
mapped campaign. -/
theorem bridge_le (D : Decoder) (olaw : HonestCall.Law (Bytes → State)) (pad : Input) (P : CProg Input Bytes State) (k : Nat)
    (hR : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []))
    (hk : ∀ H, subCount (P.run (verifyI D) H) ≤ k) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) (P.run (verifyI D) H))) ≤
      AspisRR.RoundKSC2.nodeCampaignWin D (advOf pad P) k := by
  calc mean (fun c : Coins => olaw.mass (fun H =>
        CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) (P.run (verifyI D) H)))
      ≤ mean (fun c : Coins => olaw.mass (fun H =>
          ∃ r ∈ (eval H (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] [])).2,
            AspisRR.RoundKSC2.nodeFails D r c)) := by
        apply mean_mono2
        intro c
        apply mass_mono
        intro H hC
        exact cfail_campaign D pad P H k c (hk H) hC
    _ = mean (fun c : Coins => lazyMean (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []) (fun _ => none)
          (fun v => indicator (∃ r ∈ v.2, AspisRR.RoundKSC2.nodeFails D r c))) := by
        apply mean_congr
        intro c
        exact hR (fun v => ∃ r ∈ v.2, AspisRR.RoundKSC2.nodeFails D r c)
    _ = lazyMean (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []) (fun _ => none)
          (fun v => mean (fun c : Coins => indicator (∃ r ∈ v.2, AspisRR.RoundKSC2.nodeFails D r c))) :=
        (lazyMean_mean _ _ _).symm
    _ = AspisRR.RoundKSC2.nodeCampaignWin D (advOf pad P) k := by
        unfold AspisRR.RoundKSC2.nodeCampaignWin AspisRR.RoundKSC2.nodeCampMass
        congr!

/-- THE BRIDGE, count form: `K Qn I k = Kcount (Qn + I) k`, the right-hand side of
`campaign_count_final` at `Q := Qn + I`. -/
theorem ksbridge_count (D : Decoder) (olaw : HonestCall.Law (Bytes → State)) (pad : Input) (P : CProg Input Bytes State)
    (Qn I k : Nat) (hR : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []))
    (hb : ∀ H, segCount .caller (P.run (verifyI D) H) + segCount .sim (P.run (verifyI D) H) ≤ Qn ∧
      segCount .iv (P.run (verifyI D) H) ≤ I ∧ subCount (P.run (verifyI D) H) ≤ k) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) (P.run (verifyI D) H))) ≤
      Kcount (Qn + I) k := by
  refine (bridge_le D olaw pad P k hR (fun H => (hb H).2.2)).trans ?_
  refine AspisRR.RoundKSC5.campaign_count_final D (advOf pad P) k (Qn + I) (fun H =>
    le_trans (reads_le D pad P H k) (by have h2 := hb H; unfold ownReads; omega))

/-- Corollary, D4 form. -/
theorem ksbridge_D4 (D : Decoder) (olaw : HonestCall.Law (Bytes → State)) (pad : Input) (P : CProg Input Bytes State)
    (Qn I k : Nat) (hk1 : 1 ≤ k) (hR : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []))
    (hb : ∀ H, segCount .caller (P.run (verifyI D) H) + segCount .sim (P.run (verifyI D) H) ≤ Qn ∧
      segCount .iv (P.run (verifyI D) H) ≤ I ∧ subCount (P.run (verifyI D) H) ≤ k) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) (P.run (verifyI D) H))) ≤
      (((Qn + I : Nat) : ℚ) + (k : ℚ)) / (2:ℚ)^100 := by
  refine (bridge_le D olaw pad P k hR (fun H => (hb H).2.2)).trans ?_
  refine AspisRR.RoundKSC5.campaign_D4_final D (advOf pad P) k (Qn + I) hk1 (fun H =>
    le_trans (reads_le D pad P H k) (by have h2 := hb H; unfold ownReads; omega))

/-- Corollary, rounded form. -/
theorem ksbridge_bound (D : Decoder) (olaw : HonestCall.Law (Bytes → State)) (pad : Input) (P : CProg Input Bytes State)
    (Qn I k : Nat) (hQ : Qn + I ≤ 2^100) (hk : k ≤ 2^100)
    (hR : RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []))
    (hb : ∀ H, segCount .caller (P.run (verifyI D) H) + segCount .sim (P.run (verifyI D) H) ≤ Qn ∧
      segCount .iv (P.run (verifyI D) H) ≤ I ∧ subCount (P.run (verifyI D) H) ≤ k) :
    mean (fun c : Coins => olaw.mass (fun H =>
      CFail AspisR1.OraclePortStoredExperimentC4.Input.statement RelS (extF D c) (P.run (verifyI D) H))) ≤
      ((3/100:ℚ) * ((Qn + I : Nat) : ℚ) + (152/1000:ℚ) * (k : ℚ) + 1/10) / (2:ℚ)^100 := by
  refine (bridge_le D olaw pad P k hR (fun H => (hb H).2.2)).trans ?_
  refine AspisRR.RoundKSC5.campaign_bound_final D (advOf pad P) k (Qn + I) hQ hk (fun H =>
    le_trans (reads_le D pad P H k) (by have h2 := hb H; unfold ownReads; omega))

/-- The instance premise in its guarded, coin-averaged form, with
`K Qn I k = Kcount (Qn + I) k`. The guard: some padding input `pad` for which
`olaw` realises lazy sampling on the lane campaign of `advOf pad P`. -/
theorem avgBound_instance (D : Decoder) (olaw : HonestCall.Law (Bytes → State)) :
    AvgCallFreeExtractionBoundOn (Coins := Coins) (verifyI D) AspisR1.OraclePortStoredExperimentC4.Input.statement
      RelS (extF D) olaw
      (fun P k => ∃ pad : Input, RealizesLazyFor olaw (AspisRR.RoundKS2.camp D dsep (advOf pad P) k [] []))
      (fun Qn I k => Kcount (Qn + I) k) := by
  refine ⟨fun a a' b b' c c' h1 h2 h3 => Kcount_mono (by omega) h3, ?_⟩
  intro P Qn I k ⟨pad, hR⟩ hb
  exact ksbridge_count D olaw pad P Qn I k hR hb

end Bridge

/-! ## 5. The averaged composition with the generic chain -/
section Compose
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample
  Statement Nullifier W' : Type}
variable [DecidableEq Q]

/-- `verifierPatchFreeFailure_le`, averaged over extractor coins and guarded:
every generic step holds for each fixed coin vector; the coupled program does
not depend on the extractor; the final inequality averages. -/
theorem verifierPatchFreeFailure_le_avg {Coins : Type} [Fintype Coins]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (V : PublicParser Public Statement Nullifier) (Rel : Public → W' → Prop)
    (extract : Coins → Extractor (Witness := W') (Publication := Publication) (Q := Q) (A := A))
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (law : HonestCall.Law (Draw Secrets Q A Seed)) (olaw : HonestCall.Law (Q → A))
    (Good : CProg Publication Q A → Nat → Prop) (K : Nat → Nat → Nat → ℚ)
    (hK : AvgCallFreeExtractionBoundOn E.verify RP.base.publicationStatement Rel extract olaw Good K)
    (hL : ∀ c, LookupDetermined (extract c)) (hI : OracleResample law olaw)
    (C : Campaign Public Witness Request Publication Q A Ctx) (Qh S I k : Nat)
    (hG : ∀ d, Good (coupledOf RP E ctx C d) k)
    (hb : ∀ d, readsFrom (entries (simJournal RP E ctx C d)) callerOrigin ≤ Qh ∧
      readsFrom (entries (simJournal RP E ctx C d)) simSide ≤ S ∧
      readsFrom (entries (simJournal RP E ctx C d)) verOrigin ≤ I ∧
      subEvents (entries (simJournal RP E ctx C d)) ≤ k) :
    mean (fun c => law.mass (fun d => VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C d))) ≤
      K (Qh + S) I k := by
  have inner : ∀ d : Draw Secrets Q A Seed,
      mean (fun c => olaw.mass (fun H =>
        VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H }))) ≤
      K (Qh + S) I k := by
    intro d
    refine le_trans (mean_mono2 (fun c => ?_)) (hK.2 (coupledOf RP E ctx C d) (Qh + S) I k (hG d) ?_)
    · apply mass_mono
      intro H hpf
      have h1 := vpf_cfail RP V Rel (extract c) E ctx (hL c) C { d with oracle := H } hpf
      rw [coupledOf_oracle] at h1
      exact h1
    · intro H
      obtain ⟨r1, r2, r3, _, r5⟩ := coupled_reads_le RP E ctx C { d with oracle := H }
      obtain ⟨b1, b2, b3, b4⟩ := hb { d with oracle := H }
      rw [coupledOf_oracle] at r1 r2 r3 r5
      dsimp only at r1 r2 r3 r5
      exact ⟨by omega, by omega, by omega⟩
  have step : ∀ c, law.mass (fun d => VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C d)) =
      (law.weights.map fun z => z.2 * olaw.mass (fun H =>
        VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C { z.1 with oracle := H }))).sum :=
    fun c => hI _
  rw [mean_congr step, mean_wsum (fun c (d : Draw Secrets Q A Seed) => olaw.mass (fun H =>
        VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H })))]
  have h1 := wsum_le (K (Qh + S) I k) law.weights
    (fun d => mean (fun c => olaw.mass (fun H =>
      VerifierPatchFreeFailure RP V Rel (extract c) (simJournal RP E ctx C { d with oracle := H }))))
    law.nonnegative (fun z _ => inner z.1)
  rw [law.normalized, one_mul] at h1
  exact h1

end Compose

#print axioms progRun_toHC
#print axioms extF_valid
#print axioms lazyMean_mean
#print axioms bridge_step
#print axioms reads_le
#print axioms cfail_campaign
#print axioms cfail_failList
#print axioms not_oracleLawRealizesLazy
#print axioms carrier_law
#print axioms realizesLazyFor_carrier
#print axioms guard_satisfiable
#print axioms of_callFree
#print axioms Kcount_mono
#print axioms bridge_le
#print axioms ksbridge_count
#print axioms ksbridge_D4
#print axioms ksbridge_bound
#print axioms avgBound_instance
#print axioms verifierPatchFreeFailure_le_avg
end AspisRR.RealKSBridge
end
