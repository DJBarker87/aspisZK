import AspisRRFixDFinal
import AspisRRBlitzB2cW3Reads
import RplProvider
import RplLawInd
import RplPremTypes

/-! Soundness-lane model environment, verifier-read envelope (`I = 1111 * b.submissions`),
and structural fuel-bounded campaign class (`CampBounded`) with adaptive reuse witness.
Discharges `hver`, `hVerifierReads`, `hCalls`, and `hBudget` at the exact types of
`ManySpend.RplInst.rr_delivered_rpl_instance` (and `OwnProveAligned` for the contract form). -/

set_option autoImplicit false
noncomputable section
open Classical

namespace AspisRREnv

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisRR.RealStatement AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.RealSwap
open AspisRR.BlitzB2cW3 (verifyI_reads)
open AspisRR.BlitzAll6 (OwnProveAligned progEval)

/-! ## 1. Counting helpers for `readsFrom` and `positions` -/
section Counting

variable {Public Request Publication Q A Ctx : Type}

def eventCount (log : Log (Public := Public) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (test : Event Public Request Publication Ctx → Bool) : Nat :=
  (log.filter fun | .event e => test e | _ => false).length

private theorem positions_aux_length
    (log : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (test : Event Public Request Publication Ctx → Bool) :
    ∀ k : Nat,
      ((log.zipIdx k).filterMap fun z => match z.1 with
        | .read _ _ _ => none
        | .event e => if test e then some z.2 else none).length =
      eventCount log test := by
  induction log with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    cases x with
    | read o q a =>
      simp only [List.zipIdx_cons, List.filterMap_cons, eventCount, List.filter_cons]
      exact ih (k + 1)
    | event e =>
      simp only [List.zipIdx_cons, List.filterMap_cons, eventCount, List.filter_cons]
      by_cases ht : test e = true <;> simp [ht, ih (k + 1), eventCount]

theorem positions_length_eq_eventCount
    (log : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (test : Event Public Request Publication Ctx → Bool) :
    (positions log test).length = eventCount log test :=
  positions_aux_length log test 0

theorem readsFrom_congr
    (log : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    {p q : Origin → Bool} (h : ∀ o, p o = q o) :
    readsFrom log p = readsFrom log q := by
  unfold readsFrom
  congr 2
  funext e
  cases e with
  | read o _ _ => exact h o
  | event _ => rfl

theorem eventCount_congr
    (log : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    {p q : Event Public Request Publication Ctx → Bool} (h : ∀ e, p e = q e) :
    eventCount log p = eventCount log q := by
  unfold eventCount
  congr 2
  funext x
  cases x with
  | read _ _ _ => rfl
  | event e => exact h e

@[simp] theorem readsFrom_nil (p : Origin → Bool) :
    readsFrom ([] : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) p = 0 := rfl

@[simp] theorem readsFrom_append
    (l₁ l₂ : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (p : Origin → Bool) :
    readsFrom (l₁ ++ l₂) p = readsFrom l₁ p + readsFrom l₂ p := by
  unfold readsFrom
  rw [List.filter_append, List.length_append]

@[simp] theorem readsFrom_cons_read (o : Origin) (q : Q) (a : A)
    (l : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (p : Origin → Bool) :
    readsFrom (.read o q a :: l) p = (if p o then 1 else 0) + readsFrom l p := by
  unfold readsFrom
  simp only [List.filter_cons]
  by_cases hp : p o = true <;> simp [hp, Nat.add_comm]

@[simp] theorem readsFrom_cons_event (e : Event Public Request Publication Ctx)
    (l : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (p : Origin → Bool) :
    readsFrom (.event e :: l) p = readsFrom l p := rfl

@[simp] theorem readsFrom_map_read (o : Origin) (l : List (Q × A)) (p : Origin → Bool) :
    readsFrom (l.map fun qa => (Entry.read o qa.1 qa.2 :
      Entry Public Request Publication Q A Ctx)) p =
      if p o then l.length else 0 := by
  induction l with
  | nil => simp
  | cons qa rest ih =>
    simp only [List.map_cons, readsFrom_cons_read, ih, List.length_cons]
    cases p o <;> simp [Nat.add_comm]

@[simp] theorem eventCount_nil (test : Event Public Request Publication Ctx → Bool) :
    eventCount ([] : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx)) test = 0 := rfl

@[simp] theorem eventCount_append
    (l₁ l₂ : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (test : Event Public Request Publication Ctx → Bool) :
    eventCount (l₁ ++ l₂) test = eventCount l₁ test + eventCount l₂ test := by
  unfold eventCount
  rw [List.filter_append, List.length_append]

@[simp] theorem eventCount_cons_read (o : Origin) (q : Q) (a : A)
    (l : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (test : Event Public Request Publication Ctx → Bool) :
    eventCount (.read o q a :: l) test = eventCount l test := rfl

@[simp] theorem eventCount_cons_event (e : Event Public Request Publication Ctx)
    (l : Log (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (test : Event Public Request Publication Ctx → Bool) :
    eventCount (.event e :: l) test = (if test e then 1 else 0) + eventCount l test := by
  unfold eventCount
  simp only [List.filter_cons]
  by_cases ht : test e = true <;> simp [ht, Nat.add_comm]

@[simp] theorem eventCount_map_read (o : Origin) (l : List (Q × A))
    (test : Event Public Request Publication Ctx → Bool) :
    eventCount (l.map fun qa => (Entry.read o qa.1 qa.2 :
      Entry Public Request Publication Q A Ctx)) test = 0 := by
  induction l with
  | nil => rfl
  | cons qa rest ih => simp [ih]

def workOrigin : Origin → Bool
  | .requester => true
  | .ownProver _ => true
  | _ => false

def isSubmitted {Public Request Publication Ctx : Type} :
    Event Public Request Publication Ctx → Bool
  | .submitted _ _ _ => true
  | _ => false

def isRequest {Public Request Publication Ctx : Type} :
    Event Public Request Publication Ctx → Bool
  | .request _ _ _ => true
  | _ => false

end Counting

/-! ## 2. Journal entries of `external`, `plift`, `simPhaseCall`, `pcheckedCall` -/
section JournalEntries

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

theorem entries_runFrom_embed_external {R : Type} (o : Origin) (p : Program Q A R)
    (st : Store) (ss : SimStore) (H : Q → A) (s : OracleState Q A) :
    entries ((embed (external RP.base o p st ss)).runFrom H s).journal =
      (progRun (effective s.patches H) p).2.map (fun qa => Entry.read o qa.1 qa.2) := by
  induction p generalizing st ss s with
  | done r => rfl
  | ask q next ih =>
    simp only [external, embed, PTrace.runFrom, progRun]
    have hrec := ih (effective s.patches H q)
      (RP.base.observeRead q (effective s.patches H q) st)
      (RP.base.simObserveRead q (effective s.patches H q) ss)
      { s with reads := (q, o) :: s.reads }
    cases findPatch s.patches q <;>
      simp only [entries_inl, entries_append, entries_inr, entries_nil,
        List.cons_append, List.nil_append, List.map_cons, hrec]

theorem entries_runFrom_plift {R : Type} (o : Origin) (p : Program Q A R)
    (H : Q → A) (s : OracleState Q A) :
    entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o p).runFrom H s).journal =
      (progRun (effective s.patches H) p).2.map (fun qa => Entry.read o qa.1 qa.2) := by
  induction p generalizing s with
  | done r => rfl
  | ask q next ih =>
    simp only [plift, lift, embed, PTrace.runFrom, progRun]
    have hrec := ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
    simp only [plift] at hrec
    cases findPatch s.patches q <;>
      simp only [entries_inl, entries_append, entries_inr, entries_nil,
        List.cons_append, List.nil_append, List.map_cons, hrec]

theorem simPhaseCall_counts (i : Nat) (c : Ctx) (r : Request) (x : Public)
    (ss : SimStore) (sc cc : Seed) (H : Q → A) (s : OracleState Q A) :
    let L := entries ((simPhaseCall RP i c r x ss sc cc).runFrom H s).journal
    readsFrom L verOrigin = 0 ∧
    readsFrom L workOrigin = 0 ∧
    eventCount L isSubmitted = 0 ∧
    eventCount L isRequest = 0 := by
  unfold simPhaseCall
  simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, entries_map_inr,
    List.append_nil, entries_runFrom_plift,
    readsFrom_cons_event, readsFrom_append, readsFrom_map_read,
    eventCount_cons_event, eventCount_append, eventCount_map_read,
    verOrigin, workOrigin, isSubmitted, isRequest, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero, and_self]

theorem pcheckedCall_sim_counts (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Q → A) (s : OracleState Q A) :
    let L := entries ((pcheckedCall RP .simulated d i c r st ss).runFrom H s).journal
    readsFrom L verOrigin = 0 ∧
    readsFrom L workOrigin = 0 ∧
    eventCount L isSubmitted = 0 ∧
    eventCount L isRequest = 1 := by
  unfold pcheckedCall
  dsimp only
  split
  · have hsp := simPhaseCall_counts RP i c r (RP.base.publicOf d.family c r) ss
      (d.simSamplerCoins i) (d.simCodeCoins i) H s
    dsimp only at hsp
    simp only [PTrace.runFrom, runFrom_bind, entries_inl, entries_append, entries_nil,
      List.append_nil, readsFrom_cons_event, readsFrom_append, readsFrom_nil,
      eventCount_cons_event, eventCount_append, eventCount_nil,
      isSubmitted, isRequest, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp [PTrace.runFrom, entries_inl, entries_nil, isSubmitted, isRequest]

end JournalEntries

/-! ## 3. Generic verifier-read bound (`hVerifierReads` from `hver` + `Budgeted`) -/
section VerifierReads

variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample : Type}

theorem verifyI_reads_le_1111 (D : Decoder) (inp : Input) (K : Bytes → State) :
    (progRun K (verifyI D inp)).2.length ≤ 1111 := by
  rw [verifyI_reads D inp K]
  exact AspisRR.RoundKSC2.verifier_reads_nodeC D inp K

theorem pscheduled_sim_verOrigin_le
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Bytes State Ctx Seed)
    (D : Decoder) (toIn : Publication → Input)
    (hver : ∀ p, Env.verify p = verifyI D (toIn p))
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (C : Campaign Public Witness Request Publication Bytes State Ctx) :
    ∀ c st ss i j o s,
      let L := entries ((pscheduled RP Env (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal
      readsFrom L verOrigin ≤ 1111 * eventCount L isSubmitted := by
  induction C with
  | stop b =>
    intro c st ss i j o s
    simp [pscheduled, PTrace.runFrom]
  | ask q next ih =>
    intro c st ss i j o s
    simp only [pscheduled, PTrace.runFrom]
    cases findPatch s.patches q <;>
      simp only [entries_inl, entries_append, entries_inr, entries_nil,
        List.cons_append, List.nil_append, readsFrom_cons_read, eventCount_cons_read,
        verOrigin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] <;>
      exact ih _ _ _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o s
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      readsFrom_append, readsFrom_cons_event, eventCount_append, eventCount_cons_event,
      isSubmitted, Bool.false_eq_true, ↓reduceIte]
    have hpc := pcheckedCall_sim_counts RP d i c r st ss H s
    dsimp only at hpc
    set pc := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
    have hcont := ih (if deliver then some pc.result.1 else none) c
      pc.result.2.1 pc.result.2.2 (i + 1) j o pc.final
    dsimp only at hcont
    omega
  | prove x w next ih =>
    intro c st ss i j o s
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      entries_runFrom_embed_external, readsFrom_append, readsFrom_map_read, readsFrom_cons_event,
      eventCount_append, eventCount_map_read, eventCount_cons_event, verOrigin, isSubmitted,
      Bool.false_eq_true, ↓reduceIte]
    set z := (embed (external RP.base (.ownProver o) (if @decide (RP.base.relation x w)
      (RP.base.relationDecidable x w) then Env.ownProve c x w (d.ownCoins o)
      else .done none) st ss)).runFrom H s
    have hcont := ih z.result.1 c z.result.2.1 z.result.2.2 i j (o + 1) z.final
    dsimp only at hcont
    omega
  | submit code next ih =>
    intro c st ss i j o s
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
      entries_runFrom_embed_external, readsFrom_append, readsFrom_map_read, readsFrom_cons_event,
      eventCount_append, eventCount_map_read, eventCount_cons_event, verOrigin, isSubmitted,
      Bool.false_eq_true, ↓reduceIte]
    set z1 := (embed (external RP.base .requester code st ss)).runFrom H s
    set z2 := (embed (external RP.base (.verifier j) (Env.verify z1.result.1)
      z1.result.2.1 z1.result.2.2)).runFrom H z1.final
    have hv : (progRun (effective z1.final.patches H) (Env.verify z1.result.1)).2.length ≤ 1111 := by
      rw [hver z1.result.1]
      exact verifyI_reads_le_1111 D (toIn z1.result.1) (effective z1.final.patches H)
    have hcont := ih z2.result.1 c z2.result.2.1 z2.result.2.2 i (j + 1) o z2.final
    dsimp only at hcont
    omega
  | advance proposed next ih =>
    intro c st ss i j o s
    simp only [pscheduled, PTrace.runFrom, entries_inl, readsFrom_cons_event,
      eventCount_cons_event, isSubmitted, Bool.false_eq_true, ↓reduceIte]
    have hcont := ih (Env.contextStep c proposed) st ss i j o s
    dsimp only at hcont
    omega

theorem simJournal_verOrigin_le_mul_submissions
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Bytes State Ctx Seed)
    (D : Decoder) (toIn : Publication → Input)
    (hver : ∀ p, Env.verify p = verifyI D (toIn p))
    (ctx : Ctx) (C : Campaign Public Witness Request Publication Bytes State Ctx)
    (d : Draw Secrets Bytes State Seed) (H : Bytes → State) :
    readsFrom (entries (simJournal RP Env ctx C { d with oracle := H })) verOrigin ≤
      1111 * (positions (entries (simJournal RP Env ctx C { d with oracle := H }))
        (fun | .submitted _ _ _ => true | _ => false)).length := by
  rw [positions_length_eq_eventCount,
    eventCount_congr _ (q := isSubmitted) (fun e => by cases e <;> rfl)]
  exact pscheduled_sim_verOrigin_le RP Env D toIn hver { d with oracle := H } H C ctx
    RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty

theorem simJournal_verOrigin_le_of_budgeted
    (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Bytes State Ctx Seed)
    (D : Decoder) (toIn : Publication → Input)
    (hver : ∀ p, Env.verify p = verifyI D (toIn p))
    (ctx : Ctx) (C : Campaign Public Witness Request Publication Bytes State Ctx)
    (b : HonestCall.Budget) (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (hB : Budgeted b (entries (simJournal RP Env ctx C { d with oracle := H }))) :
    readsFrom (entries (simJournal RP Env ctx C { d with oracle := H })) verOrigin ≤
      1111 * b.submissions :=
  le_trans (simJournal_verOrigin_le_mul_submissions RP Env D toIn hver ctx C d H)
    (Nat.mul_le_mul_left 1111 hB.2.1)

end VerifierReads

/-! ## 4. Structural fuel-bounded campaign class (`CampBounded`) -/
section CampaignClass

variable {Public Witness Request Publication Q A Ctx : Type}

/-- All-path read fuel bound on a standalone oracle program (used for submission preparation). -/
def ProgReadsBounded {R : Type} : Nat → Program Q A R → Prop
  | _, .done _ => True
  | 0, .ask _ _ => False
  | q + 1, .ask _ next => ∀ a, ProgReadsBounded q (next a)

theorem progReadsBounded_le {R : Type} (H : Q → A) :
    ∀ (q : Nat) (p : Program Q A R), ProgReadsBounded q p → (progRun H p).2.length ≤ q
  | _, .done _, _ => Nat.zero_le _
  | 0, .ask _ _, h => False.elim h
  | q + 1, .ask q0 next, h => by
    simp only [progRun, List.length_cons]
    exact Nat.succ_le_succ (progReadsBounded_le H q (next (H q0)) (h (H q0)))

/-- Structural all-path fuel bound on campaigns:
- at most `q` requester oracle asks (including submission-preparation asks),
- at most `k` submissions,
- at most `n` honest provider calls (delivered or withheld),
- zero `prove` steps (matching the privacy lane's `Camp.Class` / `CBounded C q k n 0`,
  and allowing general bounded submission-preparation programs). -/
def CampBounded : Nat → Nat → Nat → Campaign Public Witness Request Publication Q A Ctx → Prop
  | _, _, _, .stop _ => True
  | 0, _, _, .ask _ _ => False
  | q + 1, k, n, .ask _ next => ∀ a, CampBounded q k n (next a)
  | _, _, 0, .call _ _ _ => False
  | q, k, n + 1, .call _ _ next => ∀ y, CampBounded q k n (next y)
  | _, _, _, .prove _ _ _ => False
  | _, 0, _, .submit _ _ => False
  | q, k + 1, n, .submit code next =>
      ∃ q1 q2, q1 + q2 ≤ q ∧ ProgReadsBounded q1 code ∧ ∀ v, CampBounded q2 k n (next v)
  | q, k, n, .advance _ next => CampBounded q k n next

/-- Convenience alias parameterized by an `HonestCall.Budget`. -/
def InClass (b : HonestCall.Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx) : Prop :=
  CampBounded b.work b.submissions b.calls C

private theorem campBounded_callsOK
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ q k n i, CampBounded q k n C → CallsOK (fun m => m < i + n) C i := by
  induction C with
  | stop b => intro _ _ _ _ _; trivial
  | ask q0 next ih =>
    intro q k n i h
    cases q with
    | zero => exact False.elim h
    | succ q => intro a; exact ih a q k n i (h a)
  | call r deliver next ih =>
    intro q k n i h
    cases n with
    | zero => exact False.elim h
    | succ n =>
      refine ⟨by omega, fun y => ?_⟩
      have hrec := ih y q k n (i + 1) (h y)
      have heq : (fun m => m < i + 1 + n) = (fun m => m < i + (n + 1)) := by
        funext m; exact propext (by omega)
      rwa [heq] at hrec
  | prove x w next _ => intro _ _ _ _ h; exact False.elim h
  | submit code next ih =>
    intro q k n i h
    cases k with
    | zero => exact False.elim h
    | succ k =>
      obtain ⟨q1, q2, _, _, hnext⟩ := h
      intro v; exact ih v q2 k n i (hnext v)
  | advance proposed next ih =>
    intro q k n i h
    exact ih q k n i h

theorem campBounded_callsBelow (q k n : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (h : CampBounded q k n C) : CallsBelow n C := by
  have hok := campBounded_callsOK C q k n 0 h
  have heq : (fun m => m < 0 + n) = (fun m => m < n) := by
    funext m; exact propext (by omega)
  rwa [heq] at hok

theorem inClass_callsBelow (b : HonestCall.Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (h : InClass b C) : CallsBelow b.calls C :=
  campBounded_callsBelow b.work b.submissions b.calls C h

theorem pscheduled_sim_campBounded_counts
    {Secrets Store SimStore Seed Sample SimSample : Type} [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ q k n c st ss i j o s,
      CampBounded q k n C →
      let L := entries ((pscheduled RP Env (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal
      readsFrom L workOrigin ≤ q ∧
      eventCount L isSubmitted ≤ k ∧
      eventCount L isRequest ≤ n := by
  induction C with
  | stop b =>
    intro q k n c st ss i j o s _
    simp [pscheduled, PTrace.runFrom]
  | ask q0 next ih =>
    intro q k n c st ss i j o s hC
    cases q with
    | zero => exact False.elim hC
    | succ q =>
      simp only [pscheduled, PTrace.runFrom]
      have hcont := ih (effective s.patches H q0) q k n c
        (RP.base.observeRead q0 (effective s.patches H q0) st)
        (RP.base.simObserveRead q0 (effective s.patches H q0) ss)
        i j o { s with reads := (q0, .requester) :: s.reads } (hC _)
      dsimp only at hcont
      cases findPatch s.patches q0 <;>
        simp only [entries_inl, entries_append, entries_inr, entries_nil,
          List.cons_append, List.nil_append, readsFrom_cons_read, eventCount_cons_read,
          workOrigin, ↓reduceIte] <;>
        omega
  | call r deliver next ih =>
    intro q k n c st ss i j o s hC
    cases n with
    | zero => exact False.elim hC
    | succ n =>
      simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
        readsFrom_append, readsFrom_cons_event, eventCount_append, eventCount_cons_event,
        isSubmitted, isRequest, Bool.false_eq_true, ↓reduceIte]
      have hpc := pcheckedCall_sim_counts RP d i c r st ss H s
      dsimp only at hpc
      set pc := (pcheckedCall RP .simulated d i c r st ss).runFrom H s
      have hcont := ih (if deliver then some pc.result.1 else none) q k n c
        pc.result.2.1 pc.result.2.2 (i + 1) j o pc.final (hC _)
      dsimp only at hcont
      omega
  | prove x w next _ =>
    intro _ _ _ _ _ _ _ _ _ _ hC
    exact False.elim hC
  | submit code next ih =>
    intro q k n c st ss i j o s hC
    cases k with
    | zero => exact False.elim hC
    | succ k =>
      obtain ⟨q1, q2, hq, hcode, hnext⟩ := hC
      simp only [pscheduled, runFrom_bind, PTrace.runFrom, entries_append, entries_inl,
        entries_runFrom_embed_external, readsFrom_append, readsFrom_map_read, readsFrom_cons_event,
        eventCount_append, eventCount_map_read, eventCount_cons_event,
        workOrigin, isSubmitted, isRequest, Bool.false_eq_true, ↓reduceIte]
      set z1 := (embed (external RP.base .requester code st ss)).runFrom H s
      set z2 := (embed (external RP.base (.verifier j) (Env.verify z1.result.1)
        z1.result.2.1 z1.result.2.2)).runFrom H z1.final
      have hcr : (progRun (effective s.patches H) code).2.length ≤ q1 :=
        progReadsBounded_le (effective s.patches H) q1 code hcode
      have hcont := ih z2.result.1 q2 k n c z2.result.2.1 z2.result.2.2 i (j + 1) o z2.final (hnext _)
      dsimp only at hcont
      omega
  | advance proposed next ih =>
    intro q k n c st ss i j o s hC
    simp only [pscheduled, PTrace.runFrom, entries_inl, readsFrom_cons_event,
      eventCount_cons_event, isSubmitted, isRequest, Bool.false_eq_true, ↓reduceIte]
    have hcont := ih q k n (Env.contextStep c proposed) st ss i j o s hC
    dsimp only at hcont
    omega

theorem inClass_budgeted_sim
    {Secrets Store SimStore Seed Sample SimSample : Type} [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx) (b : HonestCall.Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hC : InClass b C) (d : Draw Secrets Q A Seed) (H : Q → A) :
    Budgeted b (entries (simJournal RP Env ctx C { d with oracle := H })) := by
  have h := pscheduled_sim_campBounded_counts RP Env { d with oracle := H } H C
    b.work b.submissions b.calls ctx RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty hC
  dsimp only at h
  refine ⟨?_, ?_, ?_⟩
  · rw [readsFrom_congr _ (q := workOrigin) (fun o => by cases o <;> rfl)]; exact h.1
  · rw [positions_length_eq_eventCount,
      eventCount_congr _ (q := isSubmitted) (fun e => by cases e <;> rfl)]; exact h.2.1
  · rw [positions_length_eq_eventCount,
      eventCount_congr _ (q := isRequest) (fun e => by cases e <;> rfl)]; exact h.2.2

/-- Non-trivial adaptive campaign in `InClass b` (for any `b.submissions ≥ 1`, `b.calls ≥ 1`):
makes one delivered honest call on request `r`, then adaptively submits the delivered reply
publication itself (or `fallback` if the call returned bottom). -/
def adaptiveReuseCampaign (r : Request) (fallback : Publication) :
    Campaign Public Witness Request Publication Q A Ctx :=
  .call r true (fun
    | some (some pub) => .submit (.done pub) (fun verdict => .stop verdict)
    | _ => .submit (.done fallback) (fun verdict => .stop verdict))

theorem adaptiveReuseCampaign_inClass (r : Request) (fallback : Publication)
    (b : HonestCall.Budget) (hk : 1 ≤ b.submissions) (hn : 1 ≤ b.calls) :
    InClass b (adaptiveReuseCampaign (Public := Public) (Witness := Witness)
      (Q := Q) (A := A) (Ctx := Ctx) r fallback) := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le hn
  unfold InClass
  rw [hk', hn', Nat.add_comm 1 k', Nat.add_comm 1 n']
  intro y
  cases y with
  | none => exact ⟨0, 0, Nat.zero_le _, trivial, fun _ => trivial⟩
  | some rep =>
    cases rep with
    | none => exact ⟨0, 0, Nat.zero_le _, trivial, fun _ => trivial⟩
    | some pub => exact ⟨0, 0, Nat.zero_le _, trivial, fun _ => trivial⟩

/-- On every execution (any provider, environment, draw, oracle), `adaptiveReuseCampaign`
issues a delivered call at ordinal 0, and whenever that call returns `some pub`,
the campaign submits that exact delivered publication `pub` at submission ordinal 0. -/
theorem adaptiveReuseCampaign_delivered_and_reuses
    {Secrets Store SimStore Seed Sample SimSample : Type} [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (Env : Environment Public Witness Publication Q A Ctx Seed)
    (ctx : Ctx) (r : Request) (fallback : Publication)
    (d : Draw Secrets Q A Seed) :
    let L := entries (simJournal RP Env ctx (adaptiveReuseCampaign r fallback) d)
    let pc := (pcheckedCall RP .simulated d 0 ctx r RP.base.initial RP.base.simInitial).runFrom
      d.oracle OracleState.empty
    Entry.event (.replyReturned 0 pc.result.1 true) ∈ L ∧
    (∀ pub, pc.result.1 = some pub →
      ∃ v, Entry.event (.submitted 0 pub v) ∈ L) := by
  dsimp only
  simp only [simJournal, pexecution, pscheduledExecution, adaptiveReuseCampaign, pscheduled,
    runFrom_bind, PTrace.runFrom, entries_append, entries_inl]
  set pc := (pcheckedCall RP .simulated d 0 ctx r RP.base.initial RP.base.simInitial).runFrom
    d.oracle OracleState.empty
  constructor
  · exact List.mem_append_right _ List.mem_cons_self
  · intro pub hpub
    rw [hpub]
    simp only [↓reduceIte, pscheduled, external, embed, runFrom_bind, PTrace.runFrom,
      entries_append, entries_inl, entries_nil, List.nil_append]
    refine ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))⟩

end CampaignClass

/-! ## 5. Concrete `modelEnv` and `RplInstFinal`-typed theorems -/
section ModelEnvInstance

open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude
open ManySpend ManySpend.PublicProvider ManySpend.PublicCampaign

private abbrev RplWire := ManySpend2.AspisPublication.Publication

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)

/-- The concrete model environment at the exact types of `ManySpend.RplInst.rr_delivered_rpl_instance`:
- `verify p := verifyI D (ManySpend.RplPrem.toInput parse p)`: the exact 40-row model verifier,
  making `hver` hold by `rfl`;
- `ownProve _ _ _ _ := .done none`: matches the privacy lane's `Camp.Class` (no separate own-prover
  helper; the adversary still has full `ask`, `call`, and `submit` capabilities, and any own-prover
  reads would be charged to `b.work` anyway);
- `contextStep _ _ := ()`: the unique function `Unit → Unit → Unit`. -/
def modelEnv (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) :
    Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit
      (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint) where
  verify p := verifyI D (ManySpend.RplPrem.toInput parse p)
  ownProve _ _ _ _ := .done none
  contextStep _ _ := ()

theorem modelEnv_hver (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) :
    ∀ p, (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse).verify p =
      verifyI D (ManySpend.RplPrem.toInput parse p) :=
  fun _ => rfl

theorem modelEnv_ownProveAligned
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser) :
    OwnProveAligned
      (ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed).base
      (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse) :=
  fun _ _ _ _ _ _ h => nomatch h

theorem rpl_hCalls
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C) :
    CallsBelow b.calls C :=
  inClass_callsBelow b C hC

theorem rpl_hBudget
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (dom : Finset Bytes)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C) :
    ∀ d ∈ (ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom b.calls rest wallet).weights.map Prod.fst,
      ∀ H : Bytes → State,
        Budgeted b (entries (simJournal
          (ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
            family policy familyTyped familyValid allocation initial simInitial cost charges exposed)
          (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
          () C { d with oracle := H })) :=
  fun d _ H => inClass_budgeted_sim _ _ () b C hC d H

theorem rpl_hVerifierReads
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : ManySpend.Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (exposed : RplWire → List Bytes)
    (dom : Finset Bytes)
    (rest : ManySpend.PublicCampaign.Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)
    (D : Decoder) (parse : ManySpend2.AspisPublication.FullProofParser)
    (b : HonestCall.Budget)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (hC : InClass b C) :
    ∀ d ∈ (ManySpend.PublicCampaign.lawInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom b.calls rest wallet).weights.map Prod.fst,
      ∀ H : Bytes → State,
        readsFrom (entries (simJournal
          (ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
            family policy familyTyped familyValid allocation initial simInitial cost charges exposed)
          (modelEnv pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
          () C { d with oracle := H })) verOrigin ≤ 1111 * b.submissions :=
  fun d hd H =>
    simJournal_verOrigin_le_of_budgeted _ _ D (ManySpend.RplPrem.toInput parse)
      (modelEnv_hver pivot g base words layout tower ext terminal queryPoint foldPoint D parse)
      () C b d H
      (rpl_hBudget pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        dom rest wallet D parse b C hC d hd H)

end ModelEnvInstance
end AspisRREnv
end

#check @AspisRREnv.modelEnv
#check @AspisRREnv.modelEnv_hver
#check @AspisRREnv.modelEnv_ownProveAligned
#check @AspisRREnv.rpl_hCalls
#check @AspisRREnv.rpl_hBudget
#check @AspisRREnv.rpl_hVerifierReads
#check @AspisRREnv.adaptiveReuseCampaign_inClass
#check @AspisRREnv.adaptiveReuseCampaign_delivered_and_reuses
#print axioms AspisRREnv.modelEnv_hver
#print axioms AspisRREnv.rpl_hCalls
#print axioms AspisRREnv.rpl_hBudget
#print axioms AspisRREnv.rpl_hVerifierReads
#print axioms AspisRREnv.adaptiveReuseCampaign_inClass
#print axioms AspisRREnv.adaptiveReuseCampaign_delivered_and_reuses
