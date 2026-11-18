import AspisRR133StoppedKernel
import AspisRR26OperationalVisits

/-! Online stopping of the actual operational trace. This establishes its
execution law, not the two-run history certificate or a label probability law.
The cache-stop loss is retained explicitly. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round134
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.VisitTrace
attribute [local instance] Classical.propDecidable

variable {Tape O R : Type}
abbrev Read := VisitTrace.Origin × (Bytes × State)

inductive Exit (O : Type) where
  | finished (o : O)
  | hidden
  | cached
  deriving DecidableEq

def hiddenAt (honest shown : Nat → List State) (n : Nat)
    (origin : VisitTrace.Origin) (input : Bytes) : Prop :=
  Round133.QueryOrigin origin ∧ ∃ label, label ∈ honest n ∧
    label ∉ shown n ∧ Round56.SuppliedLabel input label

/-- Full-table cache test, including earlier private reads. No cache repair.
Only simulator parent inputs trigger this second stop. -/
def cachedParent (t : Table Bytes State) (origin : VisitTrace.Origin) (input : Bytes) : Prop :=
  origin = .simulator ∧ (∃ a b, input = Fixed.nodeAddress a b) ∧ t input ≠ none

def mapOutput {I A X Y : Type} (f : X → Y) : Program I A X → Program I A Y
  | .done o => .done (f o)
  | .ask i next => .ask i (fun a => mapOutput f (next a))

theorem map_law {I A X Y : Type} [Fintype A] [DecidableEq I]
    (f : X → Y) (p : Program I A X) (t : Table I A)
    (score : View I A Y → ℚ) :
    lazyMean (mapOutput f p) t score =
      lazyMean p t (fun r => score (r.1,f r.2)) := by
  induction p generalizing t score with
  | done o => rfl
  | ask i next ih =>
      simp only [mapOutput,lazyMean]
      cases h : t i with
      | some a => simp only [h]; exact ih a t _
      | none => simp only [h]; exact mean_congr (fun a => ih a (put t i a) _)

theorem eval_map {I A X Y : Type} (H : I → A) (f : X → Y)
    (p : Program I A X) :
    eval H (mapOutput f p) = ((eval H p).1,f (eval H p).2) := by
  induction p with
  | done o => rfl
  | ask i next ih => simp only [mapOutput,eval,ih]

/-- Full execution, preserving the origin of EVERY issued read and all answers.
Visits remain on the source tree; they issue no hash query. -/
def collect : Trace Tape O → Program Bytes State (List Read × O)
  | .done o => .done ([],o)
  | .ask origin input next => .ask input (fun a =>
      mapOutput (fun r => ((origin,input,a)::r.1,r.2)) (collect (next a)))
  | .visit _ _ _ next => collect next

/-- Attachment to the unchanged operational interpreter: exact ordinary log,
exact origin-tagged answers, exact final outcome, including rejected calls. -/
theorem collect_run (H : Bytes → State) (P : Trace Tape O) :
    eval H (collect P) = ((VisitTrace.run H P).1,
      (List.zipWith (fun origin av => (origin,av))
        (VisitTrace.run H P).2.2.1 (VisitTrace.run H P).1,
        (VisitTrace.run H P).2.1)) := by
  induction P with
  | done o => rfl
  | visit x h call next ih => exact ih
  | ask origin input next ih =>
      simp only [collect,eval,eval_map,VisitTrace.run,ih,List.zipWith_cons_cons]

/-- The triggering input is issued and retained, with its real cached/fresh
answer. Hidden takes priority when both tests hold. No suffix is executed. -/
def stopped (honest shown : Nat → List State) (t : Table Bytes State) (n : Nat) :
    Trace Tape O → Program Bytes State (List Read × Exit O)
  | .done o => .done ([],.finished o)
  | .ask origin input next => .ask input fun a =>
      if hiddenAt honest shown n origin input then .done ([(origin,input,a)],.hidden)
      else if cachedParent t origin input then .done ([(origin,input,a)],.cached)
      else mapOutput (fun r => ((origin,input,a)::r.1,r.2))
        (stopped honest shown (put t input a) (n+1) (next a))
  | .visit _ _ _ next => stopped honest shown t n next

/-- Deterministic observation of the same full execution. -/
def cut (honest shown : Nat → List State) (t : Table Bytes State) (n : Nat) :
    List Read × O → List Read × Exit O
  | ([],o) => ([],.finished o)
  | ((origin,input,a)::tail,o) =>
      if hiddenAt honest shown n origin input then ([(origin,input,a)],.hidden)
      else if cachedParent t origin input then ([(origin,input,a)],.cached)
      else let r := cut honest shown (put t input a) (n+1) (tail,o)
        ((origin,input,a)::r.1,r.2)

theorem constant_law {I A X : Type} [Fintype A] [Nonempty A] [DecidableEq I]
    (p : Program I A X) (t : Table I A) (c : ℚ) :
    lazyMean p t (fun _ => c) = c := by
  induction p generalizing t with
  | done o => rfl
  | ask i next ih => cases h : t i <;> simp [lazyMean,h,ih,mean_const]

/-- Exact stopping law under EVERY joint test of the retained tagged prefix
and exit reason. It applies directly to VisitTrace.game / experiment. -/
theorem stopping_law (honest shown : Nat → List State) (t : Table Bytes State)
    (n : Nat) (P : Trace Tape O) (score : List Read × Exit O → ℚ) :
    lazyMean (stopped honest shown t n P) t (fun r => score r.2) =
      lazyMean (collect P) t (fun r => score (cut honest shown t n r.2)) := by
  induction P generalizing t n score with
  | done o => simp [stopped,collect,lazyMean,cut]
  | visit x h call next ih => exact ih t n score
  | ask origin input next ih =>
      simp only [stopped,collect,lazyMean]
      have step (a : State) :
          lazyMean (if hiddenAt honest shown n origin input then
              .done ([(origin,input,a)],Exit.hidden)
            else if cachedParent t origin input then .done ([(origin,input,a)],Exit.cached)
            else mapOutput (fun r => ((origin,input,a)::r.1,r.2))
              (stopped honest shown (put t input a) (n+1) (next a))) (put t input a)
            (fun r => score r.2) =
          lazyMean (mapOutput (fun r => ((origin,input,a)::r.1,r.2)) (collect (next a))) (put t input a)
            (fun r => score (cut honest shown t n r.2)) := by
        rw [map_law]
        by_cases hidden : hiddenAt honest shown n origin input
        · simp only [if_pos hidden,lazyMean,cut]
          exact (constant_law _ _ _).symm
        · simp only [if_neg hidden]
          by_cases cached : cachedParent t origin input
          · simp only [if_pos cached,lazyMean,cut,if_neg hidden]
            exact (constant_law _ _ _).symm
          · simp only [if_neg cached]
            rw [map_law]
            simpa only [cut,if_neg hidden,if_neg cached] using
              ih a (put t input a) (n+1)
                (fun r => score ((origin,input,a)::r.1,r.2))
      cases hit : t input with
      | some a =>
          simp only [hit]
          have same : put t input a = t := by
            funext i; by_cases h : i = input
            · subst i; simp [put,hit]
            · simp [put,h]
          have s := step a
          -- next table is unchanged on a cache hit
          simpa only [same] using s
      | none => simp only [hit]; exact mean_congr (fun a => step a)

/-- Recursive form of the chronological window event. Inventories are the
same supplied cut-indexed inventories as Round133, not a new entropy premise. -/
def hiddenEver (honest shown : Nat → List State) (n : Nat) : List Read → Prop
  | [] => False
  | (origin,input,_)::tail => hiddenAt honest shown n origin input ∨
      hiddenEver honest shown (n+1) tail

theorem hiddenEver_iff (honest shown : Nat → List State) (n : Nat) (reads : List Read) :
    hiddenEver honest shown n reads ↔
      Round133.HiddenLabelQuery (reads.map (fun r => (r.1,r.2.1)))
        (fun i => honest (n+i)) (fun i => shown (n+i)) := by
  induction reads generalizing n with
  | nil => simp [hiddenEver,Round133.HiddenLabelQuery]
  | cons r tail ih =>
      rcases r with ⟨origin,input,a⟩
      rw [hiddenEver,ih]
      constructor
      · rintro (⟨paid,label,owned,unseen,window⟩ | hit)
        · exact ⟨0,origin,input,label,rfl,paid,by simpa using owned,
            by simpa using unseen,window⟩
        · obtain ⟨i,o,b,l,hitAt,paid,owned,unseen,window⟩ := hit
          exact ⟨i+1,o,b,l,hitAt,paid,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using owned,
            by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using unseen,window⟩
      · rintro ⟨i,o,b,l,hitAt,paid,owned,unseen,window⟩
        cases i with
        | zero =>
            have eq := Option.some.inj hitAt
            have oe := congrArg Prod.fst eq
            have be := congrArg Prod.snd eq
            dsimp at oe be
            subst o; subst b
            exact Or.inl ⟨paid,l,by simpa using owned,by simpa using unseen,window⟩
        | succ i =>
            exact Or.inr ⟨i,o,b,l,hitAt,paid,
              by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using owned,
              by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using unseen,window⟩

/-- A hidden hit in the full run is either retained or preceded by an explicit
cache stop. Discarding the second disjunct would be an unproved loss. -/
theorem cut_cover (honest shown : Nat → List State) (t : Table Bytes State)
    (n : Nat) (reads : List Read) (o : O) :
    hiddenEver honest shown n reads →
      (cut honest shown t n (reads,o)).2 = .hidden ∨
      (cut honest shown t n (reads,o)).2 = .cached := by
  induction reads generalizing t n with
  | nil => intro hit; exact False.elim hit
  | cons r tail ih =>
      rcases r with ⟨origin,input,a⟩
      intro hit
      by_cases hidden : hiddenAt honest shown n origin input
      · exact Or.inl (by simp [cut,hidden])
      · by_cases cached : cachedParent t origin input
        · exact Or.inr (by simp [cut,hidden,cached])
        · simpa only [cut,if_neg hidden,if_neg cached] using
            ih (put t input a) (n+1) (hit.resolve_left hidden)

theorem cut_hidden_sound (honest shown : Nat → List State) (t : Table Bytes State)
    (n : Nat) (reads : List Read) (o : O) :
    (cut honest shown t n (reads,o)).2 = .hidden → hiddenEver honest shown n reads := by
  induction reads generalizing t n with
  | nil => simp [cut]
  | cons r tail ih =>
      rcases r with ⟨origin,input,a⟩
      by_cases hidden : hiddenAt honest shown n origin input
      · intro _; exact Or.inl hidden
      · by_cases cached : cachedParent t origin input
        · simp [cut,hidden,cached]
        · intro hit
          exact Or.inr (ih (put t input a) (n+1)
            (by simpa only [cut,if_neg hidden,if_neg cached] using hit))

/-- Exact first-hit preservation when there was no earlier cache stop. This
condition is an explicit limit of the statement, not a discharged game fact. -/
theorem first_hit_unless_cached (honest shown : Nat → List State) (t : Table Bytes State)
    (n : Nat) (reads : List Read) (o : O)
    (survives : (cut honest shown t n (reads,o)).2 ≠ .cached) :
    hiddenEver honest shown n reads ↔ (cut honest shown t n (reads,o)).2 = .hidden := by
  exact ⟨fun hit => (cut_cover honest shown t n reads o hit).resolve_right survives,
    cut_hidden_sound honest shown t n reads o⟩

theorem output_mono {I A X : Type} [Fintype A] [DecidableEq I]
    (p : Program I A X) (t : Table I A) (f g : X → ℚ)
    (bound : ∀ x, f x ≤ g x) :
    lazyMean p t (fun r => f r.2) ≤ lazyMean p t (fun r => g r.2) := by
  induction p generalizing t with
  | done o => exact bound o
  | ask i next ih =>
      cases h : t i with
      | some a => simpa only [lazyMean,h] using ih a t
      | none => simpa only [lazyMean,h] using mean_mono (fun a => ih a (put t i a))

/-- Actual full-run window-hit mass is bounded by the stopped hidden OR cached
marker mass. This is not the requested numerical bound: the cache loss still
needs a routing certificate, and the cut inventories still need attachment. -/
theorem stopped_event_cover (honest shown : Nat → List State) (t : Table Bytes State)
    (n : Nat) (P : Trace Tape O) :
    lazyMean (collect P) t
      (fun r => if hiddenEver honest shown n r.2.1 then 1 else 0) ≤
    lazyMean (stopped honest shown t n P) t
      (fun r => if r.2.2 = .hidden ∨ r.2.2 = .cached then 1 else 0) := by
  let score : List Read × Exit O → ℚ := fun r =>
    if r.2 = .hidden ∨ r.2 = .cached then 1 else 0
  change _ ≤ lazyMean (stopped honest shown t n P) t (fun r => score r.2)
  rw [stopping_law honest shown t n P score]
  apply output_mono (collect P) t
    (fun r => if hiddenEver honest shown n r.1 then 1 else 0)
    (fun r => score (cut honest shown t n r))
  intro r
  dsimp only [score]
  by_cases hit : hiddenEver honest shown n r.1
  · rw [if_pos hit,if_pos (cut_cover honest shown t n r.1 r.2 hit)]
  · rw [if_neg hit]; split <;> norm_num

#print axioms eval_map
#print axioms collect_run
#print axioms output_mono
#print axioms stopped_event_cover
#print axioms map_law
#print axioms constant_law
#print axioms stopping_law
#print axioms hiddenEver_iff
#print axioms cut_cover
#print axioms cut_hidden_sound
#print axioms first_hit_unless_cached
end AspisRR.Round134
