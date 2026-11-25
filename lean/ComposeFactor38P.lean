import ComposeFactor37P
/- Pass 36 pivot port of lean/ComposeFactor38.lean (sha256 ccee1bc155eb5ce3): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Factor-law attachment, twenty-fifth pass.  Contents, in order:
(A) run38: a state-passing reader returning (output, cache, events) for an arbitrary labelled
    program, with run_bind38 / run_record38 and agreement with roleEval33 / positionEval33.
(D) occurrence_run38 / occurrence_split_run38: lazy-sampling law for tests of the WHOLE run
    record (so for the collision event, not only the output).
(B) the cache of a run is the labelled evaluation under hashOf38 / sourceHash35 (eval_run38,
    hash_events38, labelled38), AnswerCollision30 = CollEv38 of the events (coll_events38), and
    the whole-history hit lemma is transported to those events (hall38).
(C) independent_reader38: off CollEv38 the cache-aware reader's observation equals the call of
    independent attempts, each run on an empty cache (sim38, attempt_agree38, call_agree38).
(E) the carrier is DEFINED FROM THE ROLES (role_split33), not the typed carrier of
    ComposeArithmetic22P/24; attemptF38 is the independent-attempt model on that carrier.
(F) factor38: FactorTarget32 at PC = Unit under the all-late-allocations-available fallback;
    bad_mass38: the ideal-side bad event has the mass of the position-tape collision event.
NOT proved here: a PC-indexed family with one common (S, encode, TC, J, TR); identification of
attemptF38 with stagedAttempt32 (cOf, issued, joint decoders); records_value_instance. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeFactor38P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open PrivacyGame PrivacyGame.Chain
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- One ask of a run: its source label, its recoded address, the answer, and
whether it was a first touch of a non-shared address. -/
structure Ev38 (Addr : Type) where
  ra : Occurrence33 × Bytes
  addr : Addr
  val : State
  first : Bool

structure Res38 (Addr O : Type) where
  out : O
  cache : Cache Addr State
  evs : List (Ev38 Addr)

def cons38 {Addr O : Type} (e : Ev38 Addr) (r : Res38 Addr O) : Res38 Addr O :=
  ⟨r.out,r.cache,e :: r.evs⟩

/-- Generic reader. `draw i ra` is the fresh answer of the i-th ask; none means
the fuel ran out in front of a live ask. -/
def run38 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (draw : Nat → Occurrence33 → State) (sigma : ↥S → State) :
    Nat → Nat → Code33 O → Cache Addr State → Option (Res38 Addr O)
  | _,_,.done o,c => some ⟨o,c,[]⟩
  | 0,_,.ask _ _,_ => none
  | n+1,i,.ask ra k,c =>
    (run38 S ad draw sigma n (i+1) (k (read33 S c sigma (ad ra.2) (draw i ra.1)))
      (Function.update c (ad ra.2) (some (read33 S c sigma (ad ra.2) (draw i ra.1))))).map
      (cons38 ⟨ra,ad ra.2,read33 S c sigma (ad ra.2) (draw i ra.1),decide (ad ra.2 ∉ S ∧ c (ad ra.2) = none)⟩)

def outOr38 {Addr O : Type} (cut : O) : Option (Res38 Addr O) → O
  | none => cut
  | some r => r.out

theorem run_done38 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (draw : Nat → Occurrence33 → State) (sigma : ↥S → State) (n i : Nat) (o : O)
    (c : Cache Addr State) : run38 S ad draw sigma n i (.done o) c = some ⟨o,c,[]⟩ := by
  cases n <;> rfl

theorem run_bind38 {Addr O Z : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (draw : Nat → Occurrence33 → State) (sigma : ↥S → State) (p : Code33 O) (f : O → Code33 Z) :
    ∀ (n i : Nat) (c : Cache Addr State),
    run38 S ad draw sigma n i (bind p f) c =
      (run38 S ad draw sigma n i p c).bind (fun r =>
        (run38 S ad draw sigma (n - r.evs.length) (i + r.evs.length) (f r.out) r.cache).map
          (fun r2 => ⟨r2.out,r2.cache,r.evs ++ r2.evs⟩)) := by
  induction p with
  | done o =>
    intro n i c
    simp only [AspisV8R19.OracleProgramOps.bind,run_done38,Option.bind_some,List.length_nil,
      Nat.sub_zero,Nat.add_zero,List.nil_append]
    cases run38 S ad draw sigma n i (f o) c with
    | none => rfl
    | some r2 => rfl
  | ask ra k ih =>
    intro n i c
    cases n with
    | zero => rfl
    | succ n =>
      simp only [AspisV8R19.OracleProgramOps.bind,run38]
      rw [ih]
      cases h : run38 S ad draw sigma n (i+1) (k (read33 S c sigma (ad ra.2) (draw i ra.1)))
          (Function.update c (ad ra.2) (some (read33 S c sigma (ad ra.2) (draw i ra.1)))) with
      | none => rfl
      | some r =>
        simp only [Option.map_some,Option.bind_some,cons38,List.length_cons]
        have e1 : n + 1 - (r.evs.length + 1) = n - r.evs.length := by omega
        have e2 : i + (r.evs.length + 1) = i + 1 + r.evs.length := by omega
        rw [e1,e2]
        cases run38 S ad draw sigma (n - r.evs.length) (i + 1 + r.evs.length) (f r.out) r.cache with
        | none => rfl
        | some r2 => rfl

#print axioms run_bind38

/-- Position-indexed reader with an explicit tape. -/
def posRun38 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (sigma : ↥S → State) :
    (n : Nat) → Code33 O → Cache Addr State → (Fin n → State) → Option (Res38 Addr O)
  | _,.done o,c,_ => some ⟨o,c,[]⟩
  | 0,.ask _ _,_,_ => none
  | n+1,.ask ra k,c,u =>
    (posRun38 S ad sigma n (k (read33 S c sigma (ad ra.2) (u 0)))
      (Function.update c (ad ra.2) (some (read33 S c sigma (ad ra.2) (u 0)))) (Fin.tail u)).map
      (cons38 ⟨ra,ad ra.2,read33 S c sigma (ad ra.2) (u 0),decide (ad ra.2 ∉ S ∧ c (ad ra.2) = none)⟩)

theorem pos_run38 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (sigma : ↥S → State) (U : Nat → State) :
    ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State),
    posRun38 S ad sigma n p c (fun j : Fin n => U (i + j)) =
      run38 S ad (fun t _ => U t) sigma n i p c := by
  intro n
  induction n with
  | zero => intro i p c; cases p <;> rfl
  | succ n ih =>
    intro i p c
    cases p with
    | done o => rfl
    | ask ra k =>
      have h0 : (fun j : Fin (n+1) => U (i + j)) 0 = U i := by simp
      have ht : Fin.tail (fun j : Fin (n+1) => U (i + j)) = (fun j : Fin n => U ((i+1) + j)) := by
        funext j; simp only [Fin.tail,Fin.val_succ]; congr 1; omega
      simp only [posRun38,run38,h0,ht]
      rw [ih]

theorem out_map_cons38 {Addr O : Type} (cut : O) (e : Ev38 Addr) (r : Option (Res38 Addr O)) :
    outOr38 cut (r.map (cons38 e)) = outOr38 cut r := by
  cases r <;> rfl

theorem role_run38 {Addr R O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (cut : O)
    (rho : R → State) (sigma : ↥S → State) :
    ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State),
    roleEval33 S encode enc cut n p c rho sigma =
      outOr38 cut (run38 S encode (fun _ ra => rho (enc ra)) sigma n i p c) := by
  intro n
  induction n with
  | zero => intro i p c; cases p <;> rfl
  | succ n ih =>
    intro i p c
    cases p with
    | done o => rfl
    | ask ra k =>
      simp only [roleEval33,run38,out_map_cons38]
      exact ih _ _ _

theorem position_run38 {Addr O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (cut : O) (sigma : ↥S → State) :
    ∀ (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State),
    positionEval33 S encode cut n p c u sigma =
      outOr38 cut (posRun38 S encode sigma n p c u) := by
  intro n
  induction n with
  | zero => intro p c u; cases p <;> rfl
  | succ n ih =>
    intro p c u
    cases p with
    | done o => rfl
    | ask ra k =>
      simp only [positionEval33,posRun38,out_map_cons38]
      exact ih _ _ _

theorem run_update_unused38 {Addr R O : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R)
    (sigma : ↥S → State) (r : R) (v : State) :
    ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (rho : R → State),
    AllRoles33 (fun s => enc s ≠ r) p →
    run38 S encode (fun _ ra => (Function.update rho r v) (enc ra)) sigma n i p c =
      run38 S encode (fun _ ra => rho (enc ra)) sigma n i p c := by
  intro n
  induction n with
  | zero => intro i p c rho h; cases p <;> rfl
  | succ n ih =>
    intro i p c rho h
    cases p with
    | done o => rfl
    | ask ra k =>
      simp only [run38,Function.update_of_ne h.1]
      rw [ih _ _ _ _ (h.2 _)]

#print axioms pos_run38
#print axioms role_run38
#print axioms position_run38
#print axioms run_update_unused38

/-- Joint lazy-sampling law for the whole run record (output, cache, events):
the position-tape reader and the role reader have the same law for every test
of the complete result, in particular for the collision event. -/
theorem occurrence_run38 {Addr R O : Type} [Fintype Addr] [Fintype R]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (sigma : ↥S → State) :
    ∀ (n : Nat) (p : Code33 O) (c : Cache Addr State) (i : Nat) (linear : Linear33 p)
    (separates : ∀ r ∈ roles33 p, ∀ s ∈ roles33 p, enc r = enc s → r = s)
    (T : Option (Res38 Addr O) → ℚ),
    average (fun u : Fin n → State => T (posRun38 S encode sigma n p c u)) =
      average (fun rho : R → State => T (run38 S encode (fun _ ra => rho (enc ra)) sigma n i p c)) := by
  intro n
  induction n with
  | zero => intro p c i linear separates T; cases p <;> simp only [posRun38,run38,average_const]
  | succ n ih =>
    intro p c i linear separates T
    cases p with
    | done o => simp only [posRun38,run38,average_const]
    | ask ra k =>
      have sep (b : State) : ∀ r ∈ roles33 (k b), ∀ s ∈ roles33 (k b), enc r = enc s → r = s :=
        fun r hr s hs he => separates r (roles_child33 ra k b hr) s (roles_child33 ra k b hs) he
      have unused (b : State) : AllRoles33 (fun r => enc r ≠ enc ra.1) (k b) := by
        apply all_mono33 _ (all_and33 _ ((roles_all33 (.ask ra k)).2 b) (linear b).1)
        intro r hr he
        exact hr.2 (separates r hr.1 ra.1 (roles_all33 (.ask ra k)).1 he)
      rw [average_tape_succ]
      simp only [posRun38,Fin.cons_zero,Fin.tail_cons,run38]
      by_cases hs : encode ra.2 ∈ S
      · have rd (b : State) : read33 S c sigma (encode ra.2) b = sigma ⟨encode ra.2,hs⟩ := by
          simp [read33,hs]
        simp only [rd,average_const]
        exact ih _ _ (i+1) (linear _).2 (sep _)
          (fun o => T (o.map (cons38 ⟨ra,encode ra.2,sigma ⟨encode ra.2,hs⟩,
            decide (encode ra.2 ∉ S ∧ c (encode ra.2) = none)⟩)))
      · cases hc : c (encode ra.2) with
        | some b0 =>
          have rd (b : State) : read33 S c sigma (encode ra.2) b = b0 := by
            simp [read33,hs,hc]
          simp only [rd,average_const]
          exact ih _ _ (i+1) (linear _).2 (sep _)
            (fun o => T (o.map (cons38 _)))
        | none =>
          have rd (b : State) : read33 S c sigma (encode ra.2) b = b := by
            simp [read33,hs,hc]
          have flag : decide (encode ra.2 ∉ S ∧ True) = true := by simp [hs]
          simp only [rd,flag]
          have hr := average_read (enc ra.1)
            (fun b rho => T ((run38 S encode (fun _ ra => rho (enc ra)) sigma n (i+1) (k b)
              (Function.update c (encode ra.2) (some b))).map
              (cons38 ⟨ra,encode ra.2,b,true⟩))) (by
                intro b rho v
                rw [run_update_unused38 S encode enc sigma (enc ra.1) v n _ _ _ rho (unused b)])
          calc
            _ = average (fun b : State => average (fun rho : R → State =>
                T ((run38 S encode (fun _ ra => rho (enc ra)) sigma n (i+1) (k b)
                  (Function.update c (encode ra.2) (some b))).map (cons38 ⟨ra,encode ra.2,b,true⟩)))) := by
              apply congrArg average
              funext b
              exact ih _ _ (i+1) (linear b).2 (sep b)
                (fun o => T (o.map (cons38 ⟨ra,encode ra.2,b,true⟩)))
            _ = _ := hr.symm

#print axioms occurrence_run38

theorem occurrence_split_run38 {Addr R X O : Type} [Fintype Addr] [Fintype R] [Fintype X]
    (S : Finset Addr) (encode : Bytes → Addr) (enc : Occurrence33 → R) (e : _root_.Equiv (R → State) X)
    (sigma : ↥S → State) (n : Nat) (p : Code33 O) (c : Cache Addr State) (linear : Linear33 p)
    (separates : ∀ r ∈ roles33 p, ∀ s ∈ roles33 p, enc r = enc s → r = s)
    (T : Option (Res38 Addr O) → ℚ) :
    average (fun u : Fin n → State => T (posRun38 S encode sigma n p c u)) =
      average (fun t : X => T (run38 S encode (fun _ ra => e.symm t (enc ra)) sigma n 0 p c)) := by
  calc
    _ = average (fun rho : R → State => T (run38 S encode (fun _ ra => rho (enc ra)) sigma n 0 p c)) :=
      occurrence_run38 S encode enc sigma n p c 0 linear separates T
    _ = average (fun rho : R → State =>
        T (run38 S encode (fun _ ra => e.symm (e rho) (enc ra)) sigma n 0 p c)) := by
      apply congrArg average
      funext rho
      rw [e.symm_apply_apply]
    _ = _ := average_equiv e (fun t => T (run38 S encode (fun _ ra => e.symm t (enc ra)) sigma n 0 p c))

#print axioms occurrence_split_run38

section Generic
variable {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
  (draw : Nat → Occurrence33 → State) (sigma : ↥S → State)

def bAt38 (i : Nat) (c : Cache Addr State) (ra : Occurrence33 × Bytes) : State :=
  read33 S c sigma (ad ra.2) (draw i ra.1)

def cAt38 (i : Nat) (c : Cache Addr State) (ra : Occurrence33 × Bytes) : Cache Addr State :=
  Function.update c (ad ra.2) (some (bAt38 S ad draw sigma i c ra))

def evAt38 (i : Nat) (c : Cache Addr State) (ra : Occurrence33 × Bytes) : Ev38 Addr :=
  ⟨ra,ad ra.2,bAt38 S ad draw sigma i c ra,decide (ad ra.2 ∉ S ∧ c (ad ra.2) = none)⟩

theorem run_ask38 (n i : Nat) (ra : Occurrence33 × Bytes) (k : State → Code33 O)
    (c : Cache Addr State) :
    run38 S ad draw sigma (n+1) i (.ask ra k) c =
      (run38 S ad draw sigma n (i+1) (k (bAt38 S ad draw sigma i c ra))
        (cAt38 S ad draw sigma i c ra)).map (cons38 (evAt38 S ad draw sigma i c ra)) := rfl

theorem run_ask_some38 {n i : Nat} {ra : Occurrence33 × Bytes} {k : State → Code33 O}
    {c : Cache Addr State} {r : Res38 Addr O}
    (h : run38 S ad draw sigma (n+1) i (.ask ra k) c = some r) :
    ∃ r', run38 S ad draw sigma n (i+1) (k (bAt38 S ad draw sigma i c ra))
        (cAt38 S ad draw sigma i c ra) = some r' ∧ r = cons38 (evAt38 S ad draw sigma i c ra) r' := by
  rw [run_ask38] at h
  cases h' : run38 S ad draw sigma n (i+1) (k (bAt38 S ad draw sigma i c ra))
      (cAt38 S ad draw sigma i c ra) with
  | none => rw [h'] at h; simp at h
  | some r' => rw [h'] at h; exact ⟨r',rfl,(Option.some.inj h).symm⟩

theorem run_done_some38 {n i : Nat} {o : O} {c : Cache Addr State} {r : Res38 Addr O}
    (h : run38 S ad draw sigma n i (.done o) c = some r) : r = ⟨o,c,[]⟩ := by
  rw [run_done38] at h
  exact (Option.some.inj h).symm

theorem evs_addr38 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    run38 S ad draw sigma n i p c = some r → ∀ e ∈ r.evs, e.addr = ad e.ra.2 := by
  intro n
  induction n with
  | zero =>
    intro i p c r h e he
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at he; simp at he
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h e he
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at he; simp at he
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      simp only [cons38,List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact ih _ _ _ _ hr' e he

theorem cache_mono38 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    SharedCache25 S sigma c → run38 S ad draw sigma n i p c = some r →
    ∀ a v, c a = some v → r.cache a = some v := by
  intro n
  induction n with
  | zero =>
    intro i p c r hc h a v hv
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; exact hv
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r hc h a v hv
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; exact hv
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      have hc' : SharedCache25 S sigma (cAt38 S ad draw sigma i c ra) :=
        shared_cache_update25 S sigma c hc _ _ (by intro ha; simp [bAt38,read33,ha])
      apply ih _ _ _ _ hc' hr'
      by_cases he : a = ad ra.2
      · subst he
        have hb : bAt38 S ad draw sigma i c ra = v := by
          unfold bAt38 read33
          by_cases ha : ad ra.2 ∈ S
          · simp only [ha,↓reduceDIte]; exact (hc _ ha v hv).symm
          · simp only [ha,↓reduceDIte,hv,Option.getD_some]
        simp only [cAt38,Function.update_self,hb]
      · simp only [cAt38,Function.update_of_ne he]; exact hv

theorem cache_events38 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    SharedCache25 S sigma c → run38 S ad draw sigma n i p c = some r →
    ∀ e ∈ r.evs, r.cache e.addr = some e.val := by
  intro n
  induction n with
  | zero =>
    intro i p c r hc h e he
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at he; simp at he
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r hc h e he
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at he; simp at he
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      have hc' : SharedCache25 S sigma (cAt38 S ad draw sigma i c ra) :=
        shared_cache_update25 S sigma c hc _ _ (by intro ha; simp [bAt38,read33,ha])
      simp only [cons38,List.mem_cons] at he
      rcases he with rfl | he
      · exact cache_mono38 S ad draw sigma _ _ _ _ r' hc' hr' _ _
          (by simp [cAt38,evAt38])
      · exact ih _ _ _ _ hc' hr' e he

theorem cache_support38 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    run38 S ad draw sigma n i p c = some r →
    ∀ a v, r.cache a = some v → c a = some v ∨ ∃ e ∈ r.evs, e.addr = a := by
  intro n
  induction n with
  | zero =>
    intro i p c r h a v hv
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at hv ⊢; exact Or.inl hv
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h a v hv
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at hv ⊢; exact Or.inl hv
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      rcases ih _ _ _ _ hr' a v hv with h1 | ⟨e,he,hea⟩
      · by_cases hae : a = ad ra.2
        · subst hae; exact Or.inr ⟨evAt38 S ad draw sigma i c ra,by simp [cons38],rfl⟩
        · simp only [cAt38,Function.update_of_ne hae] at h1; exact Or.inl h1
      · exact Or.inr ⟨e,by simp [cons38,he],hea⟩

end Generic

#print axioms evs_addr38
#print axioms cache_mono38
#print axioms cache_events38
#print axioms cache_support38

section Generic2
variable {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
  (draw : Nat → Occurrence33 → State) (sigma : ↥S → State)

/-- A run is the labelled evaluation under any hash that matches its answers. -/
theorem eval_run38 (H : Hash) : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    run38 S ad draw sigma n i p c = some r → (∀ e ∈ r.evs, H e.ra.2 = e.val) →
    eval (nativeLabelHash36s H) p = (r.evs.map (fun e => (e.ra,e.val)),r.out) := by
  intro n
  induction n with
  | zero =>
    intro i p c r h hH
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; simp [eval]
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h hH
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; simp [eval]
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      have hb : H ra.2 = bAt38 S ad draw sigma i c ra :=
        hH (evAt38 S ad draw sigma i c ra) (by simp [cons38])
      have tail := ih _ _ _ _ hr' (fun e he => hH e (by simp [cons38,he]))
      have hL : nativeLabelHash36s H ra = bAt38 S ad draw sigma i c ra := hb
      simp only [eval,hL]
      rw [tail]
      simp [cons38,evAt38]

/-- Replaying the answers of a run as a position tape. -/
theorem run_replay38 (U : Nat → State) : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State)
    (r : Res38 Addr O), run38 S ad draw sigma n i p c = some r →
    (∀ j e, r.evs[j]? = some e → U (i + j) = e.val) →
    run38 S ad (fun t _ => U t) sigma n i p c = some r := by
  intro n
  induction n with
  | zero =>
    intro i p c r h hU
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; rfl
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h hU
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; rfl
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      have h0 := hU 0 (evAt38 S ad draw sigma i c ra) (by simp [cons38])
      have hb : bAt38 S ad (fun t _ => U t) sigma i c ra = bAt38 S ad draw sigma i c ra := by
        unfold bAt38 at h0 ⊢
        unfold read33
        by_cases ha : ad ra.2 ∈ S
        · simp only [ha,↓reduceDIte]
        · cases hc : c (ad ra.2) with
          | none => simpa [ha,hc,read33,evAt38,bAt38] using h0
          | some v => simp [ha,hc]
      have hc' : cAt38 S ad (fun t _ => U t) sigma i c ra = cAt38 S ad draw sigma i c ra := by
        simp only [cAt38,hb]
      have he' : evAt38 S ad (fun t _ => U t) sigma i c ra = evAt38 S ad draw sigma i c ra := by
        simp only [evAt38,hb]
      rw [run_ask38,hb,hc',he']
      rw [ih _ _ _ _ hr' (fun j e hj => by
        have := hU (j+1) e (by simpa [cons38] using hj)
        simpa [Nat.add_assoc,Nat.add_comm 1 j,Nat.add_left_comm] using this)]
      rfl

theorem run_congr38 {R : Type} (enc : Occurrence33 → R) (rho rho' : R → State) :
    ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State),
    AllRoles33 (fun r => rho (enc r) = rho' (enc r)) p →
    run38 S ad (fun _ ra => rho (enc ra)) sigma n i p c =
      run38 S ad (fun _ ra => rho' (enc ra)) sigma n i p c := by
  intro n
  induction n with
  | zero => intro i p c h; cases p <;> rfl
  | succ n ih =>
    intro i p c h
    cases p with
    | done o => rfl
    | ask ra k =>
      have hb : bAt38 S ad (fun _ ra => rho (enc ra)) sigma i c ra =
          bAt38 S ad (fun _ ra => rho' (enc ra)) sigma i c ra := by
        simp only [bAt38,h.1]
      rw [run_ask38,run_ask38,hb]
      simp only [cAt38,evAt38,hb]
      rw [ih _ _ _ (h.2 _)]

/-- Fuel never runs out when every consistent oracle run fits. -/
theorem run_none38 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State),
    SharedCache25 S sigma c → run38 S ad draw sigma n i p c = none →
    ∃ H : Addr → State, ((∀ a v, c a = some v → H a = v) ∧ (∀ a (ha : a ∈ S), H a = sigma ⟨a,ha⟩)) ∧
      n < (eval (fun x => H (ad x.2)) p).1.length := by
  intro n
  induction n with
  | zero =>
    intro i p c hc h
    cases p with
    | done o => simp [run38] at h
    | ask ra k =>
      refine ⟨fun a => (c a).getD (if ha : a ∈ S then sigma ⟨a,ha⟩ else zero),⟨?_,?_⟩,?_⟩
      · intro a v hv; simp [hv]
      · intro a ha
        cases hca : c a with
        | none => simp [ha,hca]
        | some b => beta_reduce; rw [hca]; exact hc a ha b hca
      · simp [eval]
  | succ n ih =>
    intro i p c hc h
    cases p with
    | done o => simp [run38] at h
    | ask ra k =>
      rw [run_ask38] at h
      have h' : run38 S ad draw sigma n (i+1) (k (bAt38 S ad draw sigma i c ra))
          (cAt38 S ad draw sigma i c ra) = none := by
        cases hh : run38 S ad draw sigma n (i+1) (k (bAt38 S ad draw sigma i c ra))
          (cAt38 S ad draw sigma i c ra) with
        | none => rfl
        | some r' => rw [hh] at h; simp at h
      have hc' : SharedCache25 S sigma (cAt38 S ad draw sigma i c ra) :=
        shared_cache_update25 S sigma c hc _ _ (by intro ha; simp [bAt38,read33,ha])
      obtain ⟨H,⟨h1,h2⟩,h3⟩ := ih _ _ _ hc' h'
      have hHb : H (ad ra.2) = bAt38 S ad draw sigma i c ra := h1 _ _ (by simp [cAt38])
      refine ⟨H,⟨?_,h2⟩,?_⟩
      · intro a v hv
        apply h1
        by_cases he : a = ad ra.2
        · subst he
          have hb : bAt38 S ad draw sigma i c ra = v := by
            unfold bAt38 read33
            by_cases ha : ad ra.2 ∈ S
            · simp only [ha,↓reduceDIte]; exact (hc _ ha v hv).symm
            · simp only [ha,↓reduceDIte,hv,Option.getD_some]
          simp only [cAt38,Function.update_self,hb]
        · simp only [cAt38,Function.update_of_ne he]; exact hv
      · simp only [eval,hHb]
        simp only [List.length_cons]
        omega

theorem run_total38 (n i : Nat) (p : Code33 O) (c : Cache Addr State) (hc : SharedCache25 S sigma c)
    (bound : ∀ H : Addr → State, (eval (fun x => H (ad x.2)) p).1.length ≤ n) :
    ∃ r, run38 S ad draw sigma n i p c = some r := by
  cases h : run38 S ad draw sigma n i p c with
  | some r => exact ⟨r,rfl⟩
  | none =>
    obtain ⟨H,_,hlt⟩ := run_none38 S ad draw sigma n i p c hc h
    exact absurd (bound H) (by omega)

end Generic2

#print axioms eval_run38
#print axioms run_replay38
#print axioms run_congr38
#print axioms run_total38

section Generic3
variable {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
  (draw : Nat → Occurrence33 → State) (sigma : ↥S → State)

def Clean38 (c c' : Cache Addr State) (es : List (Ev38 Addr)) : Prop :=
  ∀ e ∈ es, e.addr ∈ S ∨ c e.addr = none ∨ c' e.addr ≠ none

theorem bAt_eq38 (i : Nat) (c c' : Cache Addr State) (ra : Occurrence33 × Bytes)
    (hsub : ∀ a v, c' a = some v → c a = some v)
    (hcl : ad ra.2 ∈ S ∨ c (ad ra.2) = none ∨ c' (ad ra.2) ≠ none) :
    bAt38 S ad draw sigma i c' ra = bAt38 S ad draw sigma i c ra ∧
      decide (ad ra.2 ∉ S ∧ c' (ad ra.2) = none) = decide (ad ra.2 ∉ S ∧ c (ad ra.2) = none) := by
  unfold bAt38 read33
  by_cases ha : ad ra.2 ∈ S
  · simp [ha]
  · cases h0 : c (ad ra.2) with
    | none =>
      have h1 : c' (ad ra.2) = none := by
        cases h2 : c' (ad ra.2) with
        | none => rfl
        | some v => have := hsub _ _ h2; rw [h0] at this; cases this
      simp [ha,h0,h1]
    | some v =>
      have h1 : c' (ad ra.2) = some v := by
        cases h2 : c' (ad ra.2) with
        | none =>
          rcases hcl with h | h | h
          · exact absurd h ha
          · rw [h0] at h; cases h
          · exact absurd h2 h
        | some v' => have := hsub _ _ h2; rw [h0] at this; exact congrArg some (Option.some.inj this).symm
      simp [ha,h0,h1]

/-- Simulation: dropping cache entries that the run never meaningfully hits leaves
output and events unchanged. -/
theorem sim38 : ∀ (n i : Nat) (p : Code33 O) (c c' : Cache Addr State) (r : Res38 Addr O),
    SharedCache25 S sigma c → SharedCache25 S sigma c' → (∀ a v, c' a = some v → c a = some v) →
    run38 S ad draw sigma n i p c = some r → Clean38 S c c' r.evs →
    ∃ r', run38 S ad draw sigma n i p c' = some r' ∧ r'.out = r.out ∧ r'.evs = r.evs ∧
      (∀ a v, r'.cache a = some v → r.cache a = some v) := by
  intro n
  induction n with
  | zero =>
    intro i p c c' r hc hc' hs h hcl
    cases p with
    | done o =>
      rw [run_done_some38 S ad draw sigma h]
      exact ⟨⟨o,c',[]⟩,run_done38 S ad draw sigma _ _ _ _,rfl,rfl,hs⟩
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c c' r hc hc' hs h hcl
    cases p with
    | done o =>
      rw [run_done_some38 S ad draw sigma h]
      exact ⟨⟨o,c',[]⟩,run_done38 S ad draw sigma _ _ _ _,rfl,rfl,hs⟩
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      have hcl0 : ad ra.2 ∈ S ∨ c (ad ra.2) = none ∨ c' (ad ra.2) ≠ none :=
        hcl (evAt38 S ad draw sigma i c ra) (by simp [cons38])
      obtain ⟨hb,hf⟩ := bAt_eq38 S ad draw sigma i c c' ra hs hcl0
      have hcu : SharedCache25 S sigma (cAt38 S ad draw sigma i c ra) :=
        shared_cache_update25 S sigma c hc _ _ (by intro ha; simp [bAt38,read33,ha])
      have hcu' : SharedCache25 S sigma (cAt38 S ad draw sigma i c' ra) :=
        shared_cache_update25 S sigma c' hc' _ _ (by intro ha; simp [bAt38,read33,ha])
      have hsu : ∀ a v, cAt38 S ad draw sigma i c' ra a = some v → cAt38 S ad draw sigma i c ra a = some v := by
        intro a v hv
        by_cases he : a = ad ra.2
        · subst he
          simp only [cAt38,Function.update_self] at hv ⊢
          rw [← hb]; exact hv
        · simp only [cAt38,Function.update_of_ne he] at hv ⊢; exact hs a v hv
      have hclu : Clean38 S (cAt38 S ad draw sigma i c ra) (cAt38 S ad draw sigma i c' ra) r'.evs := by
        intro e he
        have h1 := hcl e (by simp [cons38,he])
        rcases h1 with h1 | h1 | h1
        · exact Or.inl h1
        · by_cases hea : e.addr = ad ra.2
          · right; right; rw [hea]; simp [cAt38]
          · right; left; simp only [cAt38,Function.update_of_ne hea]; exact h1
        · right; right
          by_cases hea : e.addr = ad ra.2
          · rw [hea]; simp [cAt38]
          · simp only [cAt38,Function.update_of_ne hea]; exact h1
      obtain ⟨r'',hr'',ho,he,hca⟩ := ih _ _ _ _ _ hcu hcu' hsu hr' hclu
      refine ⟨cons38 (evAt38 S ad draw sigma i c ra) r'',?_,ho,?_,hca⟩
      · rw [run_ask38,hb,hr'']
        have : evAt38 S ad draw sigma i c' ra = evAt38 S ad draw sigma i c ra := by
          simp only [evAt38,hb,hf]
        rw [this]; rfl
      · simp only [cons38,he]

theorem run_record38 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State),
    run38 S ad draw sigma n i (record33 p) c =
      (run38 S ad draw sigma n i p c).map
        (fun r => ⟨(r.evs.map (fun e => (e.ra.2,e.val)),r.out),r.cache,r.evs⟩) := by
  intro n i p
  induction p generalizing n i with
  | done o => intro c; rw [record33]; simp only [run_done38]; rfl
  | ask ra k ih =>
    intro c
    cases n with
    | zero => rfl
    | succ n =>
      rw [record33,run_ask38,run_ask38]
      simp only [run_bind38,ih]
      cases h : run38 S ad draw sigma n (i+1) (k (bAt38 S ad draw sigma i c ra))
          (cAt38 S ad draw sigma i c ra) with
      | none => rfl
      | some r' =>
        simp only [Option.map_some,Option.bind_some,run_done38,cons38,List.append_nil,List.map_cons]
        rfl

end Generic3

#print axioms sim38
#print axioms run_record38

section Tape
variable {Addr O Z : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)

theorem pos_ask_some38 {n : Nat} {ra : Occurrence33 × Bytes} {k : State → Code33 O}
    {c : Cache Addr State} {u : Fin (n+1) → State} {r : Res38 Addr O}
    (h : posRun38 S ad sigma (n+1) (.ask ra k) c u = some r) :
    ∃ r', posRun38 S ad sigma n (k (read33 S c sigma (ad ra.2) (u 0)))
        (Function.update c (ad ra.2) (some (read33 S c sigma (ad ra.2) (u 0)))) (Fin.tail u) = some r' ∧
      r = cons38 ⟨ra,ad ra.2,read33 S c sigma (ad ra.2) (u 0),
        decide (ad ra.2 ∉ S ∧ c (ad ra.2) = none)⟩ r' := by
  simp only [posRun38] at h
  cases h' : posRun38 S ad sigma n (k (read33 S c sigma (ad ra.2) (u 0)))
      (Function.update c (ad ra.2) (some (read33 S c sigma (ad ra.2) (u 0)))) (Fin.tail u) with
  | none => rw [h'] at h; simp at h
  | some r' => rw [h'] at h; exact ⟨r',rfl,(Option.some.inj h).symm⟩

theorem tape_done38 (encode : Bytes → Addr) (observe : O → Z) (cut : Z) :
    ∀ (n : Nat) (o : O) (c : Cache Addr State) (u : Fin n → State),
    (tapeEval29 S encode observe cut n (.done o) c u sigma).cache = c ∧
      (tapeEval29 S encode observe cut n (.done o) c u sigma).output = observe o := by
  intro n
  induction n with
  | zero => intro o c u; simp [tapeEval29,ComposeP.tapeEval]
  | succ n ih =>
    intro o c u
    simp only [tapeEval29,ComposeP.tapeEval]
    exact ih o c (Fin.tail u)

theorem tape_run38 (observe : O → Z) (cut : Z) :
    ∀ (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (r : Res38 Addr O),
    posRun38 S ad sigma n p c u = some r →
    (tapeEval29 S ad observe cut n (erase33 p) c u sigma).cache = r.cache ∧
      (tapeEval29 S ad observe cut n (erase33 p) c u sigma).output = observe r.out := by
  intro n
  induction n with
  | zero =>
    intro p c u r h
    cases p with
    | done o =>
      simp only [posRun38,Option.some.injEq] at h
      subst h
      simp [erase33,tapeEval29,ComposeP.tapeEval]
    | ask ra k => simp [posRun38] at h
  | succ n ih =>
    intro p c u r h
    cases p with
    | done o =>
      simp only [posRun38,Option.some.injEq] at h
      subst h
      exact tape_done38 S sigma ad observe cut (n+1) o c u
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := pos_ask_some38 S ad sigma h
      have t := ih _ _ _ _ hr'
      simp only [erase33,tapeEval29,ComposeP.tapeEval,mode29,
        show Mode.cache ≠ .renew from (by intro h; cases h),ite_false]
      exact t

def touchAt38 (evs : List (Ev38 Addr)) (i : Nat) : Option Addr :=
  (evs[i]?).bind (fun e => if e.first = true then some e.addr else none)

theorem ft_done38 (encode : Bytes → Addr) (observe : O → Z) (cut : Z) :
    ∀ (n : Nat) (o : O) (c : Cache Addr State) (u : Fin n → State) (i : Fin n),
    firstTouches30 S (observationTree29 encode observe cut n (.done o)) c u sigma i = none := by
  intro n
  induction n with
  | zero => intro o c u i; exact Fin.elim0 i
  | succ n ih =>
    intro o c u i
    simp only [observationTree29,ComposeP.toTree,firstTouches30]
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa [observationTree29] using ih o c (Fin.tail u) j

theorem touch_run38 (encode : Bytes → Addr) (observe : O → Z) (cut : Z) :
    ∀ (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (r : Res38 Addr O),
    posRun38 S encode sigma n p c u = some r →
    ∀ i : Fin n, firstTouches30 S (observationTree29 encode observe cut n (erase33 p)) c u sigma i =
        touchAt38 r.evs i.val ∧
      ∀ e, r.evs[i.val]? = some e → e.first = true → u i = e.val := by
  intro n
  induction n with
  | zero => intro p c u r h i; exact Fin.elim0 i
  | succ n ih =>
    intro p c u r h i
    cases p with
    | done o =>
      simp only [posRun38,Option.some.injEq] at h
      subst h
      refine ⟨?_,by simp⟩
      simp only [erase33,observationTree29,ComposeP.toTree,firstTouches30]
      cases i using Fin.cases with
      | zero => simp [touchAt38]
      | succ j =>
        simpa [touchAt38,observationTree29] using ft_done38 S sigma encode observe cut n o c (Fin.tail u) j
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := pos_ask_some38 S encode sigma h
      have tail := ih _ _ _ _ hr'
      simp only [read33] at tail
      simp only [erase33,observationTree29,ComposeP.toTree,firstTouches30,mode29]
      cases i using Fin.cases with
      | zero =>
        refine ⟨?_,?_⟩
        · simp only [Fin.cons_zero,touchAt38,cons38,Fin.val_zero,List.getElem?_cons_zero,Option.bind_some]
          by_cases h1 : encode ra.2 ∉ S ∧ c (encode ra.2) = none <;> simp [h1]
        · intro e he hf
          simp only [cons38,Fin.val_zero,List.getElem?_cons_zero,Option.some.injEq] at he
          subst he
          have hf' := of_decide_eq_true hf
          have ha : encode ra.2 ∉ S := hf'.1
          simp [read33,ha,hf'.2]
      | succ j =>
        obtain ⟨t1,t2⟩ := tail j
        refine ⟨?_,?_⟩
        · simp only [Fin.cons_succ,touchAt38,cons38,Fin.val_succ,List.getElem?_cons_succ]
          simpa [touchAt38,observationTree29] using t1
        · intro e he hf
          simpa [cons38,Fin.val_succ,Fin.tail] using t2 e (by simpa [cons38] using he) hf

end Tape

#print axioms tape_run38
#print axioms touch_run38

section Coll
variable {Addr O Z : Type} [Fintype Addr] (S : Finset Addr) (sigma : ↥S → State)

def CollEv38 (kfn : Addr → Option WholeKind30) (evs : List (Ev38 Addr)) : Prop :=
  ∃ (i j : Nat) (ei ej : Ev38 Addr), i < j ∧ evs[i]? = some ei ∧ evs[j]? = some ej ∧
    ei.first = true ∧ ej.first = true ∧ ei.addr ≠ ej.addr ∧
    (kfn ei.addr).isSome = true ∧ (kfn ej.addr).isSome = true ∧ ei.val = ej.val

theorem pos_length38 (ad : Bytes → Addr) :
    ∀ (n : Nat) (p : Code33 O) (c : Cache Addr State) (u : Fin n → State) (r : Res38 Addr O),
    posRun38 S ad sigma n p c u = some r → r.evs.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro p c u r h
    cases p with
    | done o => simp only [posRun38,Option.some.injEq] at h; subst h; simp
    | ask ra k => simp [posRun38] at h
  | succ n ih =>
    intro p c u r h
    cases p with
    | done o => simp only [posRun38,Option.some.injEq] at h; subst h; simp
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := pos_ask_some38 S ad sigma h
      have := ih _ _ _ _ hr'
      simp only [cons38,List.length_cons]; omega

theorem touchAt_some38 (evs : List (Ev38 Addr)) (i : Nat) (a : Addr) :
    touchAt38 evs i = some a ↔ ∃ e, evs[i]? = some e ∧ e.first = true ∧ e.addr = a := by
  unfold touchAt38
  cases h : evs[i]? with
  | none => simp
  | some e =>
    by_cases hf : e.first = true
    · simp [hf]
    · simp [hf]

theorem coll_events38 (encode : Bytes → Addr) (observe : O → Z) (cut : Z) (kfn : Addr → Option WholeKind30)
    (n : Nat) (p : Code33 O) (u : Fin n → State) (r : Res38 Addr O)
    (h : posRun38 S encode sigma n p (fun _ => none) u = some r) :
    AnswerCollision30 S (observationTree29 encode observe cut n (erase33 p)) sigma
      (fun u i => (firstTouches30 S (observationTree29 encode observe cut n (erase33 p))
        (fun _ => none) u sigma i).bind kfn) u ↔ CollEv38 kfn r.evs := by
  have touch := touch_run38 S sigma encode observe cut n p (fun _ => none) u r h
  constructor
  · rintro ⟨i,j,a,b,ki,kj,hij,hab,hi,hj,ki',kj',huv⟩
    obtain ⟨ti,vi⟩ := touch i
    obtain ⟨tj,vj⟩ := touch j
    rw [hi] at ti
    rw [hj] at tj
    obtain ⟨ei,hei,hfi,hai⟩ := (touchAt_some38 _ _ _).mp ti.symm
    obtain ⟨ej,hej,hfj,haj⟩ := (touchAt_some38 _ _ _).mp tj.symm
    refine ⟨i.val,j.val,ei,ej,hij,hei,hej,hfi,hfj,?_,?_,?_,?_⟩
    · rw [hai,haj]; exact hab
    · simp only [hi,Option.bind_some] at ki'; rw [hai,ki']; rfl
    · simp only [hj,Option.bind_some] at kj'; rw [haj,kj']; rfl
    · rw [← vi ei hei hfi,← vj ej hej hfj]; exact huv
  · rintro ⟨i,j,ei,ej,hij,hei,hej,hfi,hfj,hne,hki,hkj,hv⟩
    have li : i < n := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hei).1 (pos_length38 S sigma encode n p _ u r h)
    have lj : j < n := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hej).1 (pos_length38 S sigma encode n p _ u r h)
    obtain ⟨ti,vi⟩ := touch ⟨i,li⟩
    obtain ⟨tj,vj⟩ := touch ⟨j,lj⟩
    have fi : firstTouches30 S (observationTree29 encode observe cut n (erase33 p)) (fun _ => none) u sigma ⟨i,li⟩ = some ei.addr :=
      ti.trans ((touchAt_some38 _ _ _).mpr ⟨ei,hei,hfi,rfl⟩)
    have fj : firstTouches30 S (observationTree29 encode observe cut n (erase33 p)) (fun _ => none) u sigma ⟨j,lj⟩ = some ej.addr :=
      tj.trans ((touchAt_some38 _ _ _).mpr ⟨ej,hej,hfj,rfl⟩)
    obtain ⟨ki,hki'⟩ := Option.isSome_iff_exists.mp hki
    obtain ⟨kj,hkj'⟩ := Option.isSome_iff_exists.mp hkj
    refine ⟨⟨i,li⟩,⟨j,lj⟩,ei.addr,ej.addr,ki,kj,hij,hne,fi,fj,?_,?_,?_⟩
    · simp only [fi,Option.bind_some,hki']
    · simp only [fj,Option.bind_some,hkj']
    · rw [vi ei hei hfi,vj ej hej hfj]; exact hv

end Coll

#print axioms coll_events38

section Source
variable {C D : Type} (s : CallInputs21 C D) (store : Store)

abbrev AdS38 := ↥(sourceAddresses35 s store)

def enc38 : Bytes → AdS38 s store :=
  ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store)

def cut38 : CallResult21 := ⟨store,.exhausted,[]⟩

def kfn38 (a : AdS38 s store) : Option WholeKind30 :=
  wholeKind35 (kindOf35 s.publicInput.pubBytes.length a.val)

theorem enc_inj38 (b b' : Bytes) (hb : b ∈ sourceAddresses35 s store) (hb' : b' ∈ sourceAddresses35 s store)
    (h : enc38 s store b = enc38 s store b') : b = b' := by
  unfold enc38 ComposeP.recode at h
  simp only [dite_eq_left hb,dite_eq_left hb'] at h
  exact congrArg Subtype.val h

theorem erase_honest38 : erase33 (guarded33 s store) = honestCallGuarded21 s store := by
  rw [erase_guarded33,guarded_fallback32]

theorem guarded_bound38 (H : AdS38 s store → State) :
    (eval (fun x => H (enc38 s store x.2)) (guarded33 s store)).1.length ≤ 28427056 := by
  have e := erase_eval36s (fun b => H (enc38 s store b)) (guarded33 s store)
  rw [erase_honest38] at e
  have l := congrArg (fun z => z.1.length) e
  simp only [List.length_map] at l
  have b := honestCallGuarded_slots21 (fun b => H (enc38 s store b)) s store
  exact l ▸ b

theorem guarded_total38 (draw : Nat → Occurrence33 → State) (sigma : ↥(sourceShared35 s store) → State) :
    ∃ g, run38 (sourceShared35 s store) (enc38 s store) draw sigma 28427056 0 (guarded33 s store)
      (fun _ => none) = some g :=
  run_total38 _ _ draw sigma _ _ _ _ (by intro a ha b hb; cases hb) (guarded_bound38 s store)

variable (sigma : ↥(sourceShared35 s store) → State)

/-- The position tape that replays the answers of a run. -/
def replay38 (g : Res38 (AdS38 s store) CallResult21) : Fin 28427056 → State :=
  fun j => (g.evs[j.val]?).elim zero Ev38.val

theorem replay_pos38 (draw : Nat → Occurrence33 → State) (g : Res38 (AdS38 s store) CallResult21)
    (hg : run38 (sourceShared35 s store) (enc38 s store) draw sigma 28427056 0 (guarded33 s store)
      (fun _ => none) = some g) :
    posRun38 (sourceShared35 s store) (enc38 s store) sigma 28427056 (guarded33 s store)
      (fun _ => none) (replay38 s store g) = some g := by
  have rr := run_replay38 (sourceShared35 s store) (enc38 s store) draw sigma
    (fun t => (g.evs[t]?).elim zero Ev38.val) _ _ _ _ _ hg (by
      intro j e he; simp [he])
  rw [← rr,← pos_run38 (sourceShared35 s store) (enc38 s store) sigma
    (fun t => (g.evs[t]?).elim zero Ev38.val) 28427056 0 (guarded33 s store) (fun _ => none)]
  congr 1
  funext j
  simp [replay38]

theorem hash_cache38 (u : Fin 28427056 → State) (g : Res38 (AdS38 s store) CallResult21)
    (hp : posRun38 (sourceShared35 s store) (enc38 s store) sigma 28427056 (guarded33 s store)
      (fun _ => none) u = some g) (b : Bytes) :
    sourceHash35 s store (cut38 store) u sigma b =
      (g.cache (enc38 s store b)).getD
        (if ha : enc38 s store b ∈ sourceShared35 s store then sigma ⟨enc38 s store b,ha⟩ else zero) := by
  have tc := (tape_run38 (sourceShared35 s store) (enc38 s store) sigma id (cut38 store) _ _ _ _ _ hp).1
  rw [erase_honest38] at tc
  unfold sourceHash35 firstTouchHash29
  simp only [PrivacyGame.Chain.complete]
  simp only [enc38] at tc ⊢
  rw [tc]
  by_cases ha : ComposeP.recode (sourceAddresses35 s store) (sourceAnchor35 s store) b ∈ sourceShared35 s store <;>
    simp [ha]

theorem hash_events38 (draw : Nat → Occurrence33 → State) (g : Res38 (AdS38 s store) CallResult21)
    (hg : run38 (sourceShared35 s store) (enc38 s store) draw sigma 28427056 0 (guarded33 s store)
      (fun _ => none) = some g) (e : Ev38 (AdS38 s store)) (he : e ∈ g.evs) :
    sourceHash35 s store (cut38 store) (replay38 s store g) sigma e.ra.2 = e.val := by
  rw [hash_cache38 s store sigma _ g (replay_pos38 s store sigma draw g hg)]
  have ev := cache_events38 (sourceShared35 s store) (enc38 s store) draw sigma _ _ _ _ g
    (by intro a ha b hb; cases hb) hg e he
  have ad := evs_addr38 (sourceShared35 s store) (enc38 s store) draw sigma _ _ _ _ g hg e he
  rw [← ad,ev]
  rfl

end Source

section Source2
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  (draw : Nat → Occurrence33 → State) (g : Res38 (AdS38 s store) CallResult21)
  (hg : run38 (sourceShared35 s store) (enc38 s store) draw sigma 28427056 0 (guarded33 s store)
      (fun _ => none) = some g)

include draw hg

theorem labelled38 :
    eval (nativeLabelHash36s (sourceHash35 s store (cut38 store) (replay38 s store g) sigma))
      (guarded33 s store) = (g.evs.map (fun e => (e.ra,e.val)),g.out) :=
  eval_run38 (sourceShared35 s store) (enc38 s store) draw sigma _ 28427056 0 (guarded33 s store)
    (fun _ => none) g hg (fun e he => hash_events38 s store sigma draw g hg e he)

theorem bad38 : sourceBad35 s store (cut38 store) (replay38 s store g) sigma ↔
    CollEv38 (kfn38 s store) g.evs := by
  unfold sourceBad35
  have h := coll_events38 (sourceShared35 s store) sigma (enc38 s store) id (cut38 store) (kfn38 s store)
    28427056 (guarded33 s store) (replay38 s store g) g (replay_pos38 s store sigma draw g hg)
  rw [erase_honest38] at h
  simp only [enc38] at h
  exact h

theorem cover38 (e : Ev38 (AdS38 s store)) (he : e ∈ g.evs) : e.ra.2 ∈ sourceAddresses35 s store := by
  have mem : (e.ra,e.val) ∈ (eval (nativeLabelHash36s (sourceHash35 s store (cut38 store)
      (replay38 s store g) sigma)) (guarded33 s store)).1 := by
    rw [labelled38 s store sigma draw g hg]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  have rd := labelled_source_read36s _ s store _ mem
  exact source_cover35 s store (eval_address35 28427056 (honestCallGuarded21 s store) _
    (honestCallGuarded_slots21 _ s store) _ rd)

theorem hall38 (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (safe : ¬ CollEv38 (kfn38 s store) g.evs)
    (e0 e : Ev38 (AdS38 s store)) (h0 : e0 ∈ g.evs) (h1 : e ∈ g.evs) (same : e0.addr = e.addr) :
    Intended36s s e0.ra.1 e.ra.1 := by
  have safe' : ¬ sourceBad35 s store (cut38 store) (replay38 s store g) sigma :=
    fun h => safe ((bad38 s store sigma draw g hg).mp h)
  have a0 := evs_addr38 (sourceShared35 s store) (enc38 s store) draw sigma _ _ _ _ g hg e0 h0
  have a1 := evs_addr38 (sourceShared35 s store) (enc38 s store) draw sigma _ _ _ _ g hg e h1
  have bytes : e0.ra.2 = e.ra.2 :=
    enc_inj38 s store _ _ (cover38 s store sigma draw g hg e0 h0) (cover38 s store sigma draw g hg e h1)
      (by rw [← a0,← a1]; exact same)
  have mem (x : Ev38 (AdS38 s store)) (hx : x ∈ g.evs) :
      (x.ra,x.val) ∈ (eval (nativeLabelHash36s (sourceHash35 s store (cut38 store)
      (replay38 s store g) sigma)) (guarded33 s store)).1 := by
    rw [labelled38 s store sigma draw g hg]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  exact source_whole_history_hit36s s store (cut38 store) (replay38 s store g) sigma guard precheck c2width
    safe' (e0.ra,e0.val) (e.ra,e.val) (mem e0 h0) (mem e h1) bytes

end Source2

#print axioms hall38

section Asks

def AllAsks38 {O : Type} (P : Occurrence33 × Bytes → Prop) : Code33 O → Prop
  | .done _ => True
  | .ask ra k => P ra ∧ ∀ v, AllAsks38 P (k v)

theorem all_asks_bind38 {O Z : Type} (P : Occurrence33 × Bytes → Prop) (p : Code33 O)
    (f : O → Code33 Z) (hp : AllAsks38 P p) (hf : ∀ o, AllAsks38 P (f o)) :
    AllAsks38 P (bind p f) := by
  induction p with
  | done o => exact hf o
  | ask ra k ih => exact ⟨hp.1,fun v => ih v (hp.2 v)⟩

theorem all_asks_record38 {O : Type} (P : Occurrence33 × Bytes → Prop) (p : Code33 O)
    (h : AllAsks38 P p) : AllAsks38 P (record33 p) := by
  induction p with
  | done _ => trivial
  | ask ra k ih => exact ⟨h.1,fun v => all_asks_bind38 _ _ _ (ih v (h.2 v)) (fun _ => trivial)⟩

theorem all_asks_roles38 {O : Type} (P : Occurrence33 × Bytes → Prop) (Q : Occurrence33 → Prop)
    (hq : ∀ ra, Q ra.1 → P ra) (p : Code33 O) (h : AllRoles33 Q p) : AllAsks38 P p := by
  induction p with
  | done _ => trivial
  | ask ra k ih => exact ⟨hq ra h.1,fun v => ih v (h.2 v)⟩

theorem run_asks38 {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (draw : Nat → Occurrence33 → State) (sigma : ↥S → State) (P : Occurrence33 × Bytes → Prop) :
    ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    run38 S ad draw sigma n i p c = some r → AllAsks38 P p → ∀ e ∈ r.evs, P e.ra := by
  intro n
  induction n with
  | zero =>
    intro i p c r h hp e he
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at he; simp at he
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h hp e he
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at he; simp at he
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      simp only [cons38,List.mem_cons] at he
      rcases he with rfl | he
      · exact hp.1
      · exact ih _ _ _ _ hr' (hp.2 _) e he

def AskOK38 {C D : Type} (s : CallInputs21 C D) (k : Nat) (ra : Occurrence33 × Bytes) : Prop :=
  ra.1.1 = k ∧ (ra.1.2.1 = .statement → ra.2 = s.publicInput.pubBytes) ∧
    (ra.1.2.1 = .precommit → ∃ sec, getSecrets (s.data k).coins (s.data k).available = .ok sec)

theorem askok_rank38 {C D : Type} (s : CallInputs21 C D) (k : Nat) (lo hi : Nat) (hlo : 2 ≤ lo) :
    ∀ ra : Occurrence33 × Bytes, (ra.1.1 = k ∧ lo ≤ blockRank33 ra.1.2.1 ∧ blockRank33 ra.1.2.1 ≤ hi) →
      AskOK38 s k ra := by
  intro ra h
  refine ⟨h.1,?_,?_⟩
  · intro hb; have := h.2.1; rw [hb] at this; simp [blockRank33] at this; omega
  · intro hb; have := h.2.1; rw [hb] at this; simp [blockRank33] at this; omega

theorem prelude_asks38 {C D : Type} (s : CallInputs21 C D) (k : Nat) (st : Store) :
    AllAsks38 (AskOK38 s k) (prelude33 k ⟨s.publicInput,(attemptData7 (backbone21 s).data k st).variant⟩
      (attemptData7 (backbone21 s).data k st).witness (attemptData7 (backbone21 s).data k st).coins
      (attemptData7 (backbone21 s).data k st).encoder (attemptData7 (backbone21 s).data k st).available
      (attemptData7 (backbone21 s).data k st).store) := by
  unfold prelude33
  cases hs : getSecrets (attemptData7 (backbone21 s).data k st).coins
      (attemptData7 (backbone21 s).data k st).available with
  | error os => trivial
  | ok sec =>
    apply all_asks_bind38
    · simp only [askAll,mark33,AllAsks38]
      unfold AskOK38
      refine ⟨⟨rfl,fun _ => rfl,fun h => ?_⟩,fun _ => trivial⟩
      cases h
    · intro pv
      apply all_asks_bind38
      · simp only [askAll,mark33,AllAsks38]
        unfold AskOK38
        refine ⟨⟨rfl,fun h => ?_,fun _ => ⟨sec,hs⟩⟩,fun _ => trivial⟩
        cases h
      · intro bv
        cases hr : reserve (answerAt pv 0) sec.nonce (attemptData7 (backbone21 s).data k st).store with
        | none => trivial
        | some ns =>
          simp only [hr]
          apply all_asks_bind38
          · exact all_asks_roles38 _ _ (askok_rank38 s k 2 8 (le_refl 2)) _
              (material_bounds33 _ _ _ _ _ _).1
          · intro r; trivial

theorem attempt_asks38 {C D : Type} (s : CallInputs21 C D) (k : Nat) (st : Store) :
    AllAsks38 (AskOK38 s k) (attempt33 s k st) := by
  unfold attempt33
  apply all_asks_bind38
  · exact all_asks_record38 _ _ (prelude_asks38 s k st)
  · intro r
    apply all_asks_bind38
    · exact all_asks_record38 _ _ (all_asks_roles38 _ _ (askok_rank38 s k 9 11 (by omega)) _
        (afterPrelude_bounds33 _ _ _ _ _ _ _ _ _ _ _).1)
    · intro q; trivial

end Asks

#print axioms attempt_asks38

section AttemptOut
variable {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
  (draw : Nat → Occurrence33 → State) (sigma : ↥S → State)

theorem run_shared38 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    SharedCache25 S sigma c → run38 S ad draw sigma n i p c = some r → SharedCache25 S sigma r.cache := by
  intro n
  induction n with
  | zero =>
    intro i p c r hc h
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; exact hc
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r hc h
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; exact hc
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      have hc' : SharedCache25 S sigma (cAt38 S ad draw sigma i c ra) :=
        shared_cache_update25 S sigma c hc _ _ (by intro ha; simp [bAt38,read33,ha])
      exact ih _ _ _ r' hc' hr'

def hashOf38 (r : Res38 Addr O) : Hash :=
  fun b => (r.cache (ad b)).getD (if ha : ad b ∈ S then sigma ⟨ad b,ha⟩ else zero)

theorem eval_hashOf38 (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O)
    (hc : SharedCache25 S sigma c) (h : run38 S ad draw sigma n i p c = some r) :
    eval (nativeLabelHash36s (hashOf38 S ad sigma r)) p = (r.evs.map (fun e => (e.ra,e.val)),r.out) := by
  apply eval_run38 S ad draw sigma _ n i p c r h
  intro e he
  have ev := cache_events38 S ad draw sigma n i p c r hc h e he
  have a := evs_addr38 S ad draw sigma n i p c r h e he
  simp only [hashOf38]
  rw [← a,ev]
  rfl

theorem hashOf_shared38 (r : Res38 Addr O) (hr : SharedCache25 S sigma r.cache) (b : Bytes)
    (hb : ad b ∈ S) : hashOf38 S ad sigma r b = sigma ⟨ad b,hb⟩ := by
  unfold hashOf38
  cases h : r.cache (ad b) with
  | none => simp only [Option.getD_none,hb,dite_true]
  | some v => exact hr _ hb v h

end AttemptOut

section AttemptOut2
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)

theorem anchor_mem38 : sourceAnchor35 s store ∈ sourceShared35 s store := Finset.mem_singleton_self _

def dig38 : State := sigma ⟨sourceAnchor35 s store,anchor_mem38 s store⟩

theorem enc_pub38 : enc38 s store s.publicInput.pubBytes = sourceAnchor35 s store := by
  have mem : s.publicInput.pubBytes ∈ sourceAddresses35 s store := Finset.mem_insert_self _ _
  unfold enc38 ComposeP.recode
  simp only [mem,dite_true]
  rfl

def nextStore38 (dig : State) (k : Nat) (st : Store) : Store :=
  match getSecrets (s.data k).coins (s.data k).available with
  | .error _ => st
  | .ok sec => match reserve dig sec.nonce st with
    | none => st
    | some ns => ns

def stAt38 (dig : State) : Nat → Store
  | 0 => store
  | k+1 => nextStore38 s dig k (stAt38 dig k)

def Reserved38 (k : Nat) (st : Store) : Prop :=
  ∃ sec, getSecrets (s.data k).coins (s.data k).available = .ok sec ∧ ∃ old ∈ st, old.2 = sec.nonce

theorem reserve_none38 (d n : State) (st : Store) (h : ∃ old ∈ st, old.2 = n) : reserve d n st = none := by
  simp only [reserve,h,ite_true]

theorem attempt_out38 (draw : Nat → Occurrence33 → State) (n i k : Nat) (st : Store)
    (c : Cache (AdS38 s store) State) (A : Res38 (AdS38 s store) AttemptResult21)
    (hc : SharedCache25 (sourceShared35 s store) sigma c)
    (h : run38 (sourceShared35 s store) (enc38 s store) draw sigma n i (attempt33 s k st) c = some A) :
    A.out = (eval (hashOf38 (sourceShared35 s store) (enc38 s store) sigma A) (attemptCode21 s k st)).2 ∧
    A.out.store = nextStore38 s (dig38 s store sigma) k st := by
  have ev := eval_hashOf38 (sourceShared35 s store) (enc38 s store) draw sigma n i _ c A hc h
  have nat := labelled_attempt_native36s (hashOf38 (sourceShared35 s store) (enc38 s store) sigma A) s k st
  rw [ev] at nat
  have e1 : (eval (hashOf38 (sourceShared35 s store) (enc38 s store) sigma A) (attemptCode21 s k st)).2 = A.out := by
    rw [nat]
  refine ⟨e1.symm,?_⟩
  rw [← e1,attempt_store37]
  have anchor : hashOf38 (sourceShared35 s store) (enc38 s store) sigma A s.publicInput.pubBytes =
      dig38 s store sigma := by
    have hs := hashOf_shared38 (sourceShared35 s store) (enc38 s store) sigma A
      (run_shared38 _ _ draw sigma _ _ _ _ _ hc h) s.publicInput.pubBytes (by rw [enc_pub38]; exact anchor_mem38 s store)
    rw [hs]
    simp only [dig38,enc_pub38]
  unfold nextStore38
  cases getSecrets (s.data k).coins (s.data k).available with
  | error os => rfl
  | ok sec =>
    simp only [answer,ExtraFrame.address,anchor]
    rfl

theorem outcome_reserved38 (k : Nat) (st : Store) (H : Hash) (r : Reserved38 s k st) :
    (eval H (attemptCode21 s k st)).2 = ⟨st,.terminal .reservation⟩ := by
  obtain ⟨sec,ok,old,mem,eq⟩ := r
  have reserved' : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce st = none :=
    reserve_none38 _ _ _ ⟨old,mem,eq⟩
  have reserved : reserve (answer H (ExtraFrame.statement s.publicInput.pubBytes)) sec.nonce
      (attemptData7 (backbone21 s).data k st).store = none := reserved'
  have pre := reservation_prelude37 H (attemptData7 (backbone21 s).data k st) s.publicInput sec ok reserved
  have out : (eval H (attemptCode21 s k st)).2.outcome = .terminal .reservation := by
    have := attempt_prelude_rejected31 H s k st .reservation (by
      rw [preludeProgram14m,preludeCode_eval]; simp only [finiteResult]; rw [pre.2]; simp [finiteOutcome])
    exact this
  have store : (eval H (attemptCode21 s k st)).2.store = st := by
    rw [attempt_store37]
    simp only [ok,reserved']
  cases hh : (eval H (attemptCode21 s k st)).2 with
  | mk a b => rw [hh] at out store; simp only at out store; rw [out,store]

end AttemptOut2

#print axioms attempt_out38
#print axioms outcome_reserved38

section Piece1
variable {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr) (sigma : ↥S → State)

theorem run_index38 (ρ : Occurrence33 → State) :
    ∀ (n i j : Nat) (p : Code33 O) (c : Cache Addr State),
    run38 S ad (fun _ ra => ρ ra) sigma n i p c = run38 S ad (fun _ ra => ρ ra) sigma n j p c := by
  intro n
  induction n with
  | zero => intro i j p c; cases p <;> rfl
  | succ n ih =>
    intro i j p c
    cases p with
    | done o => rfl
    | ask ra k =>
      rw [run_ask38,run_ask38]
      simp only [bAt38,cAt38,evAt38]
      rw [ih (i+1) (j+1)]

theorem run_fuel38 (draw : Nat → Occurrence33 → State) :
    ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    run38 S ad draw sigma n i p c = some r → ∀ m, n ≤ m → run38 S ad draw sigma m i p c = some r := by
  intro n
  induction n with
  | zero =>
    intro i p c r h m hm
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; exact run_done38 S ad draw sigma _ _ _ _
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h m hm
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h]; exact run_done38 S ad draw sigma _ _ _ _
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      cases m with
      | zero => omega
      | succ m =>
        rw [run_ask38,ih _ _ _ _ hr' m (by omega)]
        rfl

end Piece1

theorem site_stmt38 (b : Block33) (i : Nat) (h : site33 b i = .statement) : b = .statement := by
  cases b <;> simp [site33,saltSite33,treeSite33,prefixSite33,openingSite33] at h ⊢ <;> split_ifs at h <;> simp at h

theorem site_prec38 (b : Block33) (i : Nat) (h : site33 b i = .precommit) : b = .precommit := by
  cases b <;> simp [site33,saltSite33,treeSite33,prefixSite33,openingSite33] at h ⊢ <;> split_ifs at h <;> simp at h

section Nonces
variable {C D : Type} (s : CallInputs21 C D)

def NonceInv38 (k : Nat) (st : Store) : Prop :=
  ∀ j, j < k → ∀ sec, getSecrets (s.data j).coins (s.data j).available = .ok sec →
    sec.nonce ∈ st.map Prod.snd

theorem next_mono38 (dig : State) (k : Nat) (st : Store) (x : State) (hx : x ∈ st.map Prod.snd) :
    x ∈ (nextStore38 s dig k st).map Prod.snd := by
  unfold nextStore38
  cases hs : getSecrets (s.data k).coins (s.data k).available with
  | error os => exact hx
  | ok sec =>
    dsimp only
    cases hr : reserve dig sec.nonce st with
    | none => exact hx
    | some ns =>
      have hr' := hr
      simp only [reserve] at hr'
      split at hr'
      · cases hr'
      · cases hr'
        show x ∈ List.map Prod.snd (st ++ [(dig,sec.nonce)])
        simp only [List.map_append]
        exact List.mem_append_left _ hx

theorem next_self38 (dig : State) (k : Nat) (st : Store) (sec : Secrets)
    (ok : getSecrets (s.data k).coins (s.data k).available = .ok sec) :
    sec.nonce ∈ (nextStore38 s dig k st).map Prod.snd := by
  unfold nextStore38
  rw [ok]
  dsimp only
  cases hr : reserve dig sec.nonce st with
  | none =>
    simp only [reserve] at hr
    split at hr
    · rename_i h
      obtain ⟨old,mem,eq⟩ := h
      exact List.mem_map.mpr ⟨old,mem,eq⟩
    · cases hr
  | some ns =>
    simp only [reserve] at hr
    split at hr
    · cases hr
    · cases hr; simp

theorem nonce_next38 (dig : State) (k : Nat) (st : Store) (inv : NonceInv38 s k st) :
    NonceInv38 s (k+1) (nextStore38 s dig k st) := by
  intro j hj sec ok
  by_cases hjk : j < k
  · exact next_mono38 s dig k st _ (inv j hjk sec ok)
  · have : j = k := by omega
    subst this
    exact next_self38 s dig j st sec ok

end Nonces

#print axioms run_fuel38
#print axioms site_stmt38
#print axioms site_prec38
#print axioms nonce_next38

section Agree
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  (ρ : Occurrence33 → State)

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-- The global role run of the guarded call and the premises under which it is analysed. -/
structure Glob38 where
  g : Res38 (AdS38 s store) CallResult21
  hg : run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma 28427056 0 (guarded33 s store)
    (fun _ => none) = some g
  guard : sourcePublicCheck s.publicInput = true
  precheck : publicPrecheck21 s = true
  c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128
  safe : ¬ CollEv38 (kfn38 s store) g.evs

variable {s store sigma ρ}

def InvC38 (G : Glob38 s store sigma ρ) (c : Cache (AdS38 s store) State) (k : Nat) : Prop :=
  ∀ a v, c a = some v → ∃ e0 ∈ G.g.evs, e0.addr = a ∧ e0.ra.1.1 < k ∧ AskOK38 s e0.ra.1.1 e0.ra

theorem attempt_bound38 (k : Nat) (st : Store) (H : AdS38 s store → State) :
    (eval (fun x => H (enc38 s store x.2)) (attempt33 s k st)).1.length ≤ 28427056 := by
  have e := erase_eval36s (fun b => H (enc38 s store b)) (attempt33 s k st)
  rw [erase_attempt33] at e
  have l := congrArg (fun z => z.1.length) e
  simp only [List.length_map] at l
  have b := attempt_slots21 (fun b => H (enc38 s store b)) s k st
  have : (eval (fun b => H (enc38 s store b)) (attemptCode21 s k st)).1.length ≤ 28427056 := by omega
  exact l ▸ this

def iaRun38 (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
    (ρ : Occurrence33 → State) (k : Nat) (st : Store) :=
  run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma 28427056 0 (attempt33 s k st) (fun _ => none)

theorem ia_total38 (k : Nat) (st : Store) : ∃ r, iaRun38 s store sigma ρ k st = some r :=
  run_total38 _ _ _ sigma _ _ _ _ (by intro a ha b hb; cases hb) (attempt_bound38 k st)

theorem attempt_agree38 (G : Glob38 s store sigma ρ) (fuel i k : Nat) (hfuel : fuel ≤ 28427056)
    (st : Store) (c : Cache (AdS38 s store) State) (A : Res38 (AdS38 s store) AttemptResult21)
    (hc : SharedCache25 (sourceShared35 s store) sigma c) (hn : NonceInv38 s k st)
    (hinv : InvC38 G c k) (hsub : ∀ e ∈ A.evs, e ∈ G.g.evs)
    (hA : run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma fuel i (attempt33 s k st) c = some A) :
    ∃ r, iaRun38 s store sigma ρ k st = some r ∧ r.out = A.out := by
  by_cases hR : Reserved38 s k st
  · obtain ⟨r,hr⟩ := ia_total38 (s := s) (store := store) (sigma := sigma) (ρ := ρ) k st
    refine ⟨r,hr,?_⟩
    have h1 := (attempt_out38 s store sigma (DR ρ) _ _ k st c A hc hA).1
    have h2 := (attempt_out38 s store sigma (DR ρ) _ _ k st (fun _ => none) r (by intro a ha b hb; cases hb) hr).1
    rw [h1,h2,outcome_reserved38 s k st _ hR,outcome_reserved38 s k st _ hR]
  · have hclean : Clean38 (sourceShared35 s store) c (fun _ => none) A.evs := by
      intro e he
      by_cases hS : e.addr ∈ sourceShared35 s store
      · exact Or.inl hS
      by_cases hc0 : c e.addr = none
      · exact Or.inr (Or.inl hc0)
      exfalso
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hc0
      obtain ⟨e0,he0,hadr,hlt,hok0⟩ := hinv _ _ hv
      have he' : e ∈ G.g.evs := hsub e he
      have hint := hall38 s store sigma (DR ρ) G.g G.hg G.guard G.precheck G.c2width G.safe e0 e he0 he' hadr
      have hokk : AskOK38 s k e.ra :=
        run_asks38 _ _ _ sigma (AskOK38 s k) fuel i _ c A hA (attempt_asks38 s k st) e he
      unfold Intended36s IntendedSite36s callSite36s at hint
      rcases hint with h1 | ⟨hs0,hs1⟩ | ⟨hp0,hp1,hcoin⟩
      · have := congrArg Prod.fst h1
        simp only at this
        have := hokk.1
        omega
      · have hb := site_stmt38 _ _ hs1
        have hr2 := hokk.2.1 hb
        have ad := evs_addr38 _ _ _ sigma _ _ _ _ G.g G.hg e he'
        apply hS
        rw [ad,hr2,enc_pub38]
        exact anchor_mem38 s store
      · have hb0 := site_prec38 _ _ hp0
        have hb1 := site_prec38 _ _ hp1
        obtain ⟨sec0,ok0⟩ := hok0.2.2 hb0
        obtain ⟨seck,okk⟩ := hokk.2.2 hb1
        have ek : e.ra.1.1 = k := hokk.1
        have hcoin' : (s.data e0.ra.1.1).coins.1 = (s.data e.ra.1.1).coins.1 := hcoin
        rw [ek] at hcoin'
        have n0 := get_secrets_nonce36s _ _ _ ok0
        have nk := get_secrets_nonce36s _ _ _ okk
        have mem := hn _ hlt sec0 ok0
        apply hR
        refine ⟨seck,okk,?_⟩
        obtain ⟨old,hold,heq⟩ := List.mem_map.mp mem
        exact ⟨old,hold,by rw [heq,n0,nk]; exact hcoin'⟩
    obtain ⟨r',hr',ho,_,_⟩ := sim38 _ _ _ sigma fuel i _ c (fun _ => none) A hc
      (by intro a ha b hb; cases hb) (by intro a v hv; cases hv) hA hclean
    refine ⟨r',?_,ho⟩
    unfold iaRun38
    rw [run_index38 _ _ sigma ρ fuel i 0] at hr'
    exact run_fuel38 _ _ sigma _ _ _ _ _ _ hr' _ hfuel

end Agree

#print axioms attempt_agree38

section CallAgree
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  (ρ : Occurrence33 → State)

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

theorem call_step38 {Addr : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
    (draw : Nat → Occurrence33 → State) (sigma' : ↥S → State) (n k fuel i : Nat) (st : Store)
    (c : Cache Addr State) (g' : Res38 Addr CallResult21)
    (h : run38 S ad draw sigma' fuel i (call33 s (n+1) k st) c = some g') :
    ∃ A, run38 S ad draw sigma' fuel i (attempt33 s k st) c = some A ∧
      (match A.out.outcome with
       | .refused _ => ∃ T, run38 S ad draw sigma' (fuel - A.evs.length) (i + A.evs.length)
            (call33 s n (k+1) A.out.store) A.cache = some T ∧
            g'.out = prependAttempt21 k (A.evs.map (fun e => (e.ra.2,e.val))) A.out T.out ∧
            g'.evs = A.evs ++ T.evs
       | _ => g'.out = terminalCall21 k (A.evs.map (fun e => (e.ra.2,e.val))) A.out ∧ g'.evs = A.evs) := by
  rw [call33,run_bind38,run_record38] at h
  cases hA : run38 S ad draw sigma' fuel i (attempt33 s k st) c with
  | none => rw [hA] at h; simp at h
  | some A =>
    rw [hA] at h
    refine ⟨A,rfl,?_⟩
    simp only [Option.map_some,Option.bind_some] at h
    cases hout : A.out.outcome with
    | refused why =>
      simp only [hout] at h
      rw [run_bind38] at h
      cases hT : run38 S ad draw sigma' (fuel - A.evs.length) (i + A.evs.length)
          (call33 s n (k+1) A.out.store) A.cache with
      | none => rw [hT] at h; simp at h
      | some T =>
        rw [hT] at h
        simp only [Option.map_some,Option.bind_some,run_done38,List.length_nil] at h
        simp only [Option.some.injEq] at h
        refine ⟨T,rfl,?_,?_⟩ <;> rw [← h]
        all_goals simp
    | terminal why =>
      simp only [hout,run_done38,Option.map_some] at h
      simp only [Option.some.injEq] at h
      rw [← h]; exact ⟨rfl,by simp⟩
    | published p =>
      simp only [hout,run_done38,Option.map_some] at h
      simp only [Option.some.injEq] at h
      rw [← h]; exact ⟨rfl,by simp⟩

end CallAgree

#print axioms call_step38

section CallAgree2
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

def iaOut38 (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
    (ρ : Occurrence33 → State) (k : Nat) (st : Store) : AttemptResult21 :=
  match iaRun38 s store sigma ρ k st with
  | some r => r.out
  | none => ⟨st,.refused .maskExhausted⟩

def att31 (publish : PVSim.Causal.Publication → Pi) (r : AttemptResult21) : Outcome31 Pi :=
  match r.outcome with
  | .refused _ => .inr none
  | .terminal why => .inl why
  | .published p => .inr (some (publish p))

def iaModel38 (publish : PVSim.Causal.Publication → Pi) (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (ρ : Occurrence33 → State) : Nat → Unit → Outcome31 Pi :=
  fun k _ => att31 publish (iaOut38 s store sigma ρ k (stAt38 s store (dig38 s store sigma) k))

def modelAt38 (k : Nat) {n : Nat} : CallLawPivot.Publication (Outcome31 Pi) n → Observation31 Pi
  | none => .inr none
  | some (_,.inl tag) => .inl tag
  | some (_,.inr none) => .inr none
  | some (i,.inr (some p)) => if h : k + i.val < CallLawPivot.K then .inr (some (⟨k+i.val,h⟩,p)) else .inr none

theorem modelAt_succ38 (k n : Nat) (z : CallLawPivot.Publication (Outcome31 Pi) n) :
    modelAt38 k (z.map (fun z => (z.1.succ,z.2))) = modelAt38 (k+1) z := by
  cases z with
  | none => rfl
  | some z =>
    obtain ⟨i,o⟩ := z
    cases o with
    | inl tag => rfl
    | inr o =>
      cases o with
      | none => rfl
      | some p =>
        simp only [Option.map_some,modelAt38,Fin.val_succ]
        have e : k + (i.val + 1) = k + 1 + i.val := by omega
        simp only [e]

theorem modelAt_zero38 (z : CallLawPivot.Publication (Outcome31 Pi) CallLawPivot.K) :
    modelAt38 0 z = modelOutput31 z := by
  cases z with
  | none => rfl
  | some z =>
    obtain ⟨i,o⟩ := z
    cases o with
    | inl tag => rfl
    | inr o =>
      cases o with
      | none => rfl
      | some p => simp [modelAt38,modelOutput31,i.isLt]

end CallAgree2

#print axioms modelAt_succ38
#print axioms modelAt_zero38

section CallAgree3
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

theorem call_agree38 (G : Glob38 s store sigma ρ) (publish : PVSim.Causal.Publication → Pi) :
    ∀ (n k : Nat) (st : Store) (c : Cache (AdS38 s store) State) (i fuel : Nat)
      (g' : Res38 (AdS38 s store) CallResult21),
    k + n = 8 → fuel ≤ 28427056 →
    run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma fuel i (call33 s n k st) c = some g' →
    SharedCache25 (sourceShared35 s store) sigma c → st = stAt38 s store (dig38 s store sigma) k →
    NonceInv38 s k st → InvC38 G c k → (∀ e ∈ g'.evs, e ∈ G.g.evs) →
    sourceOutput31 publish g'.out =
      modelAt38 k (call31 (iaModel38 publish s store sigma ρ) retry31 n k (fun _ => ())) := by
  intro n
  induction n with
  | zero =>
    intro k st c i fuel g' hk hf h hc hst hn hinv hsub
    rw [call33] at h
    rw [run_done_some38 _ _ _ sigma h]
    rfl
  | succ n ih =>
    intro k st c i fuel g' hk hf h hc hst hn hinv hsub
    obtain ⟨A,hA,hrest⟩ := call_step38 s _ _ _ sigma n k fuel i st c g' h
    have hsubA : ∀ e ∈ A.evs, e ∈ G.g.evs := by
      intro e he
      apply hsub
      cases hout : A.out.outcome with
      | refused why =>
        rw [hout] at hrest
        obtain ⟨T,_,_,hev⟩ := hrest
        rw [hev]; exact List.mem_append_left _ he
      | terminal why => rw [hout] at hrest; rw [hrest.2]; exact he
      | published p => rw [hout] at hrest; rw [hrest.2]; exact he
    obtain ⟨r,hr,hro⟩ := attempt_agree38 G fuel i k hf st c A hc hn hinv hsubA hA
    have hia : iaOut38 s store sigma ρ k st = A.out := by
      unfold iaOut38; rw [hr]; exact hro
    have hmodel : iaModel38 publish s store sigma ρ k () = att31 publish A.out := by
      unfold iaModel38; rw [← hst,hia]
    have hAo := attempt_out38 s store sigma (DR ρ) _ _ k st c A hc hA
    have hsh : SharedCache25 (sourceShared35 s store) sigma A.cache :=
      run_shared38 _ _ _ sigma _ _ _ _ _ hc hA
    have hokk (e : Ev38 (AdS38 s store)) (he : e ∈ A.evs) : AskOK38 s k e.ra :=
      run_asks38 _ _ _ sigma (AskOK38 s k) fuel i _ c A hA (attempt_asks38 s k st) e he
    cases hout : A.out.outcome with
    | refused why =>
      rw [hout] at hrest
      obtain ⟨T,hT,hgo,hge⟩ := hrest
      have hnext : A.out.store = stAt38 s store (dig38 s store sigma) (k+1) := by
        rw [hAo.2,hst]; rfl
      have hnon : NonceInv38 s (k+1) A.out.store := by
        rw [hAo.2]; exact nonce_next38 s _ k st hn
      have hinv' : InvC38 G A.cache (k+1) := by
        intro a v hv
        rcases cache_support38 _ _ _ sigma _ _ _ _ A hA a v hv with h1 | ⟨e,he,hea⟩
        · obtain ⟨e0,he0,h0a,hlt,hok⟩ := hinv a v h1
          exact ⟨e0,he0,h0a,by omega,hok⟩
        · have hk' := hokk e he
          exact ⟨e,hsubA e he,hea,by have := hk'.1; omega,by rw [hk'.1]; exact hk'⟩
      have ihT := ih (k+1) A.out.store A.cache (i + A.evs.length) (fuel - A.evs.length) T
        (by omega) (by omega) hT hsh hnext hnon hinv'
        (fun e he => hsub e (by rw [hge]; exact List.mem_append_right _ he))
      have hf : iaModel38 publish s store sigma ρ k () = (Sum.inr none : Outcome31 Pi) := by
        rw [hmodel]; unfold att31; rw [hout]
      rw [hgo]
      unfold call31
      rw [hf,if_pos (show retry31 (Sum.inr none : Outcome31 Pi) from trivial),modelAt_succ38]
      exact ihT
    | terminal why =>
      rw [hout] at hrest
      have hf : iaModel38 publish s store sigma ρ k () = (Sum.inl why : Outcome31 Pi) := by
        rw [hmodel]; unfold att31; rw [hout]
      rw [hrest.1]
      unfold call31
      rw [hf,if_neg (show ¬ retry31 (Sum.inl why : Outcome31 Pi) from fun h => h)]
      simp only [sourceOutput31,terminalCall21,terminalOutcome21,hout,modelAt38]
    | published p =>
      rw [hout] at hrest
      have hf : iaModel38 publish s store sigma ρ k () = (Sum.inr (some (publish p)) : Outcome31 Pi) := by
        rw [hmodel]; unfold att31; rw [hout]
      have hkK : k < CallLawPivot.K := by unfold CallLawPivot.K; omega
      rw [hrest.1]
      unfold call31
      rw [hf,if_neg (show ¬ retry31 (Sum.inr (some (publish p)) : Outcome31 Pi) from fun h => h)]
      simp [sourceOutput31,terminalCall21,terminalOutcome21,hout,modelAt38,hkK]

end CallAgree3

#print axioms call_agree38

section Independent
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-- Step (C): off the collision event of the cache-aware run, its observation is the
call of independent attempts, each run on an empty cache. -/
theorem independent_reader38 (G : Glob38 s store sigma ρ) (publish : PVSim.Causal.Publication → Pi) :
    sourceOutput31 publish G.g.out =
      modelOutput31 (call31 (iaModel38 publish s store sigma ρ) retry31 CallLawPivot.K 0 (fun _ => ())) := by
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33; rw [if_pos G.precheck]
  have hg : run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma 28427056 0 (call33 s 8 0 store)
      (fun _ => none) = some G.g := by rw [← call]; exact G.hg
  have h := call_agree38 G publish 8 0 store (fun _ => none) 0 28427056 G.g (by omega) le_rfl hg
    (by intro a ha b hb; cases hb) rfl (by intro j hj; omega) (by intro a v hv; cases hv) (fun e he => he)
  rw [h]
  exact modelAt_zero38 _

theorem call31_eq38 {X O : Type} (retry : O → Prop) (f1 : Nat → Unit → O) (f2 : Nat → X → O) :
    ∀ (n k : Nat) (t : Fin n → X), (∀ j : Fin n, f1 (k + j.val) () = f2 (k + j.val) (t j)) →
    call31 f1 retry n k (fun _ => ()) = call31 f2 retry n k t := by
  intro n
  induction n with
  | zero => intro k t h; rfl
  | succ n ih =>
    intro k t h
    unfold call31
    have h0 : f1 k () = f2 k (t 0) := by simpa using h 0
    rw [h0]
    by_cases hr : retry (f2 k (t 0))
    · simp only [hr,if_true]
      congr 1
      exact ih (k+1) (Fin.tail t) (fun j => by
        have := h j.succ
        simpa [Fin.tail,Nat.add_assoc,Nat.add_comm 1 j.val] using this)
    · simp only [hr,if_false]

theorem pos_total38 (u : Fin 28427056 → State) :
    ∃ r, posRun38 (sourceShared35 s store) (enc38 s store) sigma 28427056 (guarded33 s store)
      (fun _ => none) u = some r := by
  let U : Nat → State := fun t => if h : t < 28427056 then u ⟨t,h⟩ else zero
  obtain ⟨r,hr⟩ := guarded_total38 s store (fun t _ => U t) sigma
  refine ⟨r,?_⟩
  have := pos_run38 (sourceShared35 s store) (enc38 s store) sigma U 28427056 0 (guarded33 s store) (fun _ => none)
  rw [← hr,← this]
  congr 1
  funext j
  simp [U]

end Independent

#print axioms independent_reader38
#print axioms call31_eq38
#print axioms pos_total38

section Final
variable {C D Pi : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  (publish : PVSim.Causal.Publication → Pi)

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-- Role carrier of one attempt, from the role split of the guarded call. -/
abbrev Slice38 := AttemptTape26 (TCIndex33 (guarded33 s store) → State)
  (JIndex33 (guarded33 s store) → State) (TRIndex33 (guarded33 s store) → State)

def rhoT38 (t : Fin CallLawPivot.K → Slice38 s store) : Occurrence33 → State :=
  fun ra => (role_split33 (guarded33 s store)).symm t (fullEncode33 (guarded33 s store) ra)

theorem slice_eq38 (t t' : Fin 8 → Slice38 s store) (i : Fin 8) (idx : Index33 (guarded33 s store))
    (h : t i = t' i) :
    (role_split33 (guarded33 s store)).symm t (i,idx) = (role_split33 (guarded33 s store)).symm t' (i,idx) := by
  simp [role_split33,reindexFull33,role_split29,role_split28,h]

end Final

section Final2
variable {C D Pi : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  (publish : PVSim.Causal.Publication → Pi)

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

def attemptF38 : Unit → Nat →
    JointTape22 (TCIndex33 (guarded33 s store) → State) (JIndex33 (guarded33 s store) → State)
      (TRIndex33 (guarded33 s store) → State) → Outcome31 Pi :=
  fun _ k x => att31 publish
    (iaOut38 s store sigma (rhoT38 s store (fun _ => x)) k (stAt38 s store (dig38 s store sigma) k))

def BadT38 (t : Fin CallLawPivot.K → Slice38 s store) : Prop :=
  ∃ g, run38 (sourceShared35 s store) (enc38 s store) (DR (rhoT38 s store t)) sigma 28427056 0
    (guarded33 s store) (fun _ => none) = some g ∧ CollEv38 (kfn38 s store) g.evs

def Phi38 : Option (Res38 (AdS38 s store) CallResult21) → Option (Observation31 Pi)
  | some r => if CollEv38 (kfn38 s store) r.evs then none else some (sourceOutput31 publish r.out)
  | none => none

theorem iaOut_slice38 (t : Fin CallLawPivot.K → Slice38 s store) (j : Fin CallLawPivot.K) (st : Store) :
    iaOut38 s store sigma (rhoT38 s store t) j.val st =
      iaOut38 s store sigma (rhoT38 s store (fun _ => t j)) j.val st := by
  unfold iaOut38 iaRun38
  have h : run38 (sourceShared35 s store) (enc38 s store) (DR (rhoT38 s store t)) sigma 28427056 0
        (attempt33 s j.val st) (fun _ => none) =
      run38 (sourceShared35 s store) (enc38 s store) (DR (rhoT38 s store (fun _ => t j))) sigma 28427056 0
        (attempt33 s j.val st) (fun _ => none) := by
    unfold rhoT38
    apply run_congr38 _ _ sigma (fullEncode33 (guarded33 s store))
      ((role_split33 (guarded33 s store)).symm t) ((role_split33 (guarded33 s store)).symm (fun _ => t j))
    apply all_mono33 _ (attempt_bounds33 s j.val st).1
    intro r hr
    have hj8 : j.val < 8 := j.isLt
    have hj : (⟨r.1 % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = j := Fin.ext (by
      simp [hr.1,Nat.mod_eq_of_lt hj8])
    simp only [fullEncode33]
    apply slice_eq38
    rw [hj]
  rw [h]

theorem ia_slice38 (t : Fin CallLawPivot.K → Slice38 s store) (j : Fin CallLawPivot.K) :
    iaModel38 publish s store sigma (rhoT38 s store t) j.val () =
      attemptF38 s store sigma publish () j.val (t j) := by
  unfold iaModel38 attemptF38
  rw [iaOut_slice38 s store sigma t j]

theorem law_point38 (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (t : Fin CallLawPivot.K → Slice38 s store) :
    (if BadT38 s store sigma t then none else
      some (modelOutput31 (call31 (attemptF38 s store sigma publish ()) retry31 CallLawPivot.K 0 t))) =
    Phi38 s store publish (run38 (sourceShared35 s store) (enc38 s store) (DR (rhoT38 s store t)) sigma
      28427056 0 (guarded33 s store) (fun _ => none)) := by
  obtain ⟨g,hg⟩ := guarded_total38 s store (DR (rhoT38 s store t)) sigma
  rw [hg]
  simp only [Phi38]
  by_cases hc : CollEv38 (kfn38 s store) g.evs
  · rw [if_pos hc,if_pos ⟨g,hg,hc⟩]
  · have nb : ¬ BadT38 s store sigma t := by
      rintro ⟨g',hg',hc'⟩
      rw [hg] at hg'
      cases hg'
      exact hc hc'
    rw [if_neg hc,if_neg nb]
    have ir := independent_reader38 (G := ⟨g,hg,guard,precheck,c2width,hc⟩) publish
    rw [ir]
    congr 2
    exact (call31_eq38 retry31 _ _ CallLawPivot.K 0 t (fun j => by
      simpa only [Nat.zero_add] using ia_slice38 s store sigma publish t j)).symm

end Final2

#print axioms law_point38

section Final3
variable {C D Pi : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  (publish : PVSim.Causal.Publication → Pi)

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

attribute [local irreducible] average role_split33 guarded33

/-- Steps (D)+(E): the position-tape law of the collision-killed observation equals the law
over independent attempt slices of the observation of the independent model. -/
theorem factor_core38 (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (z : Option (Observation31 Pi)) :
    average (fun u : Fin 28427056 → State =>
      if Phi38 s store publish (posRun38 (sourceShared35 s store) (enc38 s store) sigma 28427056
        (guarded33 s store) (fun _ => none) u) = z then (1:ℚ) else 0) =
    average (fun t : Fin CallLawPivot.K → Slice38 s store =>
      if (if BadT38 s store sigma t then none else
        some (modelOutput31 (call31 (attemptF38 s store sigma publish ()) retry31 CallLawPivot.K 0 t))) = z
      then (1:ℚ) else 0) := by
  rw [occurrence_split_run38 (sourceShared35 s store) (enc38 s store)
    (fullEncode33 (guarded33 s store))
    (role_split33 (guarded33 s store) : _root_.Equiv _ (Fin CallLawPivot.K → Slice38 s store)) sigma 28427056
    (guarded33 s store) (fun _ => none)
    (guarded_range33 s store).2
    (full_separates33 _ (all_mono33 _ (guarded_range33 s store).1 (fun r h => h.2)))
    (fun o => if Phi38 s store publish o = z then (1:ℚ) else 0)]
  apply congrArg average
  funext t
  rw [law_point38 s store sigma publish guard precheck c2width t]
  rfl

#print axioms factor_core38

def kindF38 : Unit → (Fin 28427056 → State) → Fin 28427056 → Option WholeKind30 :=
  fun _ u i => (firstTouches30 (sourceShared35 s store)
    (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
      (erase33 (guarded33 s store))) (fun _ => none) u sigma i).bind (kfn38 s store)

/-- Step (F), at one private-coin configuration (`PC = Unit`): FactorTarget32 for the guarded
call, with the independent-attempt model `attemptF38` on the role carrier of `role_split33`,
and `BadT38` (the collision event of the cache-aware run) as the ideal-side bad event. -/
theorem factor38 (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (weights evaluation : Unit → Nat → Bool) (hw : ∀ k, weights () k = true) (hev : ∀ k, evaluation () k = true) :
    FactorTarget32 (sourceShared35 s store) (enc38 s store) 28427056 (fun _ : Unit => s) store
      weights evaluation publish sigma (kindF38 s store sigma publish) (attemptF38 s store sigma publish)
      (fun _ t => BadT38 s store sigma t) := by
  intro pc
  cases pc
  have hf : guardedSourceCall32 s (weights ()) (evaluation ()) store = honestCallGuarded21 s store := by
    rw [show weights () = fun _ => true from funext hw,show evaluation () = fun _ => true from funext hev]
    exact guarded_fallback32 s store
  dsimp only
  rw [hf,← erase_honest38 s store]
  intro z
  rw [mass_uniform_average,mass_uniform_average]
  simp only [stagedCall32]
  have hR := factor_core38 s store sigma publish guard precheck c2width z
  convert hR using 2
  · funext u
    obtain ⟨r,hr⟩ := pos_total38 (s := s) (store := store) (sigma := sigma) u
    rw [hr]
    have out := (tape_run38 (sourceShared35 s store) (enc38 s store) sigma (sourceOutput31 publish)
      (Sum.inr none : Observation31 Pi) 28427056 (guarded33 s store) (fun _ => none) u r hr).2
    have coll := coll_events38 (sourceShared35 s store) sigma (enc38 s store) (sourceOutput31 publish)
      (Sum.inr none : Observation31 Pi) (kfn38 s store) 28427056 (guarded33 s store) u r hr
    simp only [Phi38,kill30,toTree_fresh29]
    have coll' : AnswerCollision30 (sourceShared35 s store)
        (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
          (erase33 (guarded33 s store))) sigma (kindF38 s store sigma publish ()) u ↔
        CollEv38 (kfn38 s store) r.evs := coll
    rw [out]
    by_cases hb : CollEv38 (kfn38 s store) r.evs
    · have hb' := coll'.mpr hb
      simp [hb',hb]
    · have hb' : ¬ AnswerCollision30 (sourceShared35 s store)
          (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
            (erase33 (guarded33 s store))) sigma (kindF38 s store sigma publish ()) u := fun h => hb (coll'.mp h)
      simp [hb',hb]
  · funext t
    congr

/-- The ideal-side bad event of `factor38` has exactly the mass of the position-tape
answer collision event, so the existing union bound answer_collision_bound30 applies to it. -/
theorem bad_mass38 (guard : sourcePublicCheck s.publicInput = true) (precheck : publicPrecheck21 s = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s).encodeC2 r hs i).length = 128)
    (weights evaluation : Unit → Nat → Bool) (hw : ∀ k, weights () k = true) (hev : ∀ k, evaluation () k = true) :
    mass (uniform : (Fin 28427056 → State) → ℚ)
      (AnswerCollision30 (sourceShared35 s store)
        (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
          (erase33 (guarded33 s store))) sigma (kindF38 s store sigma publish ())) =
    mass (uniform : (Fin CallLawPivot.K → Slice38 s store) → ℚ) (BadT38 s store sigma) := by
  have h := factor38 s store sigma publish guard precheck c2width weights evaluation hw hev ()
  dsimp only at h
  have hf : guardedSourceCall32 s (weights ()) (evaluation ()) store = honestCallGuarded21 s store := by
    rw [show weights () = fun _ => true from funext hw,show evaluation () = fun _ => true from funext hev]
    exact guarded_fallback32 s store
  rw [hf,← erase_honest38 s store] at h
  have h0 := h none
  have e1 : (fun u => kill30 (AnswerCollision30 (sourceShared35 s store)
        (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
          (erase33 (guarded33 s store))) sigma (kindF38 s store sigma publish ()))
      (fun u => (fresh (sourceShared35 s store)
        (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
          (erase33 (guarded33 s store))) (fun _ => none) u sigma).output) u = none) =
      (AnswerCollision30 (sourceShared35 s store)
        (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
          (erase33 (guarded33 s store))) sigma (kindF38 s store sigma publish ())) := by
    funext u
    unfold kill30
    by_cases hb : AnswerCollision30 (sourceShared35 s store)
        (observationTree29 (enc38 s store) (sourceOutput31 publish) (Sum.inr none : Observation31 Pi) 28427056
          (erase33 (guarded33 s store))) sigma (kindF38 s store sigma publish ()) u
    · simp [hb]
    · simp [hb]
  have e2 : (fun t : Fin CallLawPivot.K → Slice38 s store => (if BadT38 s store sigma t then none else
        some (modelOutput31 (stagedCall32 (attemptF38 s store sigma publish) () CallLawPivot.K 0 t))) = none) =
      BadT38 s store sigma := by
    funext t
    by_cases hb : BadT38 s store sigma t
    · simp [hb]
    · simp [hb]
  rw [e1,e2] at h0
  exact h0

end Final3

#print axioms factor38
#print axioms bad_mass38
#print axioms kindF38

end PTOP.ComposeFactor38P
end
