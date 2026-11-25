import ComposeChallenge40P
/- Pass 36 pivot port of lean/ComposeStagedMatch41.lean (sha256 728205d5687806dd): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Twenty-eighth pass (continued): first touch, receipts of the single-attempt run, branch matches and gate
decisions.  NEW file; imports ComposeChallenge40P only; no existing file edited.
PROVED (axioms: propext, choice, Quot.sound; no sorry, native_decide or new axiom):
(1) event_cases41, ia_first_touch41: in the single-attempt run on an EMPTY cache every event is a first touch
    drawing its own role coordinate, a read of the shared statement address, or a reread of an address answered
    earlier in the same attempt; every label is a coordinate of attempt k.  call_receipts41 / receipts_ia41: every
    receipt of the global role run equals iaOut38 at its own index and threaded store.
(3) Gate decisions equal source branch decisions on the decoded TC slice (sourceGates32 s at decodeTC40):
    published_gates41 (published: extra mask, distinct circles, scanner, trace guard, guard4 hold, publicCheck passes),
    extra_gate41 (refused extraMask9: the extra-mask gate fails), circle_gate41 (refused equalCirclePoints: extra
    mask passes, distinct-circles fails), exh_gate41 (refused queryExhausted: both pass, scanner flag false).
    Support: sumcheck_last_extra41, sumcheck_cut_extra41, stage_extra41, stage_distinct41, finish_post41 /
    post_stage41 (every exit after the scanner supplies a Stage27 and equals postQuery21), finish_sumcut41 /
    arith_prefix41 / sumcut_body41, finish_exh41 / exh_prefix41 / full_body41, arith_alpha41 / arith_alpha_tc41 /
    arith_circle_tc41 (REACHED prefix rows of a partial sumcheck decode to the role / TC coordinates),
    opening_allocations_exh41 / opening_exhausted41 / opening_tail_exh41 (the exhausted-scanner opening slots),
    decodeControl_eq41.
(4, partial) published_match41 (attemptF38 on the attempt slice = the published value, received = decodePublic40
    of the TC slice, cOf40 consistent), fullstage_match41 (every exit after the scanner: attemptF38 =
    postDecision41, the guard decision of the decoded challenge at the assembled publication, with the three
    pre-gates and received = unpack of the decoded slice).  The environment terminal branch is env_branch39 (earlier).
NOT proved here: (2) the decoder on partial TC prefixes for the PREFIX block (lambda, chi, later) and for the
opening block of refusals before the scanner (only the arithmetic alpha / circle rows and the scanner rows are
decoded on partial runs); the match on the prelude-sampler refusals (maskExhausted / dExhausted vs the joint
decoder), the semantic stops, the arithmetic terminal sites (boundary r, terminal) and the allocation sites
(these need the instance parameters arith, W, joint of stagedAttempt32, none of which is constructed for the 21
instance); the full staged_match41 and the records_value field in ComposeObligations20's exact type. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeStagedMatch41P
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P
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
set_option linter.deprecated false

section FirstTouch41
variable {Addr O : Type} [Fintype Addr] (S : Finset Addr) (ad : Bytes → Addr)
  (draw : Nat → Occurrence33 → State) (sigma : ↥S → State)

/-- Every event of a run is a first touch drawing a fresh answer, a read of a shared address (answer sigma),
or a reread of an address answered earlier in the run or already in the input cache. -/
theorem event_cases41 : ∀ (n i : Nat) (p : Code33 O) (c : Cache Addr State) (r : Res38 Addr O),
    run38 S ad draw sigma n i p c = some r →
    ∀ (pre : List (Ev38 Addr)) (e : Ev38 Addr) (post : List (Ev38 Addr)),
      r.evs = pre ++ e :: post →
      (e.first = true ∧ e.addr ∉ S ∧ ∃ j, e.val = draw j e.ra.1) ∨
      (∃ h : e.addr ∈ S, e.val = sigma ⟨e.addr,h⟩) ∨
      (e.addr ∉ S ∧ (c e.addr = some e.val ∨ ∃ e0 ∈ pre, e0.addr = e.addr ∧ e0.val = e.val)) := by
  intro n
  induction n with
  | zero =>
    intro i p c r h pre e post hev
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at hev; simp at hev
    | ask ra k => simp [run38] at h
  | succ n ih =>
    intro i p c r h pre e post hev
    cases p with
    | done o => rw [run_done_some38 S ad draw sigma h] at hev; simp at hev
    | ask ra k =>
      obtain ⟨r',hr',rfl⟩ := run_ask_some38 S ad draw sigma h
      simp only [cons38] at hev
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hev
        obtain ⟨rfl,_⟩ := hev
        simp only [evAt38,bAt38,read33]
        by_cases hS : ad ra.2 ∈ S
        · exact Or.inr (Or.inl ⟨hS,by simp only [hS,dite_true]⟩)
        · by_cases hc : c (ad ra.2) = none
          · refine Or.inl ⟨by simp [hS,hc],hS,i,?_⟩
            simp [hS,hc]
          · obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hc
            refine Or.inr (Or.inr ⟨hS,Or.inl ?_⟩)
            simp [hS,hv]
      | cons x pre' =>
        simp only [List.cons_append,List.cons.injEq] at hev
        obtain ⟨rfl,hev'⟩ := hev
        rcases ih _ _ _ _ hr' pre' e post hev' with h1 | h1 | ⟨hS,h1 | ⟨e0,he0,hea,hev0⟩⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · by_cases hae : e.addr = ad ra.2
          · refine Or.inr (Or.inr ⟨hS,Or.inr ⟨_,List.mem_cons_self,by simpa [evAt38] using hae.symm,?_⟩⟩)
            simp only [cAt38,hae,Function.update_self,Option.some.injEq] at h1
            simp only [evAt38,h1]
          · simp only [cAt38,Function.update_of_ne hae] at h1
            exact Or.inr (Or.inr ⟨hS,Or.inl h1⟩)
        · exact Or.inr (Or.inr ⟨hS,Or.inr ⟨e0,List.mem_cons_of_mem _ he0,hea,hev0⟩⟩)

end FirstTouch41

#print axioms event_cases41

section IaFirstTouch41
variable {C D : Type} (s : CallInputs21 C D) (store : Store) (sigma : ↥(sourceShared35 s store) → State)
  (ρ : Occurrence33 → State)

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-- (1) ia_first_touch41.  In the single-attempt run on an EMPTY cache every read of attempt k is
(a) a first touch of a non-shared address whose answer is the role coordinate of its own label,
(b) a read of the shared (statement) address, answered by sigma, or
(c) an intended reread of an address answered EARLIER in the same attempt (the same answer);
and every label is a coordinate of attempt k itself. -/
theorem ia_first_touch41 (k : Nat) (st : Store) (r : Res38 (AdS38 s store) AttemptResult21)
    (hr : iaRun38 s store sigma ρ k st = some r) :
    (∀ e ∈ r.evs, e.ra.1.1 = k) ∧
    ∀ (pre : List (Ev38 (AdS38 s store))) (e : Ev38 (AdS38 s store)) (post : List (Ev38 (AdS38 s store))),
      r.evs = pre ++ e :: post →
      (e.first = true ∧ e.addr ∉ sourceShared35 s store ∧ e.val = ρ e.ra.1) ∨
      (∃ h : e.addr ∈ sourceShared35 s store, e.val = sigma ⟨e.addr,h⟩) ∨
      (e.addr ∉ sourceShared35 s store ∧ ∃ e0 ∈ pre, e0.addr = e.addr ∧ e0.val = e.val) := by
  constructor
  · intro e he
    unfold iaRun38 at hr
    exact (run_asks38 _ _ _ sigma (AskOK38 s k) 28427056 0 _ (fun _ => none) r hr (attempt_asks38 s k st) e he).1
  · intro pre e post hev
    unfold iaRun38 at hr
    rcases event_cases41 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma _ _ _ _ _ hr pre e post hev with
      ⟨h1,h2,j,h3⟩ | h1 | ⟨h1,h2 | h2⟩
    · exact Or.inl ⟨h1,h2,h3⟩
    · exact Or.inr (Or.inl h1)
    · simp at h2
    · exact Or.inr (Or.inr ⟨h1,h2⟩)

end IaFirstTouch41

#print axioms ia_first_touch41

section ReceiptsIa41
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}

local notation "DR" ρ => (fun (_ : Nat) (ra : Occurrence33) => ρ ra)

/-- (ia vs G) Every receipt of the global role run is the output of the single-attempt run on an empty
cache at its own index and threaded store (the store of the call is `stAt38`). -/
theorem call_receipts41 (G : Glob38 s store sigma ρ) :
    ∀ (n k : Nat) (st : Store) (c : Cache (AdS38 s store) State) (i fuel : Nat)
      (g' : Res38 (AdS38 s store) CallResult21),
    k + n = 8 → fuel ≤ 28427056 →
    run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma fuel i (call33 s n k st) c = some g' →
    SharedCache25 (sourceShared35 s store) sigma c → st = stAt38 s store (dig38 s store sigma) k →
    NonceInv38 s k st → InvC38 G c k → (∀ e ∈ g'.evs, e ∈ G.g.evs) →
    ∀ r ∈ g'.out.attempts, k ≤ r.index ∧ r.index < k + n ∧
      iaOut38 s store sigma ρ r.index (stAt38 s store (dig38 s store sigma) r.index) = r.result := by
  intro n
  induction n with
  | zero =>
    intro k st c i fuel g' hk hf h hc hst hn hinv hsub r hr
    rw [call33] at h
    rw [run_done_some38 _ _ _ sigma h] at hr
    simp at hr
  | succ n ih =>
    intro k st c i fuel g' hk hf h hc hst hn hinv hsub r hr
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
    obtain ⟨r0,hr0,hro⟩ := attempt_agree38 G fuel i k hf st c A hc hn hinv hsubA hA
    have hia : iaOut38 s store sigma ρ k st = A.out := by
      unfold iaOut38; rw [hr0]; exact hro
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
      rw [hgo] at hr
      simp only [prependAttempt21,List.mem_cons] at hr
      rcases hr with rfl | hr
      · refine ⟨le_rfl,Nat.lt_add_of_pos_right (Nat.succ_pos n),?_⟩
        simp only
        rw [← hst]; exact hia
      · have ihT := ih (k+1) A.out.store A.cache (i + A.evs.length) (fuel - A.evs.length) T
          (by omega) (by omega) hT hsh hnext hnon hinv'
          (fun e he => hsub e (by rw [hge]; exact List.mem_append_right _ he)) r hr
        exact ⟨by omega,by omega,ihT.2.2⟩
    | terminal why =>
      rw [hout] at hrest
      rw [hrest.1] at hr
      simp only [terminalCall21,List.mem_singleton] at hr
      subst hr
      exact ⟨le_rfl,Nat.lt_add_of_pos_right (Nat.succ_pos n),by simp only; rw [← hst]; exact hia⟩
    | published p =>
      rw [hout] at hrest
      rw [hrest.1] at hr
      simp only [terminalCall21,List.mem_singleton] at hr
      subst hr
      exact ⟨le_rfl,Nat.lt_add_of_pos_right (Nat.succ_pos n),by simp only; rw [← hst]; exact hia⟩

theorem receipts_ia41 (G : Glob38 s store sigma ρ) :
    ∀ r ∈ G.g.out.attempts, r.index < 8 ∧
      iaOut38 s store sigma ρ r.index (stAt38 s store (dig38 s store sigma) r.index) = r.result := by
  have call : guarded33 s store = call33 s 8 0 store := by
    unfold guarded33; rw [if_pos G.precheck]
  have hg : run38 (sourceShared35 s store) (enc38 s store) (DR ρ) sigma 28427056 0 (call33 s 8 0 store)
      (fun _ => none) = some G.g := by rw [← call]; exact G.hg
  intro r hr
  have h := call_receipts41 G 8 0 store (fun _ => none) 0 28427056 G.g (by omega) le_rfl hg
    (by intro a ha b hb; cases hb) rfl (by intro j hj; omega) (by intro a v hv; cases hv) (fun e he => he) r hr
  exact ⟨by omega,h.2.2⟩

end ReceiptsIa41

#print axioms call_receipts41
#print axioms receipts_ia41

section PublishedBranch41
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- (4, published branch) For a published receipt of the global role run on the role tape `rhoT38 t`:
the receipt's index is below 8; the independent-attempt model attemptF38 on that attempt's own slice
returns exactly the published value; and the stage's received challenge equals the sampler decoder of
that slice's TC coordinates (the model's cOf40).  Premise: only Glob38 on the role tape. -/
theorem published_match41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (publish : PVSim.Causal.Publication → Pi) (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ G.g.out.attempts) (published : r.result.outcome = .published pub) :
    ∃ hk : r.index < 8,
      attemptF38 s store sigma publish () r.index (t ⟨r.index,hk⟩) = .inr (some (publish pub)) ∧
      ∃ usedStore : Store,
        Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store r.index usedStore ∧
        ∀ q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
          (attemptData7 (backbone21 s).data r.index usedStore) pub,
        q.received = decodePublic40 (tcReader40 (guarded33 s store) (t ⟨r.index,hk⟩).1) ∧
        unpack_public27 (cOf40 s store (t ⟨r.index,hk⟩).1).1 = q.received := by
  obtain ⟨hk,hia⟩ := receipts_ia41 G r member
  refine ⟨hk,?_,?_⟩
  · have e := ia_slice38 s store sigma publish t ⟨r.index,hk⟩
    refine e.symm.trans ?_
    unfold iaModel38
    rw [hia]
    unfold att31
    rw [published]
  · let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    have mem' : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
      rw [out_eq39 G]; exact member
    have call : (eval H (honestCallGuarded21 s store)).2 = (eval H (callCode21 s 8 0 store)).2 := by
      unfold honestCallGuarded21 honestCall21
      rw [if_pos G.precheck]
    rw [call] at mem'
    obtain ⟨usedStore,reached,actual⟩ := receipt_reached39 H s 8 0 store r mem'
    refine ⟨usedStore,reached,?_⟩
    intro q
    have hm : (⟨r.index % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    have e1 := received_eq_decodeTC40 t G r.index usedStore reached pub q
    have e2 := unpack_decodeTC40 t G r.index usedStore reached pub q
    rw [hm] at e1 e2
    exact ⟨e1,by unfold cOf40; exact e2⟩

end PublishedBranch41

#print axioms published_match41

section Guards41
open ComposeArithmetic24P ComposeArithmetic27P

theorem postQuery_guards41 {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7)
    (assembled pub : Publication) (h : postQuery21 s c assembled = .published pub) :
    s.traceGuard c = true ∧ s.guard4 c = true ∧ s.publicCheck c = true := by
  unfold postQuery21 at h
  cases ht : s.traceGuard c <;> cases h4 : s.guard4 c <;> cases hp : s.publicCheck c <;>
    simp [ht,h4,hp] at h ⊢

/-- finish_published24 with the three post-query guards of the SAME challenge. -/
theorem finish_guards41 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6) (pub : Publication)
    (published : (finishAttempt21 s d pad rs o).outcome = .published pub) :
    ∃ (ready : Ready) (run : Semantic.Run) (sem : Semantic.Success)
      (sc : SumResult4) (circ : CircleResult4) (op : OpeningResult6) (c : PublicChallenges7),
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome = .Accepted ready ∧
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).2 = some run ∧
      run.outcome = .success sem ∧ o.priorResult.cut = .success ∧
      o.priorResult.sumcheck = some sc ∧ o.priorResult.circle = some circ ∧
      o.opening = some op ∧ op.cut = .success ∧ challenges7 sem sc circ op = some c ∧
      pub = assemble8 o op c.queries ∧
      s.traceGuard c = true ∧ s.guard4 c = true ∧ s.publicCheck c = true := by
  unfold finishAttempt21 at published
  dsimp only at published
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => cases why <;> simp [ho,preludeFailure21] at published
  | Accepted ready =>
    cases hr : p.2 with
    | none => simp [ho,hr] at published
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        cases why with
        | prelude why => cases why <;> simp [ho,hr,hs,semanticFailure21,preludeFailure21] at published
        | helper why => cases why <;> simp [ho,hr,hs,semanticFailure21] at published
        | padding => simp [ho,hr,hs,semanticFailure21] at published
        | helperLength => simp [ho,hr,hs,semanticFailure21] at published
        | helperSum => simp [ho,hr,hs,semanticFailure21] at published
      | success sem =>
        simp only [ho,hr,hs] at published
        cases cut : o.priorResult.cut with
        | «prefix» => simp [cut] at published
        | sumcheck why => cases why <;> simp [cut] at published
        | equalCirclePoints => simp [cut] at published
        | success =>
          simp only [cut] at published
          cases hop : o.opening with
          | none => simp [hop] at published
          | some op =>
            simp only [hop] at published
            cases ocut : op.cut <;> try simp [ocut] at published
            cases hsc : o.priorResult.sumcheck with
            | none => simp [hsc] at published
            | some sc =>
              cases hcir : o.priorResult.circle with
              | none => simp [hsc,hcir] at published
              | some circ =>
                simp only [hsc,hcir] at published
                cases hc : challenges7 sem sc circ op with
                | none => simp [hc] at published
                | some c =>
                  simp only [hc] at published
                  exact ⟨ready,run,sem,sc,circ,op,c,rfl,rfl,hs,rfl,rfl,rfl,rfl,ocut,hc,
                    (postQuery_published24 s c (assemble8 o op c.queries) pub published).symm ▸ rfl,
                    postQuery_guards41 s c _ pub published⟩

end Guards41

#print axioms postQuery_guards41
#print axioms finish_guards41

section StageGuards41
open ComposeArithmetic24P ComposeArithmetic27P
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

set_option maxRecDepth 16384 in
/-- published_stages26 with the three post-query guards of the challenge it produces. -/
theorem published_stages41 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (pub : PVSim.Causal.Publication)
    (hp : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let pad := paddingAt14m H b (padding21 s) d
    let fixed := {b with padding := pad}
    let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
    ∃ ready sem sc circ op c, (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
      (semanticRun26 H fixed d ready).2.outcome = .success sem ∧
      body.2.priorResult.cut = .success ∧ body.2.priorResult.sumcheck = some sc ∧
      body.2.priorResult.circle = some circ ∧ body.2.opening = some op ∧
      op.cut = .success ∧ challenges7 sem sc circ op = some c ∧
      pub = assemble8 body.2 op c.queries ∧
      s.traceGuard c = true ∧ s.guard4 c = true ∧ s.publicCheck c = true := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at hp
  obtain ⟨ready,run,sem,sc,circ,op,c,ha,hv,hs,rest⟩ :=
    finish_guards41 s d pad body.1 body.2 pub hp
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho
    simp only [ho,eval_done26] at ha
    cases ha
  | Accepted actual =>
    have hacc := ho
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Accepted actual at hacc
    simp only [hacc,eval_bind,eval_done26] at hv
    have he : (semanticRun26 H {b with padding := pad} d actual).2 = run := Option.some.inj hv
    obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9,r10⟩ := rest
    refine ⟨actual,sem,sc,circ,op,c,rfl,(by rw [he]; exact hs),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
    · exact r6
    · exact r7
    · exact r8
    · exact r9
    · exact r10

/-- Every stage of a published attempt: its received challenge passes traceGuard, guard4 and publicCheck. -/
theorem stage_guards41 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (pub : PVSim.Causal.Publication)
    (hp : (eval H (attemptCode21 s k store)).2.outcome = .published pub) :
    ∃ q : Stage27 H (attemptInput27 H s k store) (attemptData7 (backbone21 s).data k store) pub,
      s.traceGuard q.received = true ∧ s.guard4 q.received = true ∧ s.publicCheck q.received = true := by
  obtain ⟨ready,sem,sc,circ,op,c,ha,hs,hcut,hsc,hcirc,hop,hoc,hc,hpub,g1,g2,g3⟩ :=
    published_stages41 H s k store pub hp
  refine ⟨{
    ready := ready
    sem := sem
    sc := sc
    circ := circ
    op := op
    received := c
    accepted := ?_
    semantic := ?_
    body_cut := ?_
    sumcheck := ?_
    circle := ?_
    opening := ?_
    op_cut := hoc
    challenges := hc
    publication := ?_ },g1,g2,g3⟩
  · simpa only [attemptInput27] using ha
  · simpa only [attemptInput27] using hs
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hcut
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hsc
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hcirc
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hop
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hpub

/-- The received challenge of a stage is a function of the attempt (no choice among stages). -/
theorem stage_received_unique41 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q q' : Stage27 H s d pub) : q.received = q'.received := by
  have h1 : q.ready = q'.ready := by
    have := q.accepted.symm.trans q'.accepted
    injection this
  have hs : q.sem = q'.sem := by
    have e := q.semantic
    rw [h1] at e
    have := e.symm.trans q'.semantic
    injection this
  have hsc : q.sc = q'.sc := Option.some.inj (q.sumcheck.symm.trans q'.sumcheck)
  have hci : q.circ = q'.circ := Option.some.inj (q.circle.symm.trans q'.circle)
  have hop : q.op = q'.op := Option.some.inj (q.opening.symm.trans q'.opening)
  have e2 : challenges7 q.sem q.sc q.circ q.op = some q'.received := by
    rw [hs,hsc,hci,hop]; exact q'.challenges
  exact Option.some.inj (q.challenges.symm.trans e2)

end StageGuards41

#print axioms published_stages41
#print axioms stage_guards41
#print axioms stage_received_unique41

section StageGates41
open ComposeArithmetic24P ComposeArithmetic27P
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- A successful sumcheck path passes the extra-mask test of its LAST round at the final alpha. -/
theorem sumcheck_last_extra41 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) :
    n ≠ 0 → o.cut = none → a.extraMaskOk (r+n-1) o.cursor.alpha = true := by
  induction path with
  | terminal r c => intro h; exact absurd rfl h
  | boundary n r c hb => intro _ h; simp at h
  | extra n r c hb he => intro _ h; simp at h
  | next n r c o hb he tail ih =>
    intro _ hcut
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases tail
      simpa [prepend4,acceptedRound4,challenged4] using he
    · have := ih (by omega) (by simpa [prepend4] using hcut)
      simpa [prepend4,show r + 1 + n - 1 = r + (n+1) - 1 by omega] using this

theorem stage_extra41 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) :
    s.arith4.extraMaskOk 9 q.received.alpha = true := by
  obtain ⟨he,hcut,_⟩ := stage_sumcheck27 H s d pub q
  generalize hz : s.arith4.columns (restrictMaterial4 (restrictMaterial4
    ⟨s.publicInput,d.variant,d.witness,q.ready,q.sem⟩)) = z at he
  obtain ⟨sc',path',he'⟩ := sumcheckCode_eval s.arith4 z q.sem s.publicInput H 10 0
    (initialCursor4 s.arith4 z q.sem)
  have heq : q.sc = sc' := he.trans (congrArg Prod.snd he')
  have path : SumPath4 s.arith4 z q.sem s.publicInput H 10 0
      (initialCursor4 s.arith4 z q.sem) q.sc := by rw [heq]; exact path'
  have h := sumcheck_last_extra41 s.arith4 z q.sem s.publicInput H 10 0 _ q.sc path (by omega) hcut
  have hal : q.sc.cursor.alpha = q.received.alpha :=
    congrArg PublicChallenges7.alpha (stage_received27 H s d pub q)
  rw [← hal]
  exact h

theorem stage_distinct41 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (pub : PVSim.Causal.Publication) (q : Stage27 H s d pub) :
    q.received.z0 ≠ q.received.z1 := by
  have r := stage_received27 H s d pub q
  have h0 : q.received.z0 = q.circ.z0 := (congrArg PublicChallenges7.z0 r).symm
  have h1 : q.received.z1 = q.circ.z1 := (congrArg PublicChallenges7.z1 r).symm
  rw [h0,h1]
  have hm := (prefix_materials26 H s d q.ready q.sem q.accepted q.semantic).1
  have h4 := honestCode4_closed (fun _ : Unit => d) () s.publicInput s.history H
    s.helper s.padding s.encodeC2 s.maskSum s.arith4
  dsimp only at h4
  rw [hm] at h4
  obtain ⟨actual,path,he⟩ := h4
  have hcut := q.body_cut
  have hcirc := q.circle
  unfold body27 at hcut hcirc
  rw [six_priorResult26,he] at hcut hcirc
  cases hc : actual.cut with
  | some why => simp only [closedSuffix4,hc,finishSum4,reduceCtorEq] at hcut
  | none =>
    simp only [closedSuffix4,hc,finishCircle4] at hcut hcirc
    rw [← Option.some.inj hcirc]
    intro hAB
    simp only [decide_eq_true_eq,ite_eq_right_iff,reduceCtorEq,imp_false] at hcut
    exact hcut hAB

end StageGates41

#print axioms sumcheck_last_extra41
#print axioms stage_extra41
#print axioms stage_distinct41

section PublishedGates41
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- The whole decoded control challenge (received public AND scanner flag) of the TC slice equals the
control decode of the role coordinates of the attempt, on every reached published stage. -/
theorem decodeControl_eq41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : PVSim.Causal.Publication)
    (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptInput27
      (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    decodeTC40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1 =
      decodeControl40 (fun b i => rhoT38 s store t (k, b, i)) := by
  unfold decodeTC40
  symm
  apply decode_reads40
  intro q' hq
  obtain ⟨hc, htc⟩ := reads40_cover G k st reached pub q q' hq
  rw [rhoT38_tc40 t k q'.1 q'.2 hc htc, tcReader40_eq _ _ q'.1 q'.2 hc htc]

/-- (3, published branch) Every ControlChallenges32 gate of the source holds at the decoded TC slice of a
published attempt, and the final public check passes at the decoded challenge. -/
theorem published_gates41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (pub : PVSim.Causal.Publication)
    (member : r ∈ G.g.out.attempts) (published : r.result.outcome = .published pub) :
    ∃ hk : r.index < 8,
      let c := decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1
      (sourceGates32 s).extraMask9 c = true ∧ (sourceGates32 s).distinctCircles c = true ∧
      (sourceGates32 s).queryAccepted c = true ∧ (sourceGates32 s).traceGuard c = true ∧
      (sourceGates32 s).guard4 c = true ∧ s.publicCheck (unpack_public27 c.1) = true := by
  obtain ⟨hk,_⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have mem' : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
    rw [out_eq39 G]; exact member
  have call : (eval H (honestCallGuarded21 s store)).2 = (eval H (callCode21 s 8 0 store)).2 := by
    unfold honestCallGuarded21 honestCall21
    rw [if_pos G.precheck]
  rw [call] at mem'
  obtain ⟨usedStore,reached,actual⟩ := receipt_reached39 H s 8 0 store r mem'
  have hp : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .published pub := by
    rw [actual]; exact published
  obtain ⟨q,g1,g2,g3⟩ := stage_guards41 H s r.index usedStore pub hp
  have hm : (⟨r.index % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  have hu := unpack_decodeTC40 t G r.index usedStore reached pub q
  have hc := decodeControl_eq41 t G r.index usedStore reached pub q
  have hacc := (opening_decode40 G r.index usedStore reached pub q).2.2.2.2.2.1
  rw [hm] at hu hc
  intro c
  have hacc' : c.2 = true := by
    have : c = decodeControl40 (fun b i => rhoT38 s store t (r.index, b, i)) := hc
    rw [this]
    exact hacc
  have hex := stage_extra41 H (attemptInput27 H s r.index usedStore) (attemptData7 (backbone21 s).data r.index usedStore) pub q
  have hdi := stage_distinct41 H (attemptInput27 H s r.index usedStore) (attemptData7 (backbone21 s).data r.index usedStore) pub q
  refine ⟨?_,?_,hacc',?_,?_,?_⟩
  · show s.arith4.extraMaskOk (unpack_public27 c.1).alpha = true
    rw [hu]
    simpa [attemptInput27,backbone21,liftArith421] using hex
  · show decide (c.1.z0 ≠ c.1.z1) = true
    have : (unpack_public27 c.1).z0 ≠ (unpack_public27 c.1).z1 := by rw [hu]; exact hdi
    exact decide_eq_true this
  · show s.traceGuard (unpack_public27 c.1) = true
    rw [hu]; exact g1
  · show s.guard4 (unpack_public27 c.1) = true
    rw [hu]; exact g2
  · rw [hu]; exact g3

end PublishedGates41

#print axioms decodeControl_eq41
#print axioms published_gates41

section PostQuery41
open ComposeArithmetic24P ComposeArithmetic27P
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The exits taken AFTER the query scanner succeeded: publication and the three public guards. -/
def PostOut41 : AttemptOutcome21 → Prop
  | .published _ => True
  | .refused .traceGuard => True
  | .refused .guard4 => True
  | .refused .publicCheck => True
  | _ => False

/-- Any exit after the scanner (publication or one of the three guard refusals) comes from a successful
semantic run, sumcheck, circle and opening, and equals `postQuery21` of the assembled publication. -/
theorem finish_post41 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (post : PostOut41 (finishAttempt21 s d pad rs o).outcome) :
    ∃ (ready : Ready) (run : Semantic.Run) (sem : Semantic.Success)
      (sc : SumResult4) (circ : CircleResult4) (op : OpeningResult6) (c : PublicChallenges7),
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome = .Accepted ready ∧
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).2 = some run ∧
      run.outcome = .success sem ∧ o.priorResult.cut = .success ∧
      o.priorResult.sumcheck = some sc ∧ o.priorResult.circle = some circ ∧
      o.opening = some op ∧ op.cut = .success ∧ challenges7 sem sc circ op = some c ∧
      (finishAttempt21 s d pad rs o).outcome = postQuery21 s c (assemble8 o op c.queries) := by
  generalize hout : (finishAttempt21 s d pad rs o).outcome = out at post
  unfold finishAttempt21 at hout
  dsimp only at hout
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => cases why <;> simp [ho,preludeFailure21] at hout <;> subst hout <;> simp [PostOut41] at post
  | Accepted ready =>
    cases hr : p.2 with
    | none => simp [ho,hr] at hout; subst hout; simp [PostOut41] at post
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        cases why with
        | prelude why => cases why <;> simp [ho,hr,hs,semanticFailure21,preludeFailure21] at hout <;> subst hout <;> simp [PostOut41] at post
        | helper why => cases why <;> simp [ho,hr,hs,semanticFailure21] at hout <;> subst hout <;> simp [PostOut41] at post
        | padding => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [PostOut41] at post
        | helperLength => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [PostOut41] at post
        | helperSum => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [PostOut41] at post
      | success sem =>
        simp only [ho,hr,hs] at hout
        cases cut : o.priorResult.cut with
        | «prefix» => simp [cut] at hout; subst hout; simp [PostOut41] at post
        | sumcheck why => cases why <;> simp [cut] at hout <;> subst hout <;> simp [PostOut41] at post
        | equalCirclePoints => simp [cut] at hout; subst hout; simp [PostOut41] at post
        | success =>
          simp only [cut] at hout
          cases hop : o.opening with
          | none => simp [hop] at hout; subst hout; simp [PostOut41] at post
          | some op =>
            simp only [hop] at hout
            cases ocut : op.cut <;> try (simp [ocut] at hout; subst hout; simp [PostOut41] at post; done)
            cases hsc : o.priorResult.sumcheck with
            | none => simp [hsc,ocut] at hout; subst hout; simp [PostOut41] at post
            | some sc =>
              cases hcir : o.priorResult.circle with
              | none => simp [hsc,hcir,ocut] at hout; subst hout; simp [PostOut41] at post
              | some circ =>
                simp only [hsc,hcir,ocut] at hout
                cases hc : challenges7 sem sc circ op with
                | none => simp [hc,ocut] at hout; subst hout; simp [PostOut41] at post
                | some c =>
                  simp only [hc,ocut] at hout
                  exact ⟨ready,run,sem,sc,circ,op,c,rfl,rfl,hs,rfl,rfl,rfl,rfl,ocut,hc,hout.symm⟩


set_option maxRecDepth 16384 in
theorem post_stages41 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store)
    (hp : PostOut41 (eval H (attemptCode21 s k store)).2.outcome) :
    let b := backbone21 s
    let d := attemptData7 b.data k store
    let pad := paddingAt14m H b (padding21 s) d
    let fixed := {b with padding := pad}
    let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
    ∃ ready sem sc circ op c, (preludeRun26 H fixed d).2.outcome = .Accepted ready ∧
      (semanticRun26 H fixed d ready).2.outcome = .success sem ∧
      body.2.priorResult.cut = .success ∧ body.2.priorResult.sumcheck = some sc ∧
      body.2.priorResult.circle = some circ ∧ body.2.opening = some op ∧
      op.cut = .success ∧ challenges7 sem sc circ op = some c ∧
      (eval H (attemptCode21 s k store)).2.outcome = postQuery21 s c (assemble8 body.2 op c.queries) := by
  dsimp only
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at hp ⊢
  dsimp only at hp ⊢
  obtain ⟨ready,run,sem,sc,circ,op,c,ha,hv,hs,rest⟩ :=
    finish_post41 s d pad body.1 body.2 hp
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho
    simp only [ho,eval_done26] at ha
    cases ha
  | Accepted actual =>
    have hacc := ho
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Accepted actual at hacc
    simp only [hacc,eval_bind,eval_done26] at hv
    have he : (semanticRun26 H {b with padding := pad} d actual).2 = run := Option.some.inj hv
    obtain ⟨r1,r2,r3,r4,r5,r6,r7⟩ := rest
    exact ⟨actual,sem,sc,circ,op,c,rfl,(by rw [he]; exact hs),r1,r2,r3,r4,r5,r6,r7⟩

/-- A full-stage exit (publication or a post-query refusal) supplies a Stage27 whose assembled publication
is the index, and the attempt's outcome is `postQuery21` of the stage's received challenge. -/
theorem post_stage41 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (hp : PostOut41 (eval H (attemptCode21 s k store)).2.outcome) :
    ∃ (pub : PVSim.Causal.Publication)
      (q : Stage27 H (attemptInput27 H s k store) (attemptData7 (backbone21 s).data k store) pub),
      (eval H (attemptCode21 s k store)).2.outcome = postQuery21 s q.received pub := by
  obtain ⟨ready,sem,sc,circ,op,c,ha,hs,hcut,hsc,hcirc,hop,hoc,hc,hout⟩ := post_stages41 H s k store hp
  refine ⟨_,{
    ready := ready
    sem := sem
    sc := sc
    circ := circ
    op := op
    received := c
    accepted := ?_
    semantic := ?_
    body_cut := ?_
    sumcheck := ?_
    circle := ?_
    opening := ?_
    op_cut := hoc
    challenges := hc
    publication := rfl },?_⟩
  · simpa only [attemptInput27] using ha
  · simpa only [attemptInput27] using hs
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hcut
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hsc
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hcirc
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hop
  · simpa only [body27,attemptInput27,backbone_public27,backbone_history27,backbone_helper27] using hout

end PostQuery41

#print axioms finish_post41
#print axioms post_stages41
#print axioms post_stage41

section FullStage41
open ComposeArithmetic24P ComposeArithmetic27P
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}

/-- The decision of the three public guards on a received challenge, as the model renders it after the
scanner: trace guard, guard4, final public check (a refusal is the inner `none`). -/
def postDecision41 (s : CallInputs21 C D) (publish : PVSim.Causal.Publication → Pi)
    (c : PublicChallenges7) (pub : PVSim.Causal.Publication) : Outcome31 Pi :=
  if s.traceGuard c = false then .inr none else
  if s.guard4 c = false then .inr none else
  if s.publicCheck c = true then .inr (some (publish pub)) else .inr none

theorem att31_postQuery41 (publish : PVSim.Causal.Publication → Pi) (st : Store)
    (c : PublicChallenges7) (pub : PVSim.Causal.Publication) :
    att31 publish ⟨st,postQuery21 s c pub⟩ = postDecision41 s publish c pub := by
  unfold att31 postQuery21 postDecision41
  cases s.traceGuard c <;> cases s.guard4 c <;> cases s.publicCheck c <;> simp

/-- (3)+(4, full-stage exits) For every receipt of the global role run that exits AFTER the query scanner
(publication, traceGuard, guard4 or publicCheck refusal): the three pre-gates (extra mask, distinct circles,
scanner accepted) hold at the decoded TC slice; the received challenge of the stage is the decoded slice
(unpack); and the independent-attempt model attemptF38 on the attempt's own slice equals the guard decision
`postDecision41` of the decoded challenge at the stage's assembled publication. -/
theorem fullstage_match41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (publish : PVSim.Causal.Publication → Pi) (r : AttemptReceipt21)
    (member : r ∈ G.g.out.attempts) (post : PostOut41 r.result.outcome) :
    ∃ hk : r.index < 8, ∃ pub : PVSim.Causal.Publication,
      let c := decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1
      (sourceGates32 s).extraMask9 c = true ∧ (sourceGates32 s).distinctCircles c = true ∧
      (sourceGates32 s).queryAccepted c = true ∧
      attemptF38 s store sigma publish () r.index (t ⟨r.index,hk⟩) =
        postDecision41 s publish (unpack_public27 c.1) pub ∧
      ∃ usedStore : Store,
        Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store r.index usedStore ∧
        ∀ q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
          (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s r.index usedStore)
          (attemptData7 (backbone21 s).data r.index usedStore) pub,
          q.received = unpack_public27 c.1 := by
  obtain ⟨hk,hia⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have mem' : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
    rw [out_eq39 G]; exact member
  have call : (eval H (honestCallGuarded21 s store)).2 = (eval H (callCode21 s 8 0 store)).2 := by
    unfold honestCallGuarded21 honestCall21
    rw [if_pos G.precheck]
  rw [call] at mem'
  obtain ⟨usedStore,reached,actual⟩ := receipt_reached39 H s 8 0 store r mem'
  have hp : PostOut41 (eval H (attemptCode21 s r.index usedStore)).2.outcome := by
    rw [actual]; exact post
  obtain ⟨pub,q,hq⟩ := post_stage41 H s r.index usedStore hp
  refine ⟨pub,?_⟩
  have hm : (⟨r.index % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  have hu := unpack_decodeTC40 t G r.index usedStore reached pub q
  have hc := decodeControl_eq41 t G r.index usedStore reached pub q
  have hacc := (opening_decode40 G r.index usedStore reached pub q).2.2.2.2.2.1
  rw [hm] at hu hc
  intro c
  have hex := stage_extra41 H (attemptInput27 H s r.index usedStore) (attemptData7 (backbone21 s).data r.index usedStore) pub q
  have hdi := stage_distinct41 H (attemptInput27 H s r.index usedStore) (attemptData7 (backbone21 s).data r.index usedStore) pub q
  have hres : r.result.outcome = postQuery21 s q.received pub := by
    have := hq; rw [actual] at this; exact this
  refine ⟨?_,?_,?_,?_,usedStore,reached,?_⟩
  · show s.arith4.extraMaskOk (unpack_public27 c.1).alpha = true
    rw [hu]
    simpa [attemptInput27,backbone21,liftArith421] using hex
  · show decide (c.1.z0 ≠ c.1.z1) = true
    have : (unpack_public27 c.1).z0 ≠ (unpack_public27 c.1).z1 := by rw [hu]; exact hdi
    exact decide_eq_true this
  · have : c = decodeControl40 (fun b i => rhoT38 s store t (r.index, b, i)) := hc
    rw [this]
    exact hacc
  · have e := ia_slice38 s store sigma publish t ⟨r.index,hk⟩
    refine e.symm.trans ?_
    unfold iaModel38
    rw [hia]
    rw [hu]
    unfold att31
    rw [hres]
    exact att31_postQuery41 publish r.result.store q.received pub
  · intro q'
    exact (stage_received_unique41 H _ _ pub q' q).trans hu.symm

end FullStage41

#print axioms postDecision41
#print axioms att31_postQuery41
#print axioms fullstage_match41

section ArithPartial41
open ComposeArithmetic24P ComposeArithmetic27P
variable {C D : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}

/-- The first `rows.length` alpha challenges of ANY reached sumcheck prefix (every cut, not only success) are
the sampled role coordinates of the arithmetic block at the squeeze positions 3j+1. -/
theorem arith_alpha41 (G : Glob38 s store sigma ρ) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (q : ArithmeticPrefix35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
    (j : Fin 10) (hj : j.val < q.result.rows.length) :
    q.result.cursor.alpha[j.val]? = some (alpha40 (fun b i => ρ (k, b, i)) j) ∧
    (Block33.arithmetic, 3*j.val+1) ∈ indexCover33 (guarded33 s store) := by
  have hrows := source_arithmetic_rows36s _ s k st q
  have hr' : (arithmeticRows35 _ s k st q)[j.val]? = some q.result.rows[j.val] := by
    unfold arithmeticRows35
    cases hc : q.result.cut with
    | some _ => simp only [hc]; exact List.getElem?_eq_getElem hj
    | none =>
      simp only [hc]
      rw [List.getElem?_append_left hj]
      exact List.getElem?_eq_getElem hj
  have hlen : j.val < (arithmeticRows35 _ s k st q).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hr'
    cases hr'
  have hr : (arithmeticRows35 _ s k st q)[j.val] = q.result.rows[j.val] :=
    Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans hr')
  have slot : (sourceArithmetic36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[3*j.val+1]? =
      some (challengeInput q.result.rows[j.val].absorbed, q.result.rows[j.val].squeezed) := by
    rw [hrows, flatmap_fixed_slot36s _ 3 (fun z => by rfl) _ j.val 1 hlen (by omega), hr]
    rfl
  have hv := arith_value40 G k st reached j.val (by omega) _ _ slot _ rfl
  have cov := slot_cover40 G k st reached .arithmetic (Or.inr (Or.inl rfl)) (3*j.val+1) _ slot
  have rb := sumcheck_readback4 _ _ _ _ _ _ _ _ _ q.path
  refine ⟨?_,cov⟩
  rw [rb]
  simp only [initialCursor4, List.nil_append, List.getElem?_map]
  rw [List.getElem?_eq_getElem hj]
  simp only [Option.map_some]
  rw [hv]
  rfl


/-- The same on the transcript-challenge SLICE of the attempt (the decoder's reader), not the role tape. -/
theorem arith_alpha_tc41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (q : ArithmeticPrefix35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
    (j : Fin 10) (hj : j.val < q.result.rows.length) :
    q.result.cursor.alpha[j.val]? =
      some (alpha40 (tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1) j) := by
  obtain ⟨h,cov⟩ := arith_alpha41 G k st reached q j hj
  rw [h]
  unfold alpha40
  rw [tcReader40_eq _ _ _ _ cov (tc_arith_pos40 j.val), ← rhoT38_tc40 t k _ _ cov (tc_arith_pos40 j.val)]

/-- A sumcheck path cut at an extra mask fails the extra-mask test at the final alpha. -/
theorem sumcheck_cut_extra41 {C : Type} (a : Arith4 C) (columns : C) (sem : Semantic.Success)
    (x : AspisRR.Public) (H : Hash) (n r : Nat) (c : Cursor4) (o : SumResult4)
    (path : SumPath4 a columns sem x H n r c o) (r' : Nat) (hc : o.cut = some (.extraMask r')) :
    a.extraMaskOk r' o.cursor.alpha = false := by
  induction path with
  | terminal r c => split_ifs at hc <;> simp at hc
  | boundary n r c hb => simp at hc
  | extra n r c hb he =>
    simp only [Option.some.injEq,SumCut4.extraMask.injEq] at hc
    subst hc
    simpa [challenged4] using he
  | next n r c o hb he tail ih =>
    exact ih (by simpa [prepend4] using hc)

end ArithPartial41

#print axioms arith_alpha41

section SumCut41
open ComposeArithmetic24P ComposeArithmetic27P
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode

/-- The two refusals taken inside the arithmetic prefix: round-9 extra mask and equal circle points. -/
def SumCutOut41 : AttemptOutcome21 → Prop
  | .refused .extraMask9 => True
  | .refused .equalCirclePoints => True
  | _ => False

theorem postQuery_not_sumcut41 {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7)
    (p : Publication) : ¬ SumCutOut41 (postQuery21 s c p) := by
  unfold postQuery21
  split_ifs <;> simp [SumCutOut41]

theorem finish_sumcut41 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (hx : SumCutOut41 (finishAttempt21 s d pad rs o).outcome) :
    ∃ (ready : Ready) (run : Semantic.Run) (sem : Semantic.Success),
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome = .Accepted ready ∧
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).2 = some run ∧
      run.outcome = .success sem ∧
      (((finishAttempt21 s d pad rs o).outcome = .refused .extraMask9 → ∃ r, o.priorResult.cut = .sumcheck (.extraMask r)) ∧
       ((finishAttempt21 s d pad rs o).outcome = .refused .equalCirclePoints → o.priorResult.cut = .equalCirclePoints)) := by
  generalize hout : (finishAttempt21 s d pad rs o).outcome = out at hx ⊢
  unfold finishAttempt21 at hout
  dsimp only at hout
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => cases why <;> simp [ho,preludeFailure21] at hout <;> subst hout <;> simp [SumCutOut41] at hx
  | Accepted ready =>
    cases hr : p.2 with
    | none => simp [ho,hr] at hout; subst hout; simp [SumCutOut41] at hx
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        cases why with
        | prelude why => cases why <;> simp [ho,hr,hs,semanticFailure21,preludeFailure21] at hout <;> subst hout <;> simp [SumCutOut41] at hx
        | helper why => cases why <;> simp [ho,hr,hs,semanticFailure21] at hout <;> subst hout <;> simp [SumCutOut41] at hx
        | padding => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [SumCutOut41] at hx
        | helperLength => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [SumCutOut41] at hx
        | helperSum => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [SumCutOut41] at hx
      | success sem =>
        simp only [ho,hr,hs] at hout
        refine ⟨ready,run,sem,rfl,rfl,hs,?_⟩
        cases cut : o.priorResult.cut with
        | «prefix» => simp [cut] at hout; subst hout; simp [SumCutOut41] at hx
        | sumcheck why =>
          cases why with
          | boundary r => simp [cut] at hout; subst hout; simp [SumCutOut41] at hx
          | terminal => simp [cut] at hout; subst hout; simp [SumCutOut41] at hx
          | extraMask r =>
            simp [cut] at hout; subst hout
            exact ⟨fun _ => ⟨r,rfl⟩,(fun e => nomatch e)⟩
        | equalCirclePoints =>
          simp [cut] at hout; subst hout
          exact ⟨(fun e => nomatch e),fun _ => rfl⟩
        | success =>
          exfalso
          simp only [cut] at hout
          cases hop : o.opening with
          | none => simp [hop] at hout; subst hout; simp [SumCutOut41] at hx
          | some op =>
            simp only [hop] at hout
            cases ocut : op.cut <;> try (simp [ocut] at hout; subst hout; simp [SumCutOut41] at hx; done)
            cases hsc : o.priorResult.sumcheck with
            | none => simp [hsc,ocut] at hout; subst hout; simp [SumCutOut41] at hx
            | some sc =>
              cases hcir : o.priorResult.circle with
              | none => simp [hsc,hcir,ocut] at hout; subst hout; simp [SumCutOut41] at hx
              | some circ =>
                simp only [hsc,hcir,ocut] at hout
                cases hc : challenges7 sem sc circ op with
                | none => simp [hc,ocut] at hout; subst hout; simp [SumCutOut41] at hx
                | some c =>
                  simp only [hc,ocut] at hout
                  subst hout
                  exact postQuery_not_sumcut41 s c _ hx


theorem sumcut_body41 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (ready : Ready) (sem : Semantic.Success)
    (ha : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (hs : (semanticRun26 H s d ready).2.outcome = .success sem) :
    let M := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩
    let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)
    ∃ act, SumPath4 s.arith4 (s.arith4.columns (restrictMaterial4 M)) M.semantic s.publicInput H 10 0
        (initialCursor4 s.arith4 (s.arith4.columns (restrictMaterial4 M)) M.semantic) act ∧
      (∀ why, body.2.priorResult.cut = .sumcheck why → act.cut = some why) ∧
      (body.2.priorResult.cut = .equalCirclePoints → act.cut = none ∧
        (eval H (circleCode s.arith4 (s.arith4.columns (restrictMaterial4 M)) s.publicInput act.cursor)).2.z0 =
        (eval H (circleCode s.arith4 (s.arith4.columns (restrictMaterial4 M)) s.publicInput act.cursor)).2.z1) := by
  dsimp only
  have hm := (prefix_materials26 H s d ready sem ha hs).1
  have h4 := honestCode4_closed (fun _ : Unit => d) () s.publicInput s.history H
    s.helper s.padding s.encodeC2 s.maskSum s.arith4
  dsimp only at h4
  rw [hm] at h4
  obtain ⟨actual,path,he⟩ := h4
  refine ⟨actual,path,?_,?_⟩
  · intro why hc
    rw [six_priorResult26,he] at hc
    cases hcut : actual.cut with
    | some w =>
      simp only [closedSuffix4,hcut,finishSum4,Cut4.sumcheck.injEq] at hc
      rw [hc]
    | none =>
      simp only [closedSuffix4,hcut,finishCircle4] at hc
      split_ifs at hc
  · intro hc
    rw [six_priorResult26,he] at hc
    cases hcut : actual.cut with
    | some w => simp only [closedSuffix4,hcut,finishSum4,reduceCtorEq] at hc
    | none =>
      refine ⟨rfl,?_⟩
      simp only [closedSuffix4,hcut,finishCircle4] at hc
      rw [circleCode_eval]
      dsimp only
      split_ifs at hc with h
      exact of_decide_eq_true h

set_option maxRecDepth 16384 in
theorem arith_prefix41 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (hx : SumCutOut41 (eval H (attemptCode21 s k store)).2.outcome) :
    ∃ q : ArithmeticPrefix35 H s k store,
      ((eval H (attemptCode21 s k store)).2.outcome = .refused .extraMask9 →
        ∃ r, q.result.cut = some (.extraMask r)) ∧
      ((eval H (attemptCode21 s k store)).2.outcome = .refused .equalCirclePoints →
        q.result.cut = none ∧
        (eval H (circleCode (backbone21 s).arith4
          ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.z0 =
        (eval H (circleCode (backbone21 s).arith4
          ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.z1) := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at hx ⊢
  dsimp only at hx ⊢
  obtain ⟨ready,run,sem,ha,hv,hs,imp1,imp2⟩ := finish_sumcut41 s d pad body.1 body.2 hx
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho
    simp only [ho,eval_done26] at ha
    cases ha
  | Accepted actual =>
    have hacc := ho
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Accepted actual at hacc
    simp only [hacc,eval_bind,eval_done26] at hv
    have he : (semanticRun26 H {b with padding := pad} d actual).2 = run := Option.some.inj hv
    have hsem : (semanticRun26 H {b with padding := pad} d actual).2.outcome = .success sem := by
      rw [he]; exact hs
    have hm := (prefix_materials26 H (attemptInput27 H s k store) d actual sem ho hsem).1
    have entered : sourceMaterial335 H s k store =
        some (restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,actual,sem⟩) := by
      simp only [sourceMaterial335, sourcePrefix335]
      exact hm
    obtain ⟨act,path,hc1,hc2⟩ := sumcut_body41 H (attemptInput27 H s k store) d actual sem ho hsem
    refine ⟨⟨_,entered,act,path⟩,?_,?_⟩
    · intro hout
      obtain ⟨r,hr⟩ := imp1 hout
      exact ⟨r,hc1 _ hr⟩
    · intro hout
      exact hc2 (imp2 hout)


def ExhOut41 : AttemptOutcome21 → Prop
  | .refused .queryExhausted => True
  | _ => False

theorem postQuery_not_exh41 {C D : Type} (s : CallInputs21 C D) (c : PublicChallenges7)
    (p : Publication) : ¬ ExhOut41 (postQuery21 s c p) := by
  unfold postQuery21
  split_ifs <;> simp [ExhOut41]

theorem finish_exh41 {C D : Type} (s : CallInputs21 C D) (d : AttemptData)
    (pad : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (hx : ExhOut41 (finishAttempt21 s d pad rs o).outcome) :
    ∃ (ready : Ready) (run : Semantic.Run) (sem : Semantic.Success),
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).1.outcome = .Accepted ready ∧
      (prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum).2 = some run ∧
      run.outcome = .success sem ∧ o.priorResult.cut = .success ∧
      ∃ op, o.opening = some op ∧ op.cut = .queryExhausted := by
  generalize hout : (finishAttempt21 s d pad rs o).outcome = out at hx
  unfold finishAttempt21 at hout
  dsimp only at hout
  generalize hp : prefixRun7 d s.publicInput rs s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum = p at *
  cases ho : p.1.outcome with
  | Rejected why => cases why <;> simp [ho,preludeFailure21] at hout <;> subst hout <;> simp [ExhOut41] at hx
  | Accepted ready =>
    cases hr : p.2 with
    | none => simp [ho,hr] at hout; subst hout; simp [ExhOut41] at hx
    | some run =>
      cases hs : run.outcome with
      | stopped why =>
        cases why with
        | prelude why => cases why <;> simp [ho,hr,hs,semanticFailure21,preludeFailure21] at hout <;> subst hout <;> simp [ExhOut41] at hx
        | helper why => cases why <;> simp [ho,hr,hs,semanticFailure21] at hout <;> subst hout <;> simp [ExhOut41] at hx
        | padding => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [ExhOut41] at hx
        | helperLength => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [ExhOut41] at hx
        | helperSum => simp [ho,hr,hs,semanticFailure21] at hout; subst hout; simp [ExhOut41] at hx
      | success sem =>
        simp only [ho,hr,hs] at hout
        cases cut : o.priorResult.cut with
        | «prefix» => simp [cut] at hout; subst hout; simp [ExhOut41] at hx
        | sumcheck why => cases why <;> simp [cut] at hout <;> subst hout <;> simp [ExhOut41] at hx
        | equalCirclePoints => simp [cut] at hout; subst hout; simp [ExhOut41] at hx
        | success =>
          simp only [cut] at hout
          cases hop : o.opening with
          | none => simp [hop] at hout; subst hout; simp [ExhOut41] at hx
          | some op =>
            simp only [hop] at hout
            cases ocut : op.cut <;> try (simp [ocut] at hout; subst hout; simp [ExhOut41] at hx; done)
            · exact ⟨ready,run,sem,rfl,rfl,hs,rfl,op,rfl,ocut⟩
            · cases hsc : o.priorResult.sumcheck with
              | none => simp [hsc,ocut] at hout; subst hout; simp [ExhOut41] at hx
              | some sc =>
                cases hcir : o.priorResult.circle with
                | none => simp [hsc,hcir,ocut] at hout; subst hout; simp [ExhOut41] at hx
                | some circ =>
                  simp only [hsc,hcir,ocut] at hout
                  cases hc : challenges7 sem sc circ op with
                  | none => simp [hc,ocut] at hout; subst hout; simp [ExhOut41] at hx
                  | some c =>
                    simp only [hc,ocut] at hout
                    subst hout
                    exact absurd hx (postQuery_not_exh41 s c _)


theorem full_body41 {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData)
    (ready : Ready) (sem : Semantic.Success)
    (ha : (preludeRun26 H s d).2.outcome = .Accepted ready)
    (hs : (semanticRun26 H s d ready).2.outcome = .success sem)
    (hcut : (eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4 s.arith5)).2.priorResult.cut = .success) :
    let M := restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,ready,sem⟩
    ∃ act, SumPath4 s.arith4 (s.arith4.columns (restrictMaterial4 M)) M.semantic s.publicInput H 10 0
        (initialCursor4 s.arith4 (s.arith4.columns (restrictMaterial4 M)) M.semantic) act ∧
      act.cut = none ∧
      (eval H (circleCode s.arith4 (s.arith4.columns (restrictMaterial4 M)) s.publicInput act.cursor)).2.z0 ≠
      (eval H (circleCode s.arith4 (s.arith4.columns (restrictMaterial4 M)) s.publicInput act.cursor)).2.z1 := by
  dsimp only
  have hm := (prefix_materials26 H s d ready sem ha hs).1
  have h4 := honestCode4_closed (fun _ : Unit => d) () s.publicInput s.history H
    s.helper s.padding s.encodeC2 s.maskSum s.arith4
  dsimp only at h4
  rw [hm] at h4
  obtain ⟨actual,path,he⟩ := h4
  rw [six_priorResult26,he] at hcut
  cases hc : actual.cut with
  | some w => simp only [closedSuffix4,hc,finishSum4,reduceCtorEq] at hcut
  | none =>
    refine ⟨actual,path,hc,?_⟩
    simp only [closedSuffix4,hc,finishCircle4] at hcut
    rw [circleCode_eval]
    dsimp only
    intro hAB
    simp only [decide_eq_true_eq,ite_eq_right_iff,reduceCtorEq,imp_false] at hcut
    exact hcut hAB

set_option maxRecDepth 16384 in
theorem exh_prefix41 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (store : Store)
    (hx : ExhOut41 (eval H (attemptCode21 s k store)).2.outcome) :
    ∃ q : ArithmeticPrefix35 H s k store, q.result.cut = none ∧
      (eval H (circleCode (backbone21 s).arith4
        ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.z0 ≠
      (eval H (circleCode (backbone21 s).arith4
        ((backbone21 s).arith4.columns (restrictMaterial4 q.material)) s.publicInput q.result.cursor)).2.z1 ∧
      ∃ (m : Material5) (ctx : Context) (seed st' : State),
        sourceOpeningMaterial35 H s k store = some (m,ctx,seed,st') ∧
        (closedOpening6 (backbone21 s).arith5 m s.publicInput H s.variant st'
          (nonceId (s.data k).coins.1) ctx seed).cut = .queryExhausted := by
  let b := backbone21 s
  let d := attemptData7 b.data k store
  let pad := paddingAt14m H b (padding21 s) d
  let body := eval H (honestCode6 (fun _ : Unit => d) () s.publicInput s.history
    s.helper pad b.encodeC2 b.maskSum b.arith4 b.arith5)
  have hb : eval H (attemptCode21 s k store) =
      (body.1,finishAttempt21 s d pad body.1 body.2) := attempt_body26 H s k store
  rw [hb] at hx
  dsimp only at hx
  obtain ⟨ready,run,sem,ha,hv,hs,hcut,op,hop,hocut⟩ := finish_exh41 s d pad body.1 body.2 hx
  have hid := prefixRun7_identification9 d s.publicInput s.history H s.helper pad
    b.encodeC2 b.maskSum b.arith4 b.arith5
  change prefixRun7 d s.publicInput body.1 s.helper pad b.encodeC2 b.maskSum = _ at hid
  rw [hid] at ha hv
  simp only [prefixExecution9,eval_bind] at ha hv
  cases ho : (preludeRun26 H {b with padding := pad} d).2.outcome with
  | Rejected why =>
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Rejected why at ho
    simp only [ho,eval_done26] at ha
    cases ha
  | Accepted actual =>
    have hacc := ho
    change (eval H (preludeCode ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder
      d.available d.store)).2.outcome = .Accepted actual at hacc
    simp only [hacc,eval_bind,eval_done26] at hv
    have he : (semanticRun26 H {b with padding := pad} d actual).2 = run := Option.some.inj hv
    have hsem : (semanticRun26 H {b with padding := pad} d actual).2.outcome = .success sem := by
      rw [he]; exact hs
    have hm := (prefix_materials26 H (attemptInput27 H s k store) d actual sem ho hsem).1
    have entered : sourceMaterial335 H s k store =
        some (restrictMaterial4 ⟨s.publicInput,d.variant,d.witness,actual,sem⟩) := by
      simp only [sourceMaterial335, sourcePrefix335]
      exact hm
    obtain ⟨act,path,hnone,hdist⟩ := full_body41 H (attemptInput27 H s k store) d actual sem ho hsem hcut
    obtain ⟨m,ctx,seed,st',hmat,hop'⟩ := body_opening26 H (attemptInput27 H s k store) d op hop
    have opened : sourceOpeningMaterial35 H s k store = some (m,ctx,seed,st') := hmat
    refine ⟨⟨_,entered,act,path⟩,hnone,hdist,m,ctx,seed,st',opened,?_⟩
    have := hocut
    rw [hop',openingCode_eval] at this
    exact this

end SumCut41

#print axioms postQuery_not_sumcut41
#print axioms finish_sumcut41
#print axioms sumcut_body41
#print axioms arith_prefix41
#print axioms finish_exh41
#print axioms full_body41
#print axioms exh_prefix41

section RefusalGates41
open ComposeArithmetic24P ComposeArithmetic27P
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}

/-- A receipt of the global role run, its reached state and the actual evaluation, for any exit. -/
theorem receipt_setup41 (G : Glob38 s store sigma ρ) (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts) :
    ∃ usedStore : Store,
      Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store r.index usedStore ∧
      eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) (attemptCode21 s r.index usedStore) =
        (r.reads,r.result) := by
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have mem' : r ∈ (eval H (honestCallGuarded21 s store)).2.attempts := by
    rw [out_eq39 G]; exact member
  have call : (eval H (honestCallGuarded21 s store)).2 = (eval H (callCode21 s 8 0 store)).2 := by
    unfold honestCallGuarded21 honestCall21
    rw [if_pos G.precheck]
  rw [call] at mem'
  exact receipt_reached39 H s 8 0 store r mem'


/-- (3, extra-mask refusal) A receipt refused at the round-9 extra mask: the extra-mask gate of the decoded TC
slice FAILS; the ten alpha challenges are reached and equal the decoded alpha coordinates. -/
theorem extra_gate41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .refused .extraMask9) :
    ∃ hk : r.index < 8,
      (sourceGates32 s).extraMask9 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = false := by
  obtain ⟨hk,_⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  obtain ⟨usedStore,reached,actual⟩ := receipt_setup41 G r member
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have ho : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .refused .extraMask9 := by
    rw [actual]; exact hout
  have hx : SumCutOut41 (eval H (attemptCode21 s r.index usedStore)).2.outcome := by
    rw [ho]; trivial
  obtain ⟨q,h1,_⟩ := arith_prefix41 H s r.index usedStore hx
  obtain ⟨r',hr'⟩ := h1 ho
  have hf := sumcheck_cut_extra41 _ _ _ _ _ _ _ _ _ q.path r' hr'
  have cnt := (sumcheck_count4 _ _ _ _ _ _ _ _ _ q.path).1
  rw [hr'] at cnt
  simp only [sumCount4] at cnt
  have hr9 : r' = 9 := by
    by_contra hne
    have : (backbone21 s).arith4.extraMaskOk r' q.result.cursor.alpha = true := by
      simp [backbone21,liftArith421,hne]
    rw [this] at hf
    cases hf
  subst hr9
  have hf' : s.arith4.extraMaskOk q.result.cursor.alpha = false := by
    simpa [backbone21,liftArith421] using hf
  have hlen : q.result.rows.length = 10 := by omega
  have rb := sumcheck_readback4 _ _ _ _ _ _ _ _ _ q.path
  have alen : q.result.cursor.alpha.length = 10 := by
    rw [rb]; simp [initialCursor4,hlen]
  have hal : q.result.cursor.alpha =
      List.ofFn (alpha40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)) := by
    apply list_ofFn_eq40 _ _ alen
    intro i
    exact arith_alpha_tc41 t G r.index usedStore reached q i (by omega)
  have hm : (⟨r.index % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  rw [hm] at hal
  show s.arith4.extraMaskOk (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha = false
  have : (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha =
      q.result.cursor.alpha := by
    rw [hal]; rfl
  rw [this]
  exact hf'


/-- The two circle points of a reached complete sumcheck are the decoded circle coordinates (rows 10 and 11
of the arithmetic block, slots 31 and 34). -/
theorem arith_circle_tc41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (q : ArithmeticPrefix35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
    (hc : q.result.cut = none) :
    let circ := (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (circleCode (backbone21 s).arith4 ((backbone21 s).arith4.columns (restrictMaterial4 q.material))
        s.publicInput q.result.cursor)).2
    circ.z0 = z0v40 (tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1) ∧
    circ.z1 = z1v40 (tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1) := by
  intro circ
  have hrows := source_arithmetic_rows36s _ s k st q
  have cnt := (sumcheck_count4 _ _ _ _ _ _ _ _ _ q.path).1
  have hlen : q.result.rows.length = 10 := by simpa [sumCount4,hc] using cnt
  obtain ⟨u,v,hr,hz0,hz1⟩ : ∃ u v : Row4, circ.rows = [u,v] ∧ circ.z0 = circleSample4 false u.squeezed ∧
      circ.z1 = circleSample4 true v.squeezed := by
    simp only [circ]
    rw [circleCode_eval]
    exact ⟨_,_,rfl,rfl,rfl⟩
  have hrows' : arithmeticRows35 _ s k st q = q.result.rows ++ [u,v] := by
    unfold arithmeticRows35
    simp only [hc]
    rw [hr]
  rw [hrows'] at hrows
  have e10 : (q.result.rows ++ [u,v])[10]? = some u := by
    rw [List.getElem?_append_right (by omega), hlen]; rfl
  have e11 : (q.result.rows ++ [u,v])[11]? = some v := by
    rw [List.getElem?_append_right (by omega), hlen]; rfl
  have ib10 : 10 < (q.result.rows ++ [u,v]).length := by simp [hlen]
  have ib11 : 11 < (q.result.rows ++ [u,v]).length := by simp [hlen]
  have g10 : (q.result.rows ++ [u,v])[10]'ib10 = u :=
    Option.some.inj ((List.getElem?_eq_getElem ib10).symm.trans e10)
  have g11 : (q.result.rows ++ [u,v])[11]'ib11 = v :=
    Option.some.inj ((List.getElem?_eq_getElem ib11).symm.trans e11)
  have s10 : (sourceArithmetic36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[3*10+1]? =
      some (challengeInput u.absorbed, u.squeezed) := by
    rw [hrows, flatmap_fixed_slot36s _ 3 (fun z => by rfl) _ 10 1 ib10 (by omega), g10]
    rfl
  have s11 : (sourceArithmetic36s (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st).1[3*11+1]? =
      some (challengeInput v.absorbed, v.squeezed) := by
    rw [hrows, flatmap_fixed_slot36s _ 3 (fun z => by rfl) _ 11 1 ib11 (by omega), g11]
    rfl
  have v10 := arith_value40 G k st reached 10 (by omega) _ _ s10 _ rfl
  have v11 := arith_value40 G k st reached 11 (by omega) _ _ s11 _ rfl
  have c10 := slot_cover40 G k st reached .arithmetic (Or.inr (Or.inl rfl)) (3*10+1) _ s10
  have c11 := slot_cover40 G k st reached .arithmetic (Or.inr (Or.inl rfl)) (3*11+1) _ s11
  have p10 := tc_arith_pos40 10
  have p11 := tc_arith_pos40 11
  refine ⟨?_,?_⟩
  · rw [hz0]
    unfold z0v40
    rw [tcReader40_eq _ _ _ _ (by simpa using c10) (by simpa using p10), ← rhoT38_tc40 t k _ _ (by simpa using c10) (by simpa using p10)]
    simpa using congrArg (circleSample4 false) v10
  · rw [hz1]
    unfold z1v40
    rw [tcReader40_eq _ _ _ _ (by simpa using c11) (by simpa using p11), ← rhoT38_tc40 t k _ _ (by simpa using c11) (by simpa using p11)]
    simpa using congrArg (circleSample4 true) v11


/-- (3, equal-circle refusal) A receipt refused at equal circle points: the extra-mask gate PASSES and the
distinct-circles gate of the decoded TC slice FAILS. -/
theorem circle_gate41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .refused .equalCirclePoints) :
    ∃ hk : r.index < 8,
      (sourceGates32 s).extraMask9 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = true ∧
      (sourceGates32 s).distinctCircles (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = false := by
  obtain ⟨hk,_⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  obtain ⟨usedStore,reached,actual⟩ := receipt_setup41 G r member
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have ho : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .refused .equalCirclePoints := by
    rw [actual]; exact hout
  have hx : SumCutOut41 (eval H (attemptCode21 s r.index usedStore)).2.outcome := by
    rw [ho]; trivial
  obtain ⟨q,_,h2⟩ := arith_prefix41 H s r.index usedStore hx
  obtain ⟨hcut,hz⟩ := h2 ho
  have hf := sumcheck_last_extra41 _ _ _ _ _ 10 0 _ q.result q.path (by omega) hcut
  have hf' : s.arith4.extraMaskOk q.result.cursor.alpha = true := by
    simpa [backbone21,liftArith421] using hf
  have cnt := (sumcheck_count4 _ _ _ _ _ _ _ _ _ q.path).1
  have hlen : q.result.rows.length = 10 := by simpa [sumCount4,hcut] using cnt
  have rb := sumcheck_readback4 _ _ _ _ _ _ _ _ _ q.path
  have alen : q.result.cursor.alpha.length = 10 := by
    rw [rb]; simp [initialCursor4,hlen]
  have hal : q.result.cursor.alpha =
      List.ofFn (alpha40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)) := by
    apply list_ofFn_eq40 _ _ alen
    intro i
    exact arith_alpha_tc41 t G r.index usedStore reached q i (by omega)
  have hc := arith_circle_tc41 t G r.index usedStore reached q hcut
  have hm : (⟨r.index % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  rw [hm] at hal hc
  refine ⟨?_,?_⟩
  · show s.arith4.extraMaskOk (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha = true
    have : (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha =
        q.result.cursor.alpha := by
      rw [hal]; rfl
    rw [this]
    exact hf'
  · show decide ((decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z0 ≠
      (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z1) = false
    have e : (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z0 =
        (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z1 := by
      show z0v40 (tcReader40 (guarded33 s store) (t ⟨r.index,hk⟩).1) =
        z1v40 (tcReader40 (guarded33 s store) (t ⟨r.index,hk⟩).1)
      rw [← hc.1,← hc.2]
      exact hz
    simp [e]


end RefusalGates41

#print axioms receipt_setup41
#print axioms extra_gate41
#print axioms arith_circle_tc41
#print axioms circle_gate41
#print axioms arith_alpha_tc41
#print axioms sumcheck_cut_extra41

section OpeningExh41
open ComposeArithmetic24P ComposeArithmetic27P
variable {D : Type} (a : Arith5 D) (m : Material5) (x : AspisRR.Public) (H : Hash)
    (st : State) (attempt : Nat) (ctx : Context) (seed : State)

/-- A query-exhausted opening has both allocation values. -/
theorem opening_allocations_exh41
    (success : (closedOpening6 a m x H 2 st attempt ctx seed).cut = .queryExhausted) :
    ∃ (w : Vector5 1024) (word : Vector5 (2^18)),
      a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w ∧
      a.evaluate (q1Vector24 a m x H st w) = some word := by
  unfold closedOpening6 at success
  simp only [ne_eq,not_true_eq_false,ite_false] at success
  split at success
  · cases success
  · rename_i w hw
    split at success
    · cases success
    · rename_i word he
      refine ⟨w,word,?_,?_⟩
      · simpa only [kBlock24,gBlock24,qVector24,restrictMaterial5] using hw
      · simpa only [q1Vector24,a0Block24,kBlock24,gBlock24,qVector24,restrictMaterial5] using he

/-- Its query scanner is exhausted, and the opening has no rho block. -/
theorem opening_exhausted41 (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word)
    (hs : (closedOpening6 a m x H 2 st attempt ctx seed).cut = .queryExhausted) :
    (∃ p, (queryReceipt24 a m x H st attempt ctx seed w word).outcome = .exhausted p) ∧
    (closedOpening6 a m x H 2 st attempt ctx seed).start =
      [((OpeningFrame5.start 2 st).address, H (OpeningFrame5.start 2 st).address)] ∧
    (closedOpening6 a m x H 2 st attempt ctx seed).saltReads.length = 2*2^18 ∧
    (closedOpening6 a m x H 2 st attempt ctx seed).rho = none := by
  unfold closedOpening6 at hs ⊢
  simp only [ne_eq, not_true_eq_false, ite_false] at hs ⊢
  dsimp only [gBlock24, kBlock24, qVector24, a0Block24, q1Vector24, w1Vector24, a1Block24, finalVector24,
    queryReceipt24, foldedInput24] at hw he hs ⊢
  simp only [restrictMaterial5] at hw he hs ⊢
  simp only [hw, he] at hs ⊢
  generalize hqr : queryAnswers5 H _ _ = qr at hs ⊢
  cases hso : qr.outcome with
  | accepted p stt =>
    exfalso
    first
      | (simp only [hso] at hs; done)
      | (simp only [hso] at hs; cases hs; done)
      | (simp [hso] at hs; done)
      | (cases hs; done)
      | contradiction
  | exhausted p =>
    simp only [hso]
    refine ⟨⟨p,rfl⟩, ?_, ?_, rfl⟩
    · first | rfl | trivial
    · exact salt_len40 H ctx seed 0x72


theorem opening_tail_exh41 (w : Vector5 1024) (word : Vector5 (2^18))
    (hw : a.weights (restrictMaterial5 m) (ordinarySample5 (kBlock24 a m x H st).squeezed) = some w)
    (he : a.evaluate (q1Vector24 a m x H st w) = some word)
    (hs : (closedOpening6 a m x H 2 st attempt ctx seed).cut = .queryExhausted) :
    let T := (closedOpening6 a m x H 2 st attempt ctx seed).reads x
    (∃ (bf : State) (pl : Bytes), pl.length = 2048 ∧ T[B40+12]? = some ((OpeningFrame5.absorb bf 31 pl).address,
      (queryReceipt24 a m x H st attempt ctx seed w word).absorbed)) ∧
    (∀ b, b < 8 → ∃ a' v a'' v', T[B40+13+2*b]? = some (a', v) ∧ T[B40+14+2*b]? = some (a'', v') ∧
      v = ((queryReceipt24 a m x H st attempt ctx seed w word).pairs[b]?.map Pair5.squeezed).getD (fun _ => 0) ∧
      v' = ((queryReceipt24 a m x H st attempt ctx seed w word).pairs[b]?.map Pair5.advanced).getD (fun _ => 0) ∧
      (∃ u, a' = challengeInput u) ∧ (∃ u, a'' = advanceInput u)) := by
  intro T
  have hn := opening_normal24 a m x H st attempt ctx seed w word hw he
  dsimp only at hn
  rw [openingCode_eval] at hn
  dsimp only at hn
  obtain ⟨hf, hsec, hq, htree, _, _⟩ := hn
  obtain ⟨_, hstart, hsalt, hrho⟩ := opening_exhausted41 a m x H st attempt ctx seed w word hw he hs
  have hT : T = [((OpeningFrame5.start 2 st).address, H (OpeningFrame5.start 2 st).address)] ++
      ((gBlock24 a m x H st).reads ++ ((kBlock24 a m x H st).reads ++ (a0Block24 a m x H st w).reads)) ++
      (closedOpening6 a m x H 2 st attempt ctx seed).saltReads ++ sreads x (closedOpening6 a m x H 2 st attempt ctx seed).tree ++
      (a1Block24 a m x H st attempt ctx seed w word).reads ++
      (queryReceipt24 a m x H st attempt ctx seed w word).reads := by
    simp only [T, OpeningResult6.reads, hf, hsec, hq, hrho, hstart, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
  have htl : (sreads x (closedOpening6 a m x H 2 st attempt ctx seed).tree).length = PModel.offset 18 19 := by
    rw [htree]
    exact fold_tree_len40 x H _
  have hB := B40_eq
  have hA := A40_eq
  have ho := height18_count36s
  let X : List (Bytes × State) :=
    [((OpeningFrame5.start 2 st).address, H (OpeningFrame5.start 2 st).address)] ++
      ((gBlock24 a m x H st).reads ++ ((kBlock24 a m x H st).reads ++ (a0Block24 a m x H st w).reads)) ++
      (closedOpening6 a m x H 2 st attempt ctx seed).saltReads ++
      sreads x (closedOpening6 a m x H 2 st attempt ctx seed).tree
  have hXl : X.length = B40 + 9 := by
    simp only [X, List.length_append, List.length_cons, List.length_nil, Block5.reads, hsalt, htl]
    omega
  have hT2 : T = X ++ ((a1Block24 a m x H st attempt ctx seed w word).reads ++
      (queryReceipt24 a m x H st attempt ctx seed w word).reads) := by
    rw [hT]
    simp only [X, List.append_assoc]
  have slot : ∀ n, T[B40 + 9 + n]? = ((a1Block24 a m x H st attempt ctx seed w word).reads ++
      (queryReceipt24 a m x H st attempt ctx seed w word).reads)[n]? := by
    intro n
    rw [hT2, ← hXl]
    exact app_slot40 _ _ X.length n rfl
  have hpl : (queryReceipt24 a m x H st attempt ctx seed w word).pairs.length = 8 := by
    unfold queryReceipt24
    simp only [queryAnswers5, pairsAnswers5_length]
  have hpay : (queryReceipt24 a m x H st attempt ctx seed w word).payload.length = 2048 := by
    unfold queryReceipt24
    simp only [queryAnswers5]
    exact (a.encode (finalVector24 a m x H st attempt ctx seed w word)).property
  generalize queryReceipt24 a m x H st attempt ctx seed w word = qr at slot hpl hpay ⊢
  generalize a1Block24 a m x H st attempt ctx seed w word = b1 at slot ⊢
  refine ⟨?_, ?_⟩
  · refine ⟨qr.before, qr.payload, hpay, ?_⟩
    rw [show B40 + 12 = B40 + 9 + 3 by omega, slot]
    simp [Block5.reads, QueryReceipt5.reads]
  · intro b hb
    have hbl : b < qr.pairs.length := by omega
    obtain ⟨pr, hpr⟩ : ∃ pr, qr.pairs[b]? = some pr := ⟨qr.pairs[b], List.getElem?_eq_getElem hbl⟩
    have hpr' : qr.pairs[b] = pr := Option.some.inj ((List.getElem?_eq_getElem hbl).symm.trans hpr)
    have q0 : qr.reads[1 + (2*b+0)]? = (Pair5.reads qr.pairs[b])[0]? := by
      have := qr_pair_slot40 qr [] b 0 hbl (by omega)
      rwa [List.append_nil] at this
    have q1 : qr.reads[1 + (2*b+1)]? = (Pair5.reads qr.pairs[b])[1]? := by
      have := qr_pair_slot40 qr [] b 1 hbl (by omega)
      rwa [List.append_nil] at this
    refine ⟨(OpeningFrame5.squeeze pr.before).address, pr.squeezed, (OpeningFrame5.advance pr.before).address,
      pr.advanced, ?_, ?_, ?_, ?_, ⟨pr.before, rfl⟩, ⟨pr.before, rfl⟩⟩
    · rw [show B40 + 13 + 2*b = B40 + 9 + (3 + (1 + (2*b+0))) by omega, slot,
        app_slot40 _ _ 3 _ (by simp [Block5.reads]), q0, hpr']
      rfl
    · rw [show B40 + 14 + 2*b = B40 + 9 + (3 + (1 + (2*b+1))) by omega, slot,
        app_slot40 _ _ 3 _ (by simp [Block5.reads]), q1, hpr']
      rfl
    · rw [hpr]; rfl
    · rw [hpr]; rfl

end OpeningExh41

#print axioms opening_allocations_exh41
#print axioms opening_exhausted41
#print axioms opening_tail_exh41

section ScannerGate41
open ComposeArithmetic24P ComposeArithmetic27P
variable {C D Pi : Type} {s : CallInputs21 C D} {store : Store} {sigma : ↥(sourceShared35 s store) → State}
  {ρ : Occurrence33 → State}

/-- (3, scanner refusal) A receipt refused with an exhausted query scanner: the extra-mask and distinct-circle
gates PASS and the scanner gate (accepted flag) of the decoded TC slice FAILS. -/
theorem exh_gate41 (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (r : AttemptReceipt21) (member : r ∈ G.g.out.attempts)
    (hout : r.result.outcome = .refused .queryExhausted) :
    ∃ hk : r.index < 8,
      (sourceGates32 s).extraMask9 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = true ∧
      (sourceGates32 s).distinctCircles (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = true ∧
      (sourceGates32 s).queryAccepted (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1) = false := by
  obtain ⟨hk,_⟩ := receipts_ia41 G r member
  refine ⟨hk,?_⟩
  obtain ⟨usedStore,reached,actual⟩ := receipt_setup41 G r member
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  have ho : (eval H (attemptCode21 s r.index usedStore)).2.outcome = .refused .queryExhausted := by
    rw [actual]; exact hout
  have hx : ExhOut41 (eval H (attemptCode21 s r.index usedStore)).2.outcome := by
    rw [ho]; trivial
  obtain ⟨q,hnone,hdist,m,ctx,seed,st',opened,hcut⟩ := exh_prefix41 H s r.index usedStore hx
  have hf := sumcheck_last_extra41 _ _ _ _ _ 10 0 _ q.result q.path (by omega) hnone
  have hf' : s.arith4.extraMaskOk q.result.cursor.alpha = true := by
    simpa [backbone21,liftArith421] using hf
  have cnt := (sumcheck_count4 _ _ _ _ _ _ _ _ _ q.path).1
  have hlen : q.result.rows.length = 10 := by simpa [sumCount4,hnone] using cnt
  have rb := sumcheck_readback4 _ _ _ _ _ _ _ _ _ q.path
  have alen : q.result.cursor.alpha.length = 10 := by
    rw [rb]; simp [initialCursor4,hlen]
  have hal : q.result.cursor.alpha =
      List.ofFn (alpha40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)) := by
    apply list_ofFn_eq40 _ _ alen
    intro i
    exact arith_alpha_tc41 t G r.index usedStore reached q i (by omega)
  have hc := arith_circle_tc41 t G r.index usedStore reached q hnone
  -- the scanner
  have hv : s.variant = 2 := by
    by_contra hne
    unfold closedOpening6 at hcut
    rw [if_pos hne] at hcut
    simp [emptyOpening6] at hcut
  rw [hv] at hcut
  have hread := source_opening_closed_reads36s H s r.index usedStore
  rw [opened] at hread
  dsimp only at hread
  rw [hv] at hread
  obtain ⟨w,word,hw,he⟩ := opening_allocations_exh41 (backbone21 s).arith5 m s.publicInput H st'
    (nonceId (s.data r.index).coins.1) ctx seed hcut
  obtain ⟨⟨pex,hpex⟩,_⟩ := opening_exhausted41 (backbone21 s).arith5 m s.publicInput H st'
    (nonceId (s.data r.index).coins.1) ctx seed w word hw he hcut
  obtain ⟨⟨bf,pl,hpl2,eabs⟩,hpairs⟩ := opening_tail_exh41 (backbone21 s).arith5 m s.publicInput H st'
    (nonceId (s.data r.index).coins.1) ctx seed w word hw he hcut
  rw [← hread] at eabs hpairs
  generalize hqrdef : queryReceipt24 (backbone21 s).arith5 m s.publicInput H st'
    (nonceId (s.data r.index).coins.1) ctx seed w word = qr at hpex eabs hpairs
  have hpl : qr.pairs.length = 8 := by
    rw [← hqrdef]
    unfold queryReceipt24
    simp only [queryAnswers5, pairsAnswers5_length]
  have sq : ∀ (a : Bytes) (u : State), a = challengeInput u →
      Shape35 s.publicInput.pubBytes.length .squeeze a := by
    intro a u hu; rw [hu]; exact squeeze_shape35 _ _
  have adv : ∀ (a : Bytes) (u : State), a = advanceInput u →
      Shape35 s.publicInput.pubBytes.length .advance a := by
    intro a u hu; rw [hu]; exact advance_shape35 _ _
  have vab := opening_value40 G r.index usedStore reached (B40+12) (tc_open_pos40 _ (by omega)) _ qr.absorbed eabs
    (openingKind35 31) (source_opening_shape35 _ bf 31 pl (by omega) (by omega)
      (by simp [openingPayloadWidth35, hpl2])) (by decide)
  have cab := slot_cover40 G r.index usedStore reached .opening (Or.inr (Or.inr rfl)) (B40+12) _ eabs
  have hpair : ∀ b, b < 8 →
      ((qr.pairs[b]?.map Pair5.squeezed).getD (fun _ => 0) = rhoT38 s store t (r.index, .opening, B40+13+2*b) ∧
       (rhoT38 s store t (r.index, .opening, B40+13+2*b) = tcReader40 (guarded33 s store)
          (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1 .opening (B40+13+2*b))) ∧
      ((qr.pairs[b]?.map Pair5.advanced).getD (fun _ => 0) = rhoT38 s store t (r.index, .opening, B40+14+2*b) ∧
       (rhoT38 s store t (r.index, .opening, B40+14+2*b) = tcReader40 (guarded33 s store)
          (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1 .opening (B40+14+2*b))) := by
    intro b hb
    obtain ⟨pa, pv, pa', pv', es, ea, hsq, hav, ush, ash⟩ := hpairs b hb
    obtain ⟨u, hu⟩ := ush
    obtain ⟨u', hu'⟩ := ash
    have x1 := opening_value40 G r.index usedStore reached (B40+13+2*b) (tc_open_pos40 _ (by omega)) pa pv es _
      (sq _ _ hu) (by decide)
    have x2 := opening_value40 G r.index usedStore reached (B40+14+2*b) (tc_open_pos40 _ (by omega)) pa' pv' ea _
      (adv _ _ hu') (by decide)
    have c1 := slot_cover40 G r.index usedStore reached .opening (Or.inr (Or.inr rfl)) _ _ es
    have c2 := slot_cover40 G r.index usedStore reached .opening (Or.inr (Or.inr rfl)) _ _ ea
    refine ⟨⟨hsq.symm.trans x1,?_⟩,⟨hav.symm.trans x2,?_⟩⟩
    · rw [tcReader40_eq _ _ _ _ c1 (tc_open_pos40 _ (by omega)), ← rhoT38_tc40 t r.index _ _ c1 (tc_open_pos40 _ (by omega))]
    · rw [tcReader40_eq _ _ _ _ c2 (tc_open_pos40 _ (by omega)), ← rhoT38_tc40 t r.index _ _ c2 (tc_open_pos40 _ (by omega))]
  have hab : rhoT38 s store t (r.index, .opening, B40+12) = tcReader40 (guarded33 s store)
      (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1 .opening (B40+12) := by
    rw [tcReader40_eq _ _ _ _ cab (tc_open_pos40 _ (by omega)), ← rhoT38_tc40 t r.index _ _ cab (tc_open_pos40 _ (by omega))]
  have hout' : queryOut40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1) =
      qr.outcome := by
    unfold queryOut40
    rw [← hab, ← vab]
    show scanPairs5 _ [] qr.absorbed = scanPairs5 qr.pairs [] qr.absorbed
    have hlen2 : (pairs40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1)).length =
        qr.pairs.length := by
      simp [pairs40, hpl]
    refine scan_congr40 _ _ hlen2 ?_ _ _
    intro i hi
    have hi8 : i < 8 := by simpa [pairs40] using hi
    have hpi := hpair i hi8
    have hip : i < qr.pairs.length := by omega
    have e1' : qr.pairs[i]? = some qr.pairs[i] := List.getElem?_eq_getElem hip
    rw [e1'] at hpi
    simp only [Option.map_some, Option.getD_some] at hpi
    simp only [pairs40, List.getElem_map, List.getElem_range]
    refine ⟨?_,?_⟩
    · rw [← hpi.1.2, ← hpi.1.1]
    · rw [← hpi.2.2, ← hpi.2.1]
  have hm : (⟨r.index % 8,Nat.mod_lt _ (by omega)⟩ : Fin 8) = ⟨r.index,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  have hacc : accepted40 (tcReader40 (guarded33 s store) (t ⟨r.index % 8, Nat.mod_lt _ (by omega)⟩).1) = false := by
    unfold accepted40
    rw [hout',hpex]
  rw [hm] at hal hc hacc
  refine ⟨?_,?_,?_⟩
  · show s.arith4.extraMaskOk (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha = true
    have : (unpack_public27 (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1).alpha =
        q.result.cursor.alpha := by
      rw [hal]; rfl
    rw [this]
    exact hf'
  · show decide ((decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z0 ≠
      (decodeTC40 (guarded33 s store) (t ⟨r.index,hk⟩).1).1.z1) = true
    apply decide_eq_true
    show z0v40 (tcReader40 (guarded33 s store) (t ⟨r.index,hk⟩).1) ≠
      z1v40 (tcReader40 (guarded33 s store) (t ⟨r.index,hk⟩).1)
    rw [← hc.1,← hc.2]
    exact hdist
  · exact hacc

end ScannerGate41

#print axioms exh_gate41

end PTOP.ComposeStagedMatch41P
end
