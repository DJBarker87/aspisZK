import AspisRRIdxGameModel
import AspisRROwnFreeInline
import PublicNativeWire

/-! Step (3): Tagged-coin coupling (`TaggedCoins`, `untag`, `untag_inClass`, and
`fnGame_redirectContract_iff_ownRealLog_untag`). For every draw whose real coins are
tagged on all calls below the call budget, `IdxRedirectContract` on `fnLog` with
`Fmodel` is equivalent (`↔`) to `RedirectContract` on `ownRealLog` of `untag` with
`MultiTable.provider`, for every verdict function and own prover. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRIdxGame

open Classical
open V1Close ManySpend ManySpend.PublicProvider ManySpend.Multi ManySpend.MultiTable
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open AspisRR.RealCoupling AspisRR.RealStatement AspisRR.BlitzEvent
open AspisRR.RustGame AspisRROwnFree

/-- A coin vector `pc : PC50` is tagged by `tag : State → Nat` if `tag` recovers
the attempt index `k` from attempt `k`'s nonce `(publicCoins pc k).1` for all `k < 8`. -/
def TaggedCoins (tag : State → Nat) (pc : PC50) : Prop :=
  ∀ k : Nat, k < 8 → tag (publicCoins pc k).1 = k

/-- Every published attempt index of `honestCallGuarded21` is strictly below `8`. -/
theorem honestCallGuarded21_published_lt_8 {C D : Type} (s : CallInputs21 C D)
    (store : NonceStore) (H : Bytes → State) (k : Nat) (p : PVSim.Causal.Publication)
    (h : (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 s store)).2.outcome =
      .published k p) :
    k < 8 := by
  have he := PTOP.ComposeSeparation36sP.erase_eval36s H (PTOP.ComposeFactor33P.guarded33 s store)
  rw [ManySpend.OperationalJoin.guarded_program] at he
  have h2 :
      (AspisV8R19.MemoizedProgramLaw.eval (PTOP.ComposeSeparation36sP.nativeLabelHash36s H)
        (PTOP.ComposeFactor33P.guarded33 s store)).2.outcome = .published k p := by
    rw [← congrArg (fun z => z.2.outcome) he]
    exact h
  exact ManySpend.PublicProvider.native_published_index s store H k p h2

/-- Under `TaggedCoins tag pc`, forgetting the attempt index from `Fmodel`'s reply
and re-attaching `tag w.usedKey` recovers `Fmodel`'s reply exactly. -/
theorem Fmodel_reply_retag
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    (serialize : PVSim.Causal.Serializer8)
    (tag : State → Nat) (r : ManySpend.Request) (H : Bytes → State) (pc : PC50)
    (store : NonceStore) (htag : TaggedCoins tag pc) :
    let fm := Fmodel rows fallback entry serialize r H pc store
    (fm.1.map Prod.fst).map (fun w => (w, tag w.usedKey)) = fm.1 := by
  dsimp only [Fmodel, ManySpend.AttProvider.nativeReply]
  let x := r.publicInput
  let w := Multi.scheduleFamily rows entry r.note
  let j := Multi.lookup rows fallback x
  let row := rows j
  let P := row.protocol
  cases hout :
    (AspisV8R19.MemoizedProgramLaw.eval H
      (honestCallGuarded21 (withCoins50
        (ManySpend.input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
          P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          row.aw row.ae w x row.wallet.history) pc) store)).2.outcome with
  | published k p =>
      have hk : k < 8 := honestCallGuarded21_published_lt_8 _ store H k p hout
      simp only [Option.map_some, ManySpend2.AspisPublication.wire, htag k hk]
  | exhausted => rfl
  | invalidPublic => rfl
  | invalidVariant => rfl
  | terminal => rfl

section Untag

variable {Public W W' Request Publication Sub Q A Ctx : Type}

/-- Embed a `.prove`-free `CtxCampaign` into `OwnCampaign`. -/
def ctxToOwn :
    CtxCampaign Public Request Publication Sub Q A Ctx →
    OwnCampaign Public W' Request Publication Sub Q A Ctx
  | .stop b => .stop b
  | .ask q next => .ask q (fun a => ctxToOwn (next a))
  | .call r deliver next => .call r deliver (fun y => ctxToOwn (next y))
  | .submit code next => .submit code (fun v => ctxToOwn (next v))
  | .advance proposed next => .advance proposed (ctxToOwn next)

theorem ownCampBounded_ctxToOwn
    (own' : Nat → Ctx → Public → W' → Program Q A (Reply Publication)) :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) (q k n : Nat),
      CtxCampBounded q k n C → OwnCampBounded own' q k n (ctxToOwn C)
  | .stop _, _, _, _, _ => trivial
  | .ask _ next, 0, _, _, h => False.elim h
  | .ask _ next, q + 1, k, n, h => fun a => ownCampBounded_ctxToOwn own' (next a) q k n (h a)
  | .call _ _ _, _, _, 0, h => False.elim h
  | .call _ _ next, q, k, n + 1, h => fun y => ownCampBounded_ctxToOwn own' (next y) q k n (h y)
  | .submit _ _, _, 0, _, h => False.elim h
  | .submit code next, q, k + 1, n, h => by
      rcases h with ⟨q1, q2, hsum, hcode, hnext⟩
      exact ⟨q1, q2, hsum, hcode, fun v => ownCampBounded_ctxToOwn own' (next v) q2 k n (hnext v)⟩
  | .advance _ next, q, k, n, h => ownCampBounded_ctxToOwn own' next q k n h

theorem ownGame_ctxToOwn
    {Secrets Witness Store SimStore Seed Sample SimSample : Type}
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (contextStep : Ctx → Ctx → Ctx) (pubOf : Sub → Publication)
    (verdict : (Q → A) → Sub → Bool)
    (own' : Nat → Ctx → Public → W' → Program Q A (Reply Publication))
    (d : Draw Secrets Q A Seed) :
    ∀ (C : CtxCampaign Public Request Publication Sub Q A Ctx) (c : Ctx) (st : Store)
      (i j o : Nat),
      ownGame P contextStep pubOf verdict own' d (ctxToOwn C) c st i j o =
      ctxGame P contextStep pubOf verdict d C c st i j
  | .stop _, _, _, _, _, _ => rfl
  | .ask q next, c, st, i, j, o => by
      simp only [ctxToOwn, ownGame, ctxGame]
      congr 1; funext a
      exact ownGame_ctxToOwn P contextStep pubOf verdict own' d (next a) c (P.observeRead q a st) i j o
  | .call r deliver next, c, st, i, j, o => by
      simp only [ctxToOwn, ownGame, ctxGame]
      congr 1; funext z; congr 1
      exact ownGame_ctxToOwn P contextStep pubOf verdict own' d
        (next (if deliver then some z.1 else none)) c z.2 (i + 1) j o
  | .submit code next, c, st, i, j, o => by
      simp only [ctxToOwn, ownGame, ctxGame]
      congr 1; funext z; congr 1
      exact ownGame_ctxToOwn P contextStep pubOf verdict own' d
        (next (verdict d.oracle z.1)) c z.2 i (j + 1) o
  | .advance proposed next, c, st, i, j, o => by
      simp only [ctxToOwn, ownGame, ctxGame]
      congr 1
      exact ownGame_ctxToOwn P contextStep pubOf verdict own' d next (contextStep c proposed) st i j o

/-- Transform a `CtxCampaign` expecting `WireI` replies into one expecting unindexed
`Publication` replies, feeding `(w, tag w.usedKey)` on each delivered `some w`. -/
def untagCtx (tag : State → Nat) :
    CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx →
    CtxCampaign AspisRR.Public ManySpend.Request ManySpend2.AspisPublication.Publication Sub Bytes State Ctx
  | .stop b => .stop b
  | .ask q next => .ask q (fun a => untagCtx tag (next a))
  | .call r deliver next =>
      .call r deliver (fun optRep =>
        untagCtx tag (next (optRep.map (Option.map (fun w => (w, tag w.usedKey))))))
  | .submit code next => .submit code (fun v => untagCtx tag (next v))
  | .advance proposed next => .advance proposed (untagCtx tag next)

theorem untagCtx_inlineCtxProg {R : Type} (tag : State → Nat) (p : Program Bytes State R)
    (cont : R → CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx) :
    untagCtx tag (inlineCtxProg p cont) =
      inlineCtxProg p (fun r => untagCtx tag (cont r)) := by
  induction p with
  | done r => rfl
  | ask q next ih =>
      simp only [inlineCtxProg, untagCtx]
      congr 1; funext a; exact ih a

theorem ctxCampBounded_untagCtx (tag : State → Nat) :
    ∀ (C : CtxCampaign AspisRR.Public ManySpend.Request WireI Sub Bytes State Ctx) (q k n : Nat),
      CtxCampBounded q k n C → CtxCampBounded q k n (untagCtx tag C)
  | .stop _, _, _, _, _ => trivial
  | .ask _ next, 0, _, _, h => False.elim h
  | .ask _ next, q + 1, k, n, h => fun a => ctxCampBounded_untagCtx tag (next a) q k n (h a)
  | .call _ _ _, _, _, 0, h => False.elim h
  | .call _ _ next, q, k, n + 1, h => fun optRep =>
      ctxCampBounded_untagCtx tag (next (optRep.map (Option.map (fun w => (w, tag w.usedKey)))))
        q k n (h _)
  | .submit _ _, _, 0, _, h => False.elim h
  | .submit code next, q, k + 1, n, h => by
      rcases h with ⟨q1, q2, hsum, hcode, hnext⟩
      exact ⟨q1, q2, hsum, hcode, fun v => ctxCampBounded_untagCtx tag (next v) q2 k n (hnext v)⟩
  | .advance _ next, q, k, n, h => ctxCampBounded_untagCtx tag next q k n h

/-- Untag an indexed `OwnCampaign` into an unindexed `OwnCampaign`: first inline all
`.prove` steps with `inlineFree`, then attach `tag w.usedKey` on delivered replies,
and embed back into `OwnCampaign`. -/
def untag (tag : State → Nat) (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (c : Ctx)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State Ctx) :
    OwnCampaign AspisRR.Public W' ManySpend.Request ManySpend2.AspisPublication.Publication Sub Bytes State Ctx :=
  ctxToOwn (untagCtx tag (inlineFree contextStep own A c 0))

/-- `untag` preserves the budget class for any own-prover family `own'`. -/
theorem untag_inClass (tag : State → Nat) (contextStep : Ctx → Ctx → Ctx)
    (own : Nat → Ctx → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (own' : Nat → Ctx → AspisRR.Public → W' →
      Program Bytes State (Reply ManySpend2.AspisPublication.Publication))
    (b : HonestCall.Budget) (c : Ctx)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State Ctx)
    (hA : OwnInClass own b A) :
    OwnInClass own' b (untag (W' := W') tag contextStep own c A) :=
  ownCampBounded_ctxToOwn own' _ b.work b.submissions b.calls
    (ctxCampBounded_untagCtx tag _ b.work b.submissions b.calls
      (ctxCampBounded_inlineFree contextStep own A b.work b.submissions b.calls c 0 hA))

end Untag

section Projections

variable {Public Request Publication Q A Ctx Statement Nullifier : Type}

/-- Accepted submitted statements projected from a log via `pubStmt`. -/
def acceptedPubStmts (pubStmt : Publication → Public)
    (L : List (Entry Public Request Publication Q A Ctx)) : List Public :=
  L.filterMap fun
    | .event (.submitted _ pub true) => some (pubStmt pub)
    | _ => none

theorem fnRedirectContract_iff_acceptedPubStmts
    (pubStmt : Publication → Public)
    (V : PublicParser Public Statement Nullifier)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    FnRedirectContract pubStmt V L ↔
      ∃ x ∈ acceptedPubStmts pubStmt L, ∃ s,
        V.parse x = some s ∧ s ∉ honestBook V L ∧ ∃ u ∈ honestBook V L, shares V s u := by
  constructor
  · rintro ⟨k, pub, s, hvis, hparse, hnot, hshares⟩
    have hmem : Seen.verdict pub true ∈ visible L := List.mem_of_getElem? hvis
    rw [visible, List.mem_filterMap] at hmem
    rcases hmem with ⟨e, he, hvisE⟩
    cases e with
    | read origin q a =>
        cases origin <;> simp [visibleEntry] at hvisE
    | event ev =>
        cases ev with
        | submitted j pub' b =>
            simp only [visibleEntry, Option.some.injEq, Seen.verdict.injEq] at hvisE
            rcases hvisE with ⟨hpub, hb⟩
            subst hpub; subst hb
            exact ⟨pubStmt pub',
              List.mem_filterMap.mpr ⟨.event (.submitted j pub' true), he, rfl⟩,
              s, hparse, hnot, hshares⟩
        | request _ _ _ => simp [visibleEntry] at hvisE
        | checked _ _ _ => simp [visibleEntry] at hvisE
        | samplerStarts _ => simp [visibleEntry] at hvisE
        | codeStarts _ => simp [visibleEntry] at hvisE
        | replyReturned _ _ deliver => cases deliver <;> simp [visibleEntry] at hvisE
        | ownReply _ _ => simp [visibleEntry] at hvisE
        | contextChanged _ => simp [visibleEntry] at hvisE
  · rintro ⟨x, hx, s, hparse, hnot, hshares⟩
    rw [acceptedPubStmts, List.mem_filterMap] at hx
    rcases hx with ⟨e, he, hsub⟩
    cases e with
    | read _ _ _ => simp at hsub
    | event ev =>
        cases ev with
        | submitted j pub b =>
            cases b with
            | false => simp at hsub
            | true =>
                simp only [Option.some.injEq] at hsub
                have hmem : Seen.verdict pub true ∈ visible L :=
                  List.mem_filterMap.mpr ⟨.event (.submitted j pub true), he, rfl⟩
                rcases List.mem_iff_getElem?.mp hmem with ⟨k, hk⟩
                exact ⟨k, pub, s, hk, hsub ▸ hparse, hnot, hshares⟩
        | request _ _ _ => simp at hsub
        | checked _ _ _ => simp at hsub
        | samplerStarts _ => simp at hsub
        | codeStarts _ => simp at hsub
        | replyReturned _ _ _ => simp at hsub
        | ownReply _ _ => simp at hsub
        | contextChanged _ => simp at hsub

theorem honestStatements_append
    (L1 L2 : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (L1 ++ L2) = honestStatements L1 ++ honestStatements L2 :=
  List.filterMap_append

theorem acceptedPubStmts_append (pubStmt : Publication → Public)
    (L1 L2 : List (Entry Public Request Publication Q A Ctx)) :
    acceptedPubStmts pubStmt (L1 ++ L2) =
      acceptedPubStmts pubStmt L1 ++ acceptedPubStmts pubStmt L2 :=
  List.filterMap_append

theorem honestStatements_cons (e : Entry Public Request Publication Q A Ctx)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    honestStatements (e :: L) =
      (match e with | .event (.checked _ x true) => [x] | _ => []) ++ honestStatements L := by
  cases e with
  | read _ _ _ => rfl
  | event ev =>
      cases ev with
      | checked _ _ b => cases b <;> rfl
      | request _ _ _ => rfl
      | samplerStarts _ => rfl
      | codeStarts _ => rfl
      | replyReturned _ _ _ => rfl
      | ownReply _ _ => rfl
      | submitted _ _ _ => rfl
      | contextChanged _ => rfl

theorem acceptedPubStmts_cons (pubStmt : Publication → Public)
    (e : Entry Public Request Publication Q A Ctx)
    (L : List (Entry Public Request Publication Q A Ctx)) :
    acceptedPubStmts pubStmt (e :: L) =
      (match e with | .event (.submitted _ pub true) => [pubStmt pub] | _ => []) ++
        acceptedPubStmts pubStmt L := by
  cases e with
  | read _ _ _ => rfl
  | event ev =>
      cases ev with
      | submitted _ _ b => cases b <;> rfl
      | request _ _ _ => rfl
      | checked _ _ _ => rfl
      | samplerStarts _ => rfl
      | codeStarts _ => rfl
      | replyReturned _ _ _ => rfl
      | ownReply _ _ => rfl
      | contextChanged _ => rfl

theorem honestStatements_map_read (origin : Origin) (rs : List (Q × A)) :
    honestStatements (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) (rs.map fun qa => Entry.read origin qa.1 qa.2) = [] := by
  induction rs with
  | nil => rfl
  | cons qa rest ih =>
      simp only [List.map_cons, honestStatements_cons, List.nil_append]
      exact ih

theorem acceptedPubStmts_map_read (pubStmt : Publication → Public)
    (origin : Origin) (rs : List (Q × A)) :
    acceptedPubStmts (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) pubStmt
      (rs.map fun qa => Entry.read origin qa.1 qa.2) = [] := by
  induction rs with
  | nil => rfl
  | cons qa rest ih =>
      simp only [List.map_cons, acceptedPubStmts_cons, List.nil_append]
      exact ih

end Projections

section Coupling

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

private theorem externalReal_multiTable_run {R : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (origin : Origin) (H : Bytes → State) :
    ∀ (p : Program Bytes State R) (st : WalletStore),
      let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
      let z := (externalReal RP.base origin p st).run H
      z.1.1 = (progRun H p).1 ∧ z.1.2.nonces = st.nonces ∧
      honestStatements z.2 = [] ∧
      acceptedPubStmts RP.base.publicationStatement z.2 = []
  | .done r, st => ⟨rfl, rfl, rfl, rfl⟩
  | .ask q next, st => by
      have ih := externalReal_multiTable_run rows fallback entry side initial simInitial cost charges
        serialize exposed origin H (next (H q)) (observeRead q (H q) st)
      simpa [externalReal, Trace.run, progRun, MultiTable.provider, observeRead,
        honestStatements, acceptedPubStmts] using ih

private theorem ctxGame_inlineCtxProg_multiTable {R Sub : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (contextStep : Unit → Unit → Unit)
    (pubOf0 : Sub → ManySpend2.AspisPublication.Publication)
    (verdict : (Bytes → State) → Sub → Bool)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (cont : R → CtxCampaign AspisRR.Public ManySpend.Request ManySpend2.AspisPublication.Publication Sub Bytes State Unit) :
    ∀ (p : Program Bytes State R) (c : Unit) (st : WalletStore) (i j : Nat),
      let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
      ∃ st' : WalletStore,
        st'.nonces = st.nonces ∧
        honestStatements ((ctxGame RP.base contextStep pubOf0 verdict d
          (inlineCtxProg p cont) c st i j).run d.oracle).2 =
        honestStatements ((ctxGame RP.base contextStep pubOf0 verdict d
          (cont (progRun d.oracle p).1) c st' i j).run d.oracle).2 ∧
        acceptedPubStmts RP.base.publicationStatement ((ctxGame RP.base contextStep pubOf0 verdict d
          (inlineCtxProg p cont) c st i j).run d.oracle).2 =
        acceptedPubStmts RP.base.publicationStatement ((ctxGame RP.base contextStep pubOf0 verdict d
          (cont (progRun d.oracle p).1) c st' i j).run d.oracle).2
  | .done r, c, st, i, j => ⟨st, rfl, rfl, rfl⟩
  | .ask q next, c, st, i, j => by
      rcases ctxGame_inlineCtxProg_multiTable rows fallback entry side initial simInitial cost charges
        serialize exposed contextStep pubOf0 verdict d cont
        (next (d.oracle q)) c (observeRead q (d.oracle q) st) i j with ⟨st', hnonces, hhs, hacc⟩
      exact ⟨st', hnonces,
        by simpa [inlineCtxProg, ctxGame, Trace.run, progRun, MultiTable.provider,
          honestStatements] using hhs,
        by simpa [inlineCtxProg, ctxGame, Trace.run, progRun, MultiTable.provider,
          acceptedPubStmts] using hacc⟩

private theorem phaseCall_multiTable_log_projections
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (i : Nat) (c : Unit) (r : ManySpend.Request) (st : WalletStore) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    let L := ((phaseCall (RP.base.honest d.family) (.sampler i) (.code i) i c r
      (RP.base.publicOf d.family c r) st (d.samplerCoins i) (d.codeCoins i)).run d.oracle).2
    honestStatements L = [] ∧
    acceptedPubStmts RP.base.publicationStatement L = [] := by
  dsimp only [phaseCall, Provider.honest, lift, Trace.bind, Trace.run]
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  have hlift := lift_run_eq_progRun
    (Public := AspisRR.Public) (Request := ManySpend.Request)
    (Publication := ManySpend2.AspisPublication.Publication) (Ctx := Unit)
    (.code i) d.oracle
    (RP.base.code i c r r.publicInput (Multi.scheduleFamily rows entry r.note)
      (d.samplerCoins i).realCoins st (d.codeCoins i))
  have hlog :
      ((lift (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := ManySpend2.AspisPublication.Publication) (Ctx := Unit)
        (.code i)
        (RP.base.code i c r r.publicInput (Multi.scheduleFamily rows entry r.note)
          (d.samplerCoins i).realCoins st (d.codeCoins i))).run d.oracle).2 =
      (progRun d.oracle (RP.base.code i c r r.publicInput (Multi.scheduleFamily rows entry r.note)
        (d.samplerCoins i).realCoins st (d.codeCoins i))).2.map
        (fun qa => Entry.read (.code i) qa.1 qa.2) :=
    congrArg Prod.snd hlift
  change honestStatements (.event (.samplerStarts i) :: .event (.codeStarts i) ::
    ((lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend2.AspisPublication.Publication) (Ctx := Unit)
      (.code i)
      (RP.base.code i c r r.publicInput (Multi.scheduleFamily rows entry r.note)
        (d.samplerCoins i).realCoins st (d.codeCoins i))).run d.oracle).2) = [] ∧
    acceptedPubStmts RP.base.publicationStatement (.event (.samplerStarts i) :: .event (.codeStarts i) ::
    ((lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend2.AspisPublication.Publication) (Ctx := Unit)
      (.code i)
      (RP.base.code i c r r.publicInput (Multi.scheduleFamily rows entry r.note)
        (d.samplerCoins i).realCoins st (d.codeCoins i))).run d.oracle).2) = []
  rw [hlog]
  constructor
  · simp only [honestStatements_cons, List.nil_append]
    exact honestStatements_map_read (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend2.AspisPublication.Publication) (Ctx := Unit) (.code i) _
  · simp only [acceptedPubStmts_cons, List.nil_append]
    exact acceptedPubStmts_map_read (Request := ManySpend.Request) (Ctx := Unit)
      RP.base.publicationStatement (.code i) _

/-- Core per-draw log-projection coupling between `fnGame` (with `Fmodel`) and `ctxGame`
(with `MultiTable.provider` on `untagCtx tag (inlineFree ...)`). -/
theorem fnGame_ctxGame_projections {W Sub : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (tag : State → Nat)
    (contextStep : Unit → Unit → Unit)
    (pubOf : Sub → WireI)
    (verdict : (Bytes → State) → Sub → Bool)
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (d : Draw Unit Bytes State (MultiTable.Seed rows)) :
    ∀ (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State Unit)
      (c : Unit) (st : WalletStore) (i j o q k rem : Nat),
      OwnCampBounded own q k rem A →
      (∀ t, i ≤ t → t < i + rem → TaggedCoins tag (d.samplerCoins t).realCoins) →
      let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
      let L1 := (fnGame RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun s : MultiTable.Seed rows => s.realCoins)
        (Fmodel rows fallback entry serialize)
        contextStep pubOf verdict own d A c st.nonces i j o).run d.oracle |>.2
      let L2 := (ctxGame RP.base contextStep (fun s => (pubOf s).1) verdict d
        (untagCtx tag (inlineFree contextStep own A c o)) c st i j).run d.oracle |>.2
      honestStatements L1 = honestStatements L2 ∧
      acceptedPubStmts wireIStatement L1 = acceptedPubStmts RP.base.publicationStatement L2 := by
  intro A
  induction A with
  | stop b =>
      intro c st i j o q k rem _ _
      exact ⟨rfl, rfl⟩
  | ask q0 next ih =>
      intro c st i j o q k rem hB htag
      cases q with
      | zero => exact False.elim hB
      | succ q' =>
          have h := ih (d.oracle q0) c (observeRead q0 (d.oracle q0) st) i j o q' k rem (hB _) htag
          simpa [fnGame, inlineFree, untagCtx, ctxGame, Trace.run, MultiTable.provider,
            observeRead, honestStatements, acceptedPubStmts] using h
  | call r deliver next ih =>
      intro c st i j o q k rem hB htag
      cases rem with
      | zero => exact False.elim hB
      | succ rem' =>
          have htag_i : TaggedCoins tag (d.samplerCoins i).realCoins :=
            htag i (Nat.le_refl i) (by omega)
          have htag_rest : ∀ t, i + 1 ≤ t → t < i + 1 + rem' →
              TaggedCoins tag (d.samplerCoins t).realCoins :=
            fun t h1 h2 => htag t (by omega) (by omega)
          dsimp only [fnGame, inlineFree, untagCtx, ctxGame, checkedCallReal, Trace.run]
          let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
          split
          · rename_i hdec
            set ph := (phaseCall (RP.base.honest d.family) (.sampler i) (.code i) i c r
              (RP.base.publicOf d.family c r) st (d.samplerCoins i) (d.codeCoins i)).run d.oracle
            set fm := Fmodel rows fallback entry serialize r d.oracle (d.samplerCoins i).realCoins st.nonces
            have hphase : ph.1.1 = fm.1.map Prod.fst ∧ ph.1.2.nonces = fm.2 :=
              multiTable_phaseCall_eq_Fmodel rows fallback entry side initial simInitial
                cost charges serialize exposed d i c r st
            have hplog : honestStatements ph.2 = [] ∧
                acceptedPubStmts RP.base.publicationStatement ph.2 = [] :=
              phaseCall_multiTable_log_projections rows fallback entry side initial
                simInitial cost charges serialize exposed d i c r st
            have hretag : (fm.1.map Prod.fst).map (fun w => (w, tag w.usedKey)) = fm.1 :=
              Fmodel_reply_retag rows fallback entry serialize tag r d.oracle
                (d.samplerCoins i).realCoins st.nonces htag_i
            have hrep : ph.1.1.map (fun w => (w, tag w.usedKey)) = fm.1 := by
              rw [hphase.1]
              exact hretag
            have hopt :
                (if deliver then some ph.1.1 else none).map
                  (Option.map (fun w => (w, tag w.usedKey))) =
                (if deliver then some fm.1 else none) := by
              cases deliver <;> simp [hrep]
            have hrec := ih (if deliver then some fm.1 else none) c ph.1.2 (i + 1) j o q k rem'
              (hB _) htag_rest
            rw [hphase.2] at hrec
            have hrunBind :
                ((Trace.bind (phaseCall (RP.base.honest d.family) (.sampler i) (.code i) i c r
                  (RP.base.publicOf d.family c r) st (d.samplerCoins i) (d.codeCoins i))
                  (fun z => Trace.mark (.replyReturned i z.1 deliver)
                    (ctxGame RP.base contextStep (fun s => (pubOf s).1) verdict d
                      (untagCtx tag (inlineFree contextStep own
                        (next ((if deliver then some z.1 else none).map
                          (Option.map (fun w => (w, tag w.usedKey))))) c o))
                      c z.2 (i + 1) j))).run d.oracle).2 =
                ph.2 ++ (.event (.replyReturned i ph.1.1 deliver) ::
                  ((ctxGame RP.base contextStep (fun s => (pubOf s).1) verdict d
                    (untagCtx tag (inlineFree contextStep own
                      (next ((if deliver then some ph.1.1 else none).map
                        (Option.map (fun w => (w, tag w.usedKey))))) c o))
                    c ph.1.2 (i + 1) j).run d.oracle).2) := by
              rw [HonestCall.run_bind]
              rfl
            change honestStatements (.event (.request i r _) :: .event (.checked i _ true) ::
              .event (.replyReturned i fm.1 deliver) :: _) =
              honestStatements (.event (.request i r _) :: .event (.checked i _ true) :: _) ∧
              acceptedPubStmts wireIStatement (.event (.request i r _) :: .event (.checked i _ true) ::
              .event (.replyReturned i fm.1 deliver) :: _) =
              acceptedPubStmts RP.base.publicationStatement (.event (.request i r _) ::
                .event (.checked i _ true) :: _)
            rw [hrunBind, hopt]
            constructor
            · simp only [honestStatements_cons, honestStatements_append, hplog.1,
                List.nil_append, List.cons_append]
              exact congrArg (List.cons _) hrec.1
            · simp only [acceptedPubStmts_cons, acceptedPubStmts_append, hplog.2,
                List.nil_append]
              exact hrec.2
          · have hopt :
                (if deliver then some (none : Reply ManySpend2.AspisPublication.Publication) else none).map
                  (Option.map (fun w => (w, tag w.usedKey))) =
                (if deliver then some (none : Reply WireI) else none) := by
              cases deliver <;> rfl
            have hrec := ih (if deliver then some none else none) c st (i + 1) j o q k rem'
              (hB _) htag_rest
            simpa [Trace.bind, Trace.run, hopt, honestStatements, acceptedPubStmts] using hrec
  | prove x w next ih =>
      intro c st i j o q k rem hB htag
      rcases hB with ⟨q1, q2, _, _, hnext⟩
      dsimp only [fnGame, inlineFree]
      rw [untagCtx_inlineCtxProg]
      let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
      have hlift := lift_run_eq_progRun
        (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := WireI) (Ctx := Unit)
        (.ownProver o) d.oracle (own o c x w)
      rcases ctxGame_inlineCtxProg_multiTable rows fallback entry side initial simInitial cost
        charges serialize exposed contextStep (fun s => (pubOf s).1) verdict d
        (fun rep => untagCtx tag (inlineFree contextStep own (next rep) c (o + 1)))
        (own o c x w) c st i j with ⟨st', hnonces, hhs, hacc⟩
      have hrec := ih (progRun d.oracle (own o c x w)).1 c st' i j (o + 1) q2 k rem (hnext _) htag
      rw [hnonces] at hrec
      rw [HonestCall.run_bind, hlift]
      constructor
      · rw [hhs]
        simp only [Trace.run, honestStatements_append, honestStatements_map_read,
          honestStatements_cons, List.nil_append]
        exact hrec.1
      · rw [hacc]
        simp only [Trace.run, acceptedPubStmts_append, acceptedPubStmts_map_read,
          acceptedPubStmts_cons, List.nil_append]
        exact hrec.2
  | submit code next ih =>
      intro c st i j o q k rem hB htag
      cases k with
      | zero => exact False.elim hB
      | succ k' =>
          rcases hB with ⟨q1, q2, _, _, hnext⟩
          dsimp only [fnGame, inlineFree, untagCtx, ctxGame]
          let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
          have hlift := lift_run_eq_progRun
            (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := WireI) (Ctx := Unit)
            .requester d.oracle code
          set extRun := (externalReal RP.base .requester code st).run d.oracle
          have hext : extRun.1.1 = (progRun d.oracle code).1 ∧ extRun.1.2.nonces = st.nonces ∧
              honestStatements extRun.2 = [] ∧
              acceptedPubStmts RP.base.publicationStatement extRun.2 = [] :=
            externalReal_multiTable_run rows fallback entry side initial simInitial cost
              charges serialize exposed .requester d.oracle code st
          have hrec := ih (verdict d.oracle (progRun d.oracle code).1) c extRun.1.2 i (j + 1) o
            q2 k' rem (hnext _) htag
          rw [hext.2.1] at hrec
          rw [HonestCall.run_bind, HonestCall.run_bind, hlift]
          change honestStatements (_ ++ .event (.submitted j (pubOf (progRun d.oracle code).1)
              (verdict d.oracle (progRun d.oracle code).1)) :: _) =
            honestStatements (extRun.2 ++ .event (.submitted j (pubOf extRun.1.1).1
              (verdict d.oracle extRun.1.1)) :: _) ∧
            acceptedPubStmts wireIStatement (_ ++ .event (.submitted j (pubOf (progRun d.oracle code).1)
              (verdict d.oracle (progRun d.oracle code).1)) :: _) =
            acceptedPubStmts RP.base.publicationStatement (extRun.2 ++ .event (.submitted j
              (pubOf extRun.1.1).1 (verdict d.oracle extRun.1.1)) :: _)
          rw [hext.1]
          constructor
          · simp only [honestStatements_append, honestStatements_map_read, hext.2.2.1,
              honestStatements_cons, List.nil_append]
            exact hrec.1
          · simp only [acceptedPubStmts_append, acceptedPubStmts_map_read, hext.2.2.2,
              List.nil_append]
            cases hverd : verdict d.oracle (progRun d.oracle code).1 with
            | false =>
                rw [hverd] at hrec
                simp only [acceptedPubStmts_cons, List.nil_append]
                exact hrec.2
            | true =>
                rw [hverd] at hrec
                simp only [acceptedPubStmts_cons, List.cons_append, List.nil_append]
                exact congrArg (List.cons _) hrec.2
  | advance proposed next ih =>
      intro c st i j o q k rem hB htag
      have h := ih (contextStep c proposed) st i j o q k rem hB htag
      simpa [fnGame, inlineFree, untagCtx, ctxGame, Trace.run,
        honestStatements, acceptedPubStmts] using h

/-- Main coupling theorem: for every draw whose real coins are tagged in every call below
`b.calls`, `IdxRedirectContract` of `fnLog` with `Fmodel` is equivalent (`↔`) to
`RedirectContract` of `ownRealLog` of `untag` with `MultiTable.provider`, for every
verdict function and own prover. -/
theorem fnGame_redirectContract_iff_ownRealLog_untag {W W' Sub Statement Nullifier : Type}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (initial simInitial : WalletStore)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)
    (V : PublicParser AspisRR.Public Statement Nullifier)
    (tag : State → Nat)
    (contextStep : Unit → Unit → Unit)
    (pubOf : Sub → WireI)
    (verdict : (Bytes → State) → Sub → Bool)
    (own : Nat → Unit → AspisRR.Public → W → Program Bytes State (Reply WireI))
    (own' : Nat → Unit → AspisRR.Public → W' →
      Program Bytes State (Reply ManySpend2.AspisPublication.Publication))
    (b : HonestCall.Budget)
    (A : OwnCampaign AspisRR.Public W ManySpend.Request WireI Sub Bytes State Unit)
    (hA : OwnInClass own b A)
    (d : Draw Unit Bytes State (MultiTable.Seed rows))
    (htag : ∀ i < b.calls, TaggedCoins tag (d.samplerCoins i).realCoins) :
    let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
    IdxRedirectContract V
      (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
        (fun s : MultiTable.Seed rows => s.realCoins)
        (Fmodel rows fallback entry serialize)
        contextStep pubOf verdict own initial.nonces () A d)
    ↔
    RedirectContract RP.base V
      (ownRealLog RP.base contextStep (fun s => (pubOf s).1) verdict own' ()
        (untag (W' := W') tag contextStep own () A) d) := by
  dsimp only
  let RP := MultiTable.provider rows fallback entry side initial simInitial cost charges serialize exposed
  have hown :
      ownRealLog RP.base contextStep (fun s => (pubOf s).1) verdict own' ()
        (untag (W' := W') tag contextStep own () A) d =
      ctxRealLog RP.base contextStep (fun s => (pubOf s).1) verdict ()
        (untagCtx tag (inlineFree contextStep own A () 0)) d :=
    congrArg (fun t => (t.run d.oracle).2)
      (ownGame_ctxToOwn RP.base contextStep (fun s => (pubOf s).1) verdict own' d
        (untagCtx tag (inlineFree contextStep own A () 0)) () RP.base.initial 0 0 0)
  rw [hown]
  have hproj := fnGame_ctxGame_projections rows fallback entry side initial simInitial cost charges
    serialize exposed tag contextStep pubOf verdict own d A () initial 0 0 0
    b.work b.submissions b.calls hA (fun t _ hlt => htag t (by omega))
  rw [IdxRedirectContract, fnRedirectContract_iff_acceptedPubStmts,
    ← fnRedirectContract_iff_redirectContract RP.base V,
    fnRedirectContract_iff_acceptedPubStmts]
  have hbook :
      honestBook V
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun s : MultiTable.Seed rows => s.realCoins)
          (Fmodel rows fallback entry serialize)
          contextStep pubOf verdict own initial.nonces () A d) =
      honestBook V
        (ctxRealLog RP.base contextStep (fun s => (pubOf s).1) verdict ()
          (untagCtx tag (inlineFree contextStep own A () 0)) d) :=
    congrArg (List.filterMap V.parse) hproj.1
  have hacc :
      acceptedPubStmts wireIStatement
        (fnLog RP.base.publicOf RP.base.allowed RP.base.allowedDecidable
          (fun s : MultiTable.Seed rows => s.realCoins)
          (Fmodel rows fallback entry serialize)
          contextStep pubOf verdict own initial.nonces () A d) =
      acceptedPubStmts RP.base.publicationStatement
        (ctxRealLog RP.base contextStep (fun s => (pubOf s).1) verdict ()
          (untagCtx tag (inlineFree contextStep own A () 0)) d) :=
    hproj.2
  rw [hacc, hbook]

end Coupling

#check @TaggedCoins
#check @untag
#check @untag_inClass
#check @fnGame_redirectContract_iff_ownRealLog_untag
#print axioms untag_inClass
#print axioms fnGame_redirectContract_iff_ownRealLog_untag

end AspisRRIdxGame
