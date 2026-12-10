import R2LPAllAttempt
import ProgrammedCampaignSplice
import ProgrammedCoalesceTransport
import ProgramFiniteBounds
import MultiSeed
import AspisReachableCarrier

/-! Single-call equality (`quickNativeCodeAllSlots_run_eq`; compat form `..._or_pole`),
first-diverging-call reduction (`game_real_run_eq_or_first_diverge`),
`guarded33` oracle restriction congruence (`guarded33_eval_congr`),
and finite-law / distribution-distance helper lemmas. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical
open scoped BigOperators

namespace ManySpend.Quick.AllSlots

open PTOP PTOP.Quick PTOP.R2L PTOP.R2L.Repair PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal ManySpend.Quick
open ManySpend.FiniteLaw ManySpend.CampaignSplice ManySpend.TraceFold
open V1Close
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.PrivacyGame
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

local notation "Wire" => ManySpend.AttSampler.Wire

/-! ## 1. `guarded33` Oracle Restriction Congruence -/

private theorem eval_erase33_reads {O : Type} (H : Bytes → State) (p : Code33 O) :
    (AspisV8R19.MemoizedProgramLaw.eval H (erase33 p)).1 =
      (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) p).1.map (fun e => (e.1.2, e.2)) := by
  induction p with
  | done o => rfl
  | ask ra k ih =>
    simp only [erase33, AspisV8R19.MemoizedProgramLaw.eval, nativeLabelHash36s, List.map_cons, ih]

private theorem eval_code33_congr_on_reads {O : Type} (H K : Bytes → State) (p : Code33 O)
    (hagree : ∀ e ∈ (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) p).1, H e.1.2 = K e.1.2) :
    AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) p =
    AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s K) p := by
  induction p with
  | done o => rfl
  | ask ra k ih =>
    have hhead : H ra.2 = K ra.2 := hagree (ra, H ra.2) List.mem_cons_self
    have htail : ∀ e ∈ (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (k (H ra.2))).1,
        H e.1.2 = K e.1.2 := fun e he => hagree e (List.mem_cons_of_mem _ he)
    simp only [AspisV8R19.MemoizedProgramLaw.eval, nativeLabelHash36s]
    rw [ih (H ra.2) htail, hhead]

theorem guarded33_eval_congr {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (H K : Bytes → State) (hagree : ∀ q ∈ AD57 s store, H q = K q) :
    AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store) =
    AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s K) (guarded33 (withCoins50 s pc) store) := by
  apply eval_code33_congr_on_reads
  intro e he
  have hmem : (e.1.2, e.2) ∈
      (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 (withCoins50 s pc) store)).1 := by
    have her : erase33 (guarded33 (withCoins50 s pc) store) =
        honestCallGuarded21 (withCoins50 s pc) store := by
      rw [erase_guarded33, PTOP.ComposeStaged32P.guarded_fallback32]
    rw [← her, eval_erase33_reads]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  exact hagree e.1.2 (ManySpend.ReachableCarrier.native_reads_mem s store pc H (e.1.2, e.2) hmem)

/-! ## 2. Single-Call `quickNativeCodeAllSlots` equals `WireMulti.nativeCode` (HVZK pin, step 3: no pole alternative) -/

theorem quickNativeCodeAllSlots_run_eq
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : PTOP.ComposeArithmetic18P.CanonicalWords18 base)
    (layout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (tower : PTOP.LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (traceGuard guard4 ndCheck : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public) (w : ManySpend.Witness F)
    (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State)
    (sufficient : ∀ ch, traceGuard ch = true → guard4 ch = true → ndCheck ch = true →
      (ManySpend.input pivot g base layout words tower ext terminal domain queryPoint foldPoint
        realModelEarlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history).publicCheck ch = true) :
    (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire)
      (Ctx := Unit) (.code i)
      (quickNativeCodeAllSlots pivot g base words layout tower ext terminal queryPoint foldPoint
        traceGuard guard4 ndCheck domain allocateWeights allocateEvaluation serialize
        i () r x w pc st seed)).run H =
    (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire)
      (Ctx := Unit) (.code i)
      (WireMulti.nativeCode attAdapter pivot g base words layout tower ext terminal queryPoint foldPoint
        realModelEarlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch) domain
        allocateWeights allocateEvaluation serialize i () r x w pc st seed)).run H := by
  let s0 := ManySpend.input pivot g base layout words tower ext terminal domain queryPoint foldPoint
    realModelEarlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history
  have h1 := OperationalJoin.run_receipt (Public := AspisRR.Public) (Request := ManySpend.Request)
    (Publication := Wire) (Ctx := Unit)
    (honestCallGuarded21 (withCoins50
      (quickNDModel
        (instance23AllSlots pivot g base layout words tower (canonicalRep22 base words tower)
          ext w.pre w.index w.variant terminal w.data x st.history domain queryPoint foldPoint
          traceGuard guard4 allocateWeights allocateEvaluation)
        ndCheck) pc) st.nonces)
    H (.code i)
    (fun z => (attAdapter.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store}))
  have h2 := WireMulti.nativeCode_run attAdapter pivot g base words layout tower ext terminal
    queryPoint foldPoint realModelEarlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch)
    domain allocateWeights allocateEvaluation serialize i r x w pc st seed H
  have heq_all :
      withCoins50 (quickNDModel
        (instance23AllSlots pivot g base layout words tower (canonicalRep22 base words tower)
          ext w.pre w.index w.variant terminal w.data x st.history domain queryPoint foldPoint
          traceGuard guard4 allocateWeights allocateEvaluation) ndCheck) pc =
      { quickNDModel (withCoins50 s0 pc) ndCheck with
        helper := helperAllSlots23 pivot g layout (canonicalRep22 base words tower) w.pre w.index w.variant } := rfl
  have heq_old :
      defaultWithND (withCoins50 s0 pc) ndCheck =
      withCoins50 (ManySpend.input pivot g base layout words tower ext terminal domain queryPoint foldPoint
        realModelEarlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch)
        allocateWeights allocateEvaluation w x st.history) pc := rfl
  obtain ⟨hreads, hstore, hout⟩ := honestCallGuarded21_allSlots_eq pivot g layout
      (canonicalRep22 base words tower) w.pre w.index w.variant
      H (withCoins50 s0 pc) ndCheck st.nonces rfl
      (by intro ch h1 h2 h3; exact sufficient ch h1 h2 h3)
  · have hmid :
        (let z := AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 (withCoins50
          (quickNDModel (instance23AllSlots pivot g base layout words tower (canonicalRep22 base words tower)
            ext w.pre w.index w.variant terminal w.data x st.history domain queryPoint foldPoint
            traceGuard guard4 allocateWeights allocateEvaluation) ndCheck) pc) st.nonces)
         ((attAdapter.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store}),
          z.1.map (fun e => HonestCall.Entry.read (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := Wire) (Ctx := Unit) (.code i) e.1 e.2))) =
        (let z := AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 (withCoins50
          (ManySpend.input pivot g base layout words tower ext terminal domain queryPoint foldPoint
            realModelEarlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch)
            allocateWeights allocateEvaluation w x st.history) pc) st.nonces)
         ((attAdapter.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store}),
          z.1.map (fun e => HonestCall.Entry.read (Public := AspisRR.Public) (Request := ManySpend.Request)
            (Publication := Wire) (Ctx := Unit) (.code i) e.1 e.2))) := by
      dsimp only
      rw [heq_all, ← heq_old]
      have hreply :
          attAdapter.nativeReply serialize x pc
            (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21
              { quickNDModel (withCoins50 s0 pc) ndCheck with
                helper := helperAllSlots23 pivot g layout (canonicalRep22 base words tower) w.pre w.index w.variant }
              st.nonces)).2 =
          attAdapter.nativeReply serialize x pc
            (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21
              (defaultWithND (withCoins50 s0 pc) ndCheck) st.nonces)).2 := by
        simp only [attAdapter, ManySpend.AttProvider.nativeReply]
        exact congrArg (fun o => match o with
          | .published k p => some (ManySpend2.AspisPublication.wire serialize x p (publicCoins pc k).1, k)
          | _ => none) hout
      exact Prod.ext
        (Prod.ext hreply (congrArg₂ (fun r s => {(retainReads st r) with nonces := s}) hreads hstore))
        (congrArg (List.map _) hreads)
    dsimp only [quickNativeCodeAllSlots]
    exact h1.trans (hmid.trans h2.symm)

/-- Compat form of `quickNativeCodeAllSlots_run_eq` (the pole alternative is the constant `false`). -/
theorem quickNativeCodeAllSlots_run_eq_or_pole
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool)
    (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : PTOP.ComposeArithmetic18P.CanonicalWords18 base)
    (layout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (tower : PTOP.LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (traceGuard guard4 ndCheck : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (i : Nat) (r : ManySpend.Request) (x : AspisRR.Public) (w : ManySpend.Witness F)
    (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State)
    (sufficient : ∀ ch, traceGuard ch = true → guard4 ch = true → ndCheck ch = true →
      (ManySpend.input pivot g base layout words tower ext terminal domain queryPoint foldPoint
        realModelEarlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history).publicCheck ch = true) :
    (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire)
      (Ctx := Unit) (.code i)
      (quickNativeCodeAllSlots pivot g base words layout tower ext terminal queryPoint foldPoint
        traceGuard guard4 ndCheck domain allocateWeights allocateEvaluation serialize
        i () r x w pc st seed)).run H =
    (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire)
      (Ctx := Unit) (.code i)
      (WireMulti.nativeCode attAdapter pivot g base words layout tower ext terminal queryPoint foldPoint
        realModelEarlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch) domain
        allocateWeights allocateEvaluation serialize i () r x w pc st seed)).run H ∨
    hasAllSlotsPoleTrace w.pre w.index w.variant (canonicalRep22 base words tower)
      (AspisV8R19.MemoizedProgramLaw.eval (nativeLabelHash36s H)
        (guarded33 (withCoins50
          (ManySpend.input pivot g base layout words tower ext terminal domain queryPoint foldPoint
            realModelEarlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch)
            allocateWeights allocateEvaluation w x st.history) pc) st.nonces)) = true :=
  Or.inl (quickNativeCodeAllSlots_run_eq pivot g base words layout tower ext terminal queryPoint foldPoint
    traceGuard guard4 ndCheck domain allocateWeights allocateEvaluation serialize i r x w pc st seed H sufficient)

/-! ## 3. First-Diverging-Call Reduction for Real-World Execution -/

section FirstDiverge

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

theorem game_real_run_eq_or_first_diverge
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (code' : Nat → Ctx → Request → Public → Witness → Sample → Store → Seed →
      HonestCall.Program Q A (Reply Publication × Store))
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) (os : OracleState Q A),
      os.patches = [] →
      (HonestCall.game { RP.base with code := code' } E .real d C c st ss i j o).run d.oracle ≠
      (HonestCall.game RP.base E .real d C c st ss i j o).run d.oracle →
      ∃ m c' r deliver next st' ss' j' o', i ≤ m ∧
        ((seek RP E (fun _ => .real) m d C c st ss i j o).runFrom d.oracle os).result =
          .selected c' r deliver next st' ss' m j' o' ∧
        RP.base.allowed c' r ∧
        let samp := ((HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
          (Ctx := Ctx) (.sampler m)
          (RP.base.sampler m c' r (RP.base.publicOf d.family c' r) st' (d.samplerCoins m))).run d.oracle).1
        (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
          (.code m) (code' m c' r (RP.base.publicOf d.family c' r) (RP.base.witnessFor d.family c' r)
            samp.1 samp.2 (d.codeCoins m))).run d.oracle ≠
        (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
          (.code m) (RP.base.code m c' r (RP.base.publicOf d.family c' r) (RP.base.witnessFor d.family c' r)
            samp.1 samp.2 (d.codeCoins m))).run d.oracle := by
  induction C with
  | stop b =>
    intro c st ss i j o os _ hne
    exact absurd rfl hne
  | ask q next ih =>
    intro c st ss i j o os hpatch hne
    simp only [HonestCall.game, HonestCall.Trace.run] at hne
    have hne' : (HonestCall.game { RP.base with code := code' } E .real d (next (d.oracle q)) c
        (RP.base.observeRead q (d.oracle q) st) (RP.base.simObserveRead q (d.oracle q) ss) i j o).run d.oracle ≠
      (HonestCall.game RP.base E .real d (next (d.oracle q)) c
        (RP.base.observeRead q (d.oracle q) st) (RP.base.simObserveRead q (d.oracle q) ss) i j o).run d.oracle := by
      intro heq; apply hne; rw [heq]
    have hpatch' : ({ os with reads := (q, .requester) :: os.reads }).patches = [] := hpatch
    obtain ⟨m, c', r, del, nxt, st', ss', j', o', hm, hsel, hall, hdiff⟩ :=
      ih (d.oracle q) c (RP.base.observeRead q (d.oracle q) st) (RP.base.simObserveRead q (d.oracle q) ss)
        i j o { os with reads := (q, .requester) :: os.reads } hpatch' hne'
    refine ⟨m, c', r, del, nxt, st', ss', j', o', hm, ?_, hall, hdiff⟩
    have heff : effective os.patches d.oracle q = d.oracle q := by simp [hpatch, effective, findPatch]
    have hfp : findPatch os.patches q = none := by simp [hpatch, findPatch]
    simp only [seek, PTrace.runFrom, heff, hfp]
    exact hsel
  | advance proposed next ih =>
    intro c st ss i j o os hpatch hne
    simp only [HonestCall.game, HonestCall.Trace.run] at hne
    have hne' : (HonestCall.game { RP.base with code := code' } E .real d next (E.contextStep c proposed)
        st ss i j o).run d.oracle ≠
      (HonestCall.game RP.base E .real d next (E.contextStep c proposed) st ss i j o).run d.oracle := by
      intro heq; apply hne; rw [heq]
    obtain ⟨m, c', r, del, nxt, st', ss', j', o', hm, hsel, hall, hdiff⟩ :=
      ih (E.contextStep c proposed) st ss i j o os hpatch hne'
    exact ⟨m, c', r, del, nxt, st', ss', j', o', hm, hsel, hall, hdiff⟩
  | prove x w next ih =>
    intro c st ss i j o os hpatch hne
    simp only [HonestCall.game, HonestCall.run_bind, HonestCall.Trace.run, external_congr_code] at hne
    set ext := HonestCall.external RP.base (.ownProver o)
      (if @decide (RP.base.relation x w) (RP.base.relationDecidable x w)
        then E.ownProve c x w (d.ownCoins o) else .done none) st ss
    set z := (ext.run d.oracle).1
    have hne' : (HonestCall.game { RP.base with code := code' } E .real d (next z.1) c z.2.1 z.2.2 i j (o+1)).run d.oracle ≠
      (HonestCall.game RP.base E .real d (next z.1) c z.2.1 z.2.2 i j (o+1)).run d.oracle := by
      intro heq; apply hne; rw [heq]
    have hemb := runFrom_embed d.oracle ext os hpatch
    obtain ⟨m, c', r, del, nxt, st', ss', j', o', hm, hsel, hall, hdiff⟩ :=
      ih z.1 c z.2.1 z.2.2 i j (o+1) ((embed ext).runFrom d.oracle os).final hemb.2.2 hne'
    refine ⟨m, c', r, del, nxt, st', ss', j', o', hm, ?_, hall, hdiff⟩
    simp only [seek, runFrom_bind, PTrace.runFrom]
    rw [hemb.1]
    exact hsel
  | submit code next ih =>
    intro c st ss i j o os hpatch hne
    simp only [HonestCall.game, HonestCall.run_bind, HonestCall.Trace.run, external_congr_code] at hne
    set ext1 := HonestCall.external RP.base .requester code st ss
    set z := (ext1.run d.oracle).1
    set ext2 := HonestCall.external RP.base (.verifier j) (E.verify z.1) z.2.1 z.2.2
    set v := (ext2.run d.oracle).1
    have hne' : (HonestCall.game { RP.base with code := code' } E .real d (next v.1) c v.2.1 v.2.2 i (j+1) o).run d.oracle ≠
      (HonestCall.game RP.base E .real d (next v.1) c v.2.1 v.2.2 i (j+1) o).run d.oracle := by
      intro heq; apply hne; rw [heq]
    have hemb1 := runFrom_embed d.oracle ext1 os hpatch
    have hemb2 := runFrom_embed d.oracle ext2 ((embed ext1).runFrom d.oracle os).final hemb1.2.2
    obtain ⟨m, c', r, del, nxt, st', ss', j', o', hm, hsel, hall, hdiff⟩ :=
      ih v.1 c v.2.1 v.2.2 i (j+1) o ((embed ext2).runFrom d.oracle ((embed ext1).runFrom d.oracle os).final).final
        hemb2.2.2 hne'
    refine ⟨m, c', r, del, nxt, st', ss', j', o', hm, ?_, hall, hdiff⟩
    simp only [seek, runFrom_bind]
    rw [hemb1.1]
    simp only [runFrom_bind, PTrace.runFrom]
    rw [hemb2.1]
    exact hsel
  | call r deliver next ih =>
    intro c st ss i j o os hpatch hne
    by_cases hall : RP.base.allowed c r
    · let samp := ((HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication)
          (Ctx := Ctx) (.sampler i)
          (RP.base.sampler i c r (RP.base.publicOf d.family c r) st (d.samplerCoins i))).run d.oracle).1
      by_cases hcode :
          (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            (.code i) (code' i c r (RP.base.publicOf d.family c r) (RP.base.witnessFor d.family c r)
              samp.1 samp.2 (d.codeCoins i))).run d.oracle =
          (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
            (.code i) (RP.base.code i c r (RP.base.publicOf d.family c r) (RP.base.witnessFor d.family c r)
              samp.1 samp.2 (d.codeCoins i))).run d.oracle
      · have hcc :
            (HonestCall.checkedCall { RP.base with code := code' } .real d i c r st ss).run d.oracle =
            (HonestCall.checkedCall RP.base .real d i c r st ss).run d.oracle := by
          simp only [HonestCall.checkedCall, HonestCall.Trace.run]
          split_ifs
          · simp only [HonestCall.run_bind, HonestCall.phaseCall, HonestCall.Trace.run, HonestCall.Provider.honest]
            rw [hcode]
          · rfl
        simp only [HonestCall.game, HonestCall.run_bind, HonestCall.Trace.run, hcc] at hne
        set cc := HonestCall.checkedCall RP.base .real d i c r st ss
        set z := (cc.run d.oracle).1
        have hne' : (HonestCall.game { RP.base with code := code' } E .real d
            (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o).run d.oracle ≠
          (HonestCall.game RP.base E .real d
            (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o).run d.oracle := by
          intro heq; apply hne; rw [heq]
        have hemb := runFrom_embed d.oracle cc os hpatch
        obtain ⟨m, c', r', del', nxt', st', ss', j', o', hm, hsel, hall', hdiff⟩ :=
          ih (if deliver then some z.1 else none) c z.2.1 z.2.2 (i+1) j o
            ((embed cc).runFrom d.oracle os).final hemb.2.2 hne'
        refine ⟨m, c', r', del', nxt', st', ss', j', o', Nat.le_of_succ_le hm, ?_, hall', hdiff⟩
        have him : i ≠ m := by omega
        simp only [seek, him, ↓reduceIte, pcheckedCall, runFrom_bind, PTrace.runFrom]
        rw [hemb.1]
        exact hsel
      · refine ⟨i, c, r, deliver, next, st, ss, j, o, le_rfl, ?_, hall, hcode⟩
        simp only [seek, ↓reduceIte, PTrace.runFrom]
    · have hcc :
          (HonestCall.checkedCall { RP.base with code := code' } .real d i c r st ss).run d.oracle =
          (HonestCall.checkedCall RP.base .real d i c r st ss).run d.oracle := by
        simp only [HonestCall.checkedCall, HonestCall.Trace.run]
        split_ifs with hd
        · exact absurd (@of_decide_eq_true (RP.base.allowed c r) (RP.base.allowedDecidable c r) hd) hall
        · rfl
      simp only [HonestCall.game, HonestCall.run_bind, HonestCall.Trace.run, hcc] at hne
      set cc := HonestCall.checkedCall RP.base .real d i c r st ss
      set z := (cc.run d.oracle).1
      have hne' : (HonestCall.game { RP.base with code := code' } E .real d
          (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o).run d.oracle ≠
        (HonestCall.game RP.base E .real d
          (next (if deliver then some z.1 else none)) c z.2.1 z.2.2 (i+1) j o).run d.oracle := by
        intro heq; apply hne; rw [heq]
      have hemb := runFrom_embed d.oracle cc os hpatch
      obtain ⟨m, c', r', del', nxt', st', ss', j', o', hm, hsel, hall', hdiff⟩ :=
        ih (if deliver then some z.1 else none) c z.2.1 z.2.2 (i+1) j o
          ((embed cc).runFrom d.oracle os).final hemb.2.2 hne'
      refine ⟨m, c', r', del', nxt', st', ss', j', o', Nat.le_of_succ_le hm, ?_, hall', hdiff⟩
      have him : i ≠ m := by omega
      simp only [seek, him, ↓reduceIte, pcheckedCall, runFrom_bind, PTrace.runFrom]
      rw [hemb.1]
      exact hsel

theorem seek_selected_request_mem
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx)
    (c c' : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st' : Store) (ss' : SimStore) (m j' o' : Nat)
    (hsel : ((seek RP E (fun _ => .real) m d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty).result = .selected c' r deliver next st' ss' m j' o') :
    Entry.event (.request m r (RP.base.publicOf d.family c' r)) ∈
      entries (HonestCall.RevPublic.canonicalExecution RP E (fun _ => .real) c C d).journal := by
  rw [HonestCall.RevPublic.canonical_entries]
  unfold pscheduledExecution
  rw [← CampaignSplice.seek_resume RP E (fun _ => .real) m d C c RP.base.initial RP.base.simInitial 0 0 0]
  rw [runFrom_bind]
  dsimp only
  rw [hsel]
  dsimp only [resume, pcheckedCall, checkedCall, embed, PTrace.bind, PTrace.runFrom]
  rw [entries_append]
  apply List.mem_append_right
  simp only [entries, List.filterMap_cons, List.mem_cons, true_or]

end FirstDiverge

/-! ## 4. Finite-Law and Distribution-Distance Helpers -/

theorem distributionDistance_le_diff_add {T Z : Type}
    (L : HonestCall.Law T) (f1 f2 g : T → Z) (test : Z → Prop) :
    distributionDistance (L.mass (fun d => test (f1 d))) (L.mass (fun d => test (g d))) ≤
      L.mass (fun d => f1 d ≠ f2 d) +
      distributionDistance (L.mass (fun d => test (f2 d))) (L.mass (fun d => test (g d))) := by
  have h1 : L.mass (fun d => test (f1 d)) - L.mass (fun d => test (f2 d)) ≤ L.mass (fun d => f1 d ≠ f2 d) := by
    unfold HonestCall.Law.mass
    have hcore : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
        (xs.map fun z => @ite ℚ (test (f1 z.1)) (Classical.propDecidable _) z.2 0).sum -
        (xs.map fun z => @ite ℚ (test (f2 z.1)) (Classical.propDecidable _) z.2 0).sum ≤
        (xs.map fun z => @ite ℚ (f1 z.1 ≠ f2 z.1) (Classical.propDecidable _) z.2 0).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons z xs ih =>
        intro hnn
        have hz := hnn z List.mem_cons_self
        have hxs := ih (fun w hw => hnn w (List.mem_cons_of_mem z hw))
        simp only [List.map_cons, List.sum_cons]
        have hpt : (@ite ℚ (test (f1 z.1)) (Classical.propDecidable _) z.2 0) -
            (@ite ℚ (test (f2 z.1)) (Classical.propDecidable _) z.2 0) ≤
            (@ite ℚ (f1 z.1 ≠ f2 z.1) (Classical.propDecidable _) z.2 0) := by
          by_cases heq : f1 z.1 = f2 z.1
          · rw [heq]; simp
          · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
            split_ifs <;> linarith
        linarith
    exact hcore L.weights L.nonnegative
  have h2 : L.mass (fun d => test (f2 d)) - L.mass (fun d => test (f1 d)) ≤ L.mass (fun d => f1 d ≠ f2 d) := by
    unfold HonestCall.Law.mass
    have hcore : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
        (xs.map fun z => @ite ℚ (test (f2 z.1)) (Classical.propDecidable _) z.2 0).sum -
        (xs.map fun z => @ite ℚ (test (f1 z.1)) (Classical.propDecidable _) z.2 0).sum ≤
        (xs.map fun z => @ite ℚ (f1 z.1 ≠ f2 z.1) (Classical.propDecidable _) z.2 0).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons z xs ih =>
        intro hnn
        have hz := hnn z List.mem_cons_self
        have hxs := ih (fun w hw => hnn w (List.mem_cons_of_mem z hw))
        simp only [List.map_cons, List.sum_cons]
        have hpt : (@ite ℚ (test (f2 z.1)) (Classical.propDecidable _) z.2 0) -
            (@ite ℚ (test (f1 z.1)) (Classical.propDecidable _) z.2 0) ≤
            (@ite ℚ (f1 z.1 ≠ f2 z.1) (Classical.propDecidable _) z.2 0) := by
          by_cases heq : f1 z.1 = f2 z.1
          · rw [heq]; simp
          · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
            split_ifs <;> linarith
        linarith
    exact hcore L.weights L.nonnegative
  unfold distributionDistance
  have hm1 : L.mass (fun d => test (f2 d)) - L.mass (fun d => test (g d)) ≤
      max (L.mass (fun d => test (f2 d)) - L.mass (fun d => test (g d)))
          (L.mass (fun d => test (g d)) - L.mass (fun d => test (f2 d))) := le_max_left _ _
  have hm2 : L.mass (fun d => test (g d)) - L.mass (fun d => test (f2 d)) ≤
      max (L.mass (fun d => test (f2 d)) - L.mass (fun d => test (g d)))
          (L.mass (fun d => test (g d)) - L.mass (fun d => test (f2 d))) := le_max_right _ _
  apply max_le <;> linarith

theorem law_mass_exists_fin_le {T : Type} {n : Nat}
    (L : HonestCall.Law T) (E : Fin n → T → Prop) :
    L.mass (fun t => ∃ j : Fin n, E j t) ≤ ∑ j : Fin n, L.mass (E j) := by
  unfold HonestCall.Law.mass
  have hcore : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
      (xs.map fun z => @ite ℚ (∃ j : Fin n, E j z.1) (Classical.propDecidable _) z.2 0).sum ≤
      ∑ j : Fin n, (xs.map fun z => @ite ℚ (E j z.1) (Classical.propDecidable _) z.2 0).sum := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons z xs ih =>
      intro hnn
      have hz := hnn z List.mem_cons_self
      have hxs := ih (fun w hw => hnn w (List.mem_cons_of_mem z hw))
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have hpt : (@ite ℚ (∃ j : Fin n, E j z.1) (Classical.propDecidable _) z.2 0) ≤
          ∑ j : Fin n, (@ite ℚ (E j z.1) (Classical.propDecidable _) z.2 0) := by
        by_cases hex : ∃ j : Fin n, E j z.1
        · obtain ⟨j0, hj0⟩ := hex
          simp only [show ∃ j : Fin n, E j z.1 from ⟨j0, hj0⟩, ↓reduceIte]
          calc z.2 = (@ite ℚ (E j0 z.1) (Classical.propDecidable _) z.2 0) := by simp [hj0]
            _ ≤ ∑ j : Fin n, (@ite ℚ (E j z.1) (Classical.propDecidable _) z.2 0) :=
                Finset.single_le_sum (f := fun j => @ite ℚ (E j z.1) (Classical.propDecidable _) z.2 0)
                  (fun j _ => by split_ifs <;> [exact hz; exact le_rfl]) (Finset.mem_univ j0)
        · simp only [hex, ↓reduceIte]
          exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hz; exact le_rfl]
      linarith
  exact hcore L.weights L.nonnegative

theorem law_mass_mono {T : Type} (L : HonestCall.Law T) (P Q : T → Prop)
    (h : ∀ t, P t → Q t) : L.mass P ≤ L.mass Q := by
  unfold HonestCall.Law.mass
  have hcore : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
      (xs.map fun z => @ite ℚ (P z.1) (Classical.propDecidable _) z.2 0).sum ≤
      (xs.map fun z => @ite ℚ (Q z.1) (Classical.propDecidable _) z.2 0).sum := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons z xs ih =>
      intro hnn
      have hz := hnn z List.mem_cons_self
      have hxs := ih (fun w hw => hnn w (List.mem_cons_of_mem z hw))
      simp only [List.map_cons, List.sum_cons]
      have hpt : (@ite ℚ (P z.1) (Classical.propDecidable _) z.2 0) ≤
          (@ite ℚ (Q z.1) (Classical.propDecidable _) z.2 0) := by
        by_cases hp : P z.1
        · simp only [hp, h z.1 hp, ↓reduceIte]; exact le_rfl
        · simp only [hp, ↓reduceIte]; split_ifs <;> [exact hz; exact le_rfl]
      linarith
  exact hcore L.weights L.nonnegative

theorem expectation_tableSeedLaw_realCoins {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat} (P : Fin m → PublicProtocol pivot F E)
    (wallet : HonestCall.Law PC50) (f : PC50 → ℚ) :
    expectation (Multi.tableSeedLaw P wallet) (fun seed => f seed.realCoins) =
      expectation wallet f := by
  simp only [Multi.tableSeedLaw, expectation_bind, expectation_push, expectation_const]

theorem average_le_const {X : Type} [Fintype X] [Nonempty X] (f : X → ℚ) (B : ℚ)
    (h : ∀ x, f x ≤ B) : average f ≤ B := by
  unfold average
  have hsum : (∑ x : X, f x) ≤ ∑ _x : X, B := Finset.sum_le_sum (fun x _ => h x)
  have hcard : (0 : ℚ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (div_le_iff₀ hcard).mpr (by linarith)

#print axioms guarded33_eval_congr
#print axioms quickNativeCodeAllSlots_run_eq
#print axioms quickNativeCodeAllSlots_run_eq_or_pole
#print axioms game_real_run_eq_or_first_diverge
#print axioms seek_selected_request_mem

end ManySpend.Quick.AllSlots
end
