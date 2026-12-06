import QuickAttempt
import MfFixAvail
import WireMultiInstances

/-! Quick model provider (`NonDegenerateCheck` replacing `publicCheck`) and exact
real/simulated execution equivalence with `MfFix.providerWithAG` using combined guard
`fun ch => g4 ch && ndCheck ch`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Quick

open PTOP.Quick PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.MsFinal ManySpend.MfFix
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

local notation "Wire" => ManySpend.AttSampler.Wire

/-- Fold `ndCheck` into `guard4` on a `CompiledPayment` without touching `payment`,
`compiled`, `anyPub`, `data`, `earlyGuard`, `traceGuard`, `mu`, or `nu`. -/
def withCombinedGuard4 (ndCheck : PublicChallenges7 → Bool) (c : CompiledPayment) :
    CompiledPayment :=
  { c with effects := { c.effects with guard4 := fun ch => c.effects.guard4 ch && ndCheck ch } }

/-- Quick model native code: runs `honestCallGuarded21` with `publicCheck` replaced by
`ndCheck` (`quickNDModel`), while keeping `earlyGuard`, `traceGuard`, and `guard4` intact. -/
def quickNativeCode {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : PTOP.ComposeArithmetic18P.CanonicalWords18 base)
    (layout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (tower : PTOP.LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 ndCheck : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (_ : Nat) (_ : Unit) (_ : Request) (x : AspisRR.Public)
    (w : Witness F) (pc : PC50) (st : WalletStore)
    (_ : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HonestCall.Program Bytes State (Reply Wire × WalletStore) :=
  (convert (PVSim.Causal.record
    (honestCallGuarded21 (withCoins50
      (quickNDModel
        (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
          earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history)
        ndCheck) pc) st.nonces))).bind fun z =>
    .done (attAdapter.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store})

theorem quickNativeCode_run_eq_defaultWithND {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : PTOP.ComposeArithmetic18P.CanonicalWords18 base)
    (layout : PTOP.ComposeArithmetic23P.TraceLayoutObligation23 pivot g
      (PTOP.TraceModelP.elig pivot g) (PTOP.TraceModelP.depR pivot g))
    (tower : PTOP.LinkModel.TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 ndCheck : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (i : Nat) (r : Request) (x : AspisRR.Public) (w : Witness F)
    (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State)
    (sufficient : ∀ ch, traceGuard ch = true → guard4 ch = true → ndCheck ch = true →
      (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
        earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history).publicCheck ch = true) :
    (HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Ctx := Unit) (.code i)
      (quickNativeCode pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 ndCheck domain allocateWeights allocateEvaluation serialize
        i () r x w pc st seed)).run H =
    (HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := Wire)
      (Ctx := Unit) (.code i)
      (WireMulti.nativeCode attAdapter pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch) domain allocateWeights allocateEvaluation serialize
        i () r x w pc st seed)).run H := by
  have h1 := OperationalJoin.run_receipt (Public := AspisRR.Public) (Request := Request)
    (Publication := attAdapter.Wire) (Ctx := Unit)
    (honestCallGuarded21 (withCoins50
      (quickNDModel
        (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
          earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history)
        ndCheck) pc) st.nonces)
    H (.code i)
    (fun z => (attAdapter.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store}))
  have h2 := WireMulti.nativeCode_run attAdapter pivot g base words layout tower ext terminal
    queryPoint foldPoint earlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch)
    domain allocateWeights allocateEvaluation serialize i r x w pc st seed H
  dsimp only [quickNativeCode]
  erw [h1, h2]
  have hsuf : ∀ ch,
      (withCoins50 (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
        earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history) pc).traceGuard ch = true →
      (withCoins50 (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
        earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history) pc).guard4 ch = true →
      ndCheck ch = true →
      (withCoins50 (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
        earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history) pc).publicCheck ch = true :=
    sufficient
  have hev := honestCallGuarded21_quickND_eval
    (withCoins50 (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history) pc)
    ndCheck hsuf H st.nonces
  rcases hev with ⟨hreads, hstore, hout⟩
  have hreply :
      attAdapter.nativeReply serialize x pc
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 (withCoins50 (quickNDModel
          (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
            earlyGuard traceGuard guard4 allocateWeights allocateEvaluation w x st.history)
          ndCheck) pc) st.nonces)).2 =
      attAdapter.nativeReply serialize x pc
        (AspisV8R19.MemoizedProgramLaw.eval H (honestCallGuarded21 (withCoins50
          (input pivot g base layout words tower ext terminal domain queryPoint foldPoint
            earlyGuard traceGuard (fun ch => guard4 ch && ndCheck ch)
            allocateWeights allocateEvaluation w x st.history) pc) st.nonces)).2 := by
    simp only [attAdapter, ManySpend.AttProvider.nativeReply]
    exact congrArg (fun o => match o with
      | .published k p => some (ManySpend2.AspisPublication.wire serialize x p (publicCoins pc k).1, k)
      | _ => none) hout
  exact Prod.ext
    (Prod.ext hreply (congrArg₂ (fun r s => {(retainReads st r) with nonces := s}) hreads hstore))
    (congrArg (List.map _) hreads)

theorem external_congr_code {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
    (P : HonestCall.Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (code' : Nat → Ctx → Request → Public → Witness → Sample → Store → Seed →
      HonestCall.Program Q A (Reply Publication × Store))
    (o : HonestCall.Origin) (prog : HonestCall.Program Q A R) (st : Store) (ss : SimStore) :
    HonestCall.external { P with code := code' } o prog st ss =
    HonestCall.external P o prog st ss := by
  induction prog generalizing st ss with
  | done r => rfl
  | ask q next ih => simp only [HonestCall.external, ih]

theorem game_real_run_congr_code {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    (P : HonestCall.Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (code' : Nat → Ctx → Request → Public → Witness → Sample → Store → Seed →
      HonestCall.Program Q A (Reply Publication × Store))
    (E : HonestCall.Environment Public Witness Publication Q A Ctx Seed)
    (d : HonestCall.Draw Secrets Q A Seed)
    (hcode : ∀ i c r x w s st seed,
      (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        (.code i) (code' i c r x w s st seed)).run d.oracle =
      (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        (.code i) (P.code i c r x w s st seed)).run d.oracle)
    (C : HonestCall.Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) :
    (HonestCall.game { P with code := code' } E .real d C c st ss i j o).run d.oracle =
    (HonestCall.game P E .real d C c st ss i j o).run d.oracle := by
  induction C generalizing c st ss i j o with
  | stop b => rfl
  | ask q next ih =>
    simp only [HonestCall.game, HonestCall.Trace.run]
    rw [ih]
  | call r deliver next ih =>
    simp only [HonestCall.game, HonestCall.run_bind, HonestCall.Trace.run]
    have hcc :
        (HonestCall.checkedCall { P with code := code' } .real d i c r st ss).run d.oracle =
        (HonestCall.checkedCall P .real d i c r st ss).run d.oracle := by
      simp only [HonestCall.checkedCall, HonestCall.Trace.run]
      split_ifs
      · simp only [HonestCall.run_bind, HonestCall.phaseCall, HonestCall.Trace.run, HonestCall.Provider.honest]
        rw [hcode]
      · rfl
    rw [hcc]
    simp only [ih]
  | prove x w next ih =>
    simp only [HonestCall.game, HonestCall.run_bind, HonestCall.Trace.run, external_congr_code, ih]
  | submit code next ih =>
    simp only [HonestCall.game, HonestCall.run_bind, HonestCall.Trace.run, external_congr_code, ih]
  | advance proposed next ih =>
    simp only [HonestCall.game, HonestCall.Trace.run]
    rw [ih]

theorem pobservation_real_congr_code {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : HonestCall.Rev2.ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (code' : Nat → Ctx → Request → Public → Witness → Sample → Store → Seed →
      HonestCall.Program Q A (Reply Publication × Store))
    (E : HonestCall.Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (C : HonestCall.Campaign Public Witness Request Publication Q A Ctx)
    (d : HonestCall.Draw Secrets Q A Seed)
    (hcode : ∀ i c' r x w s st seed,
      (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        (.code i) (code' i c' r x w s st seed)).run d.oracle =
      (HonestCall.lift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        (.code i) (RP.base.code i c' r x w s st seed)).run d.oracle) :
    pobservation (pexecution { RP with base := { RP.base with code := code' } } E .real c C d) =
    pobservation (pexecution RP E .real c C d) := by
  unfold pobservation
  have hr1 := pexecution_real { RP with base := { RP.base with code := code' } } E c C d
  have hr2 := pexecution_real RP E c C d
  rw [hr1.1, hr1.2.1, hr2.1, hr2.2.1]
  have hex : HonestCall.execution { RP.base with code := code' } E .real c C d =
      HonestCall.execution RP.base E .real c C d :=
    game_real_run_congr_code RP.base code' E d hcode C c RP.base.initial RP.base.simInitial 0 0 0
  rw [hex]

theorem pexecution_simulated_congr_code {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
    [DecidableEq Q]
    (RP : HonestCall.Rev2.ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (code' : Nat → Ctx → Request → Public → Witness → Sample → Store → Seed →
      HonestCall.Program Q A (Reply Publication × Store))
    (E : HonestCall.Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (C : HonestCall.Campaign Public Witness Request Publication Q A Ctx)
    (d : HonestCall.Draw Secrets Q A Seed) :
    pexecution { RP with base := { RP.base with code := code' } } E .simulated c C d =
    pexecution RP E .simulated c C d := by
  unfold pexecution pscheduledExecution
  suffices h : ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      pscheduled { RP with base := { RP.base with code := code' } } E (fun _ => .simulated) d C c st ss i j o =
      pscheduled RP E (fun _ => .simulated) d C c st ss i j o by
    exact congrArg (fun t => t.runFrom d.oracle OracleState.empty)
      (h c RP.base.initial RP.base.simInitial 0 0 0)
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intro c st ss i j o; simp only [pscheduled, ih]
  | call r deliver next ih =>
    intro c st ss i j o
    simp only [pscheduled, pcheckedCall]
    congr 1
    funext z
    congr 1
    exact ih (if deliver then some z.1 else none) c z.2.1 z.2.2 (i + 1) j o
  | prove x w next ih => intro c st ss i j o; simp only [pscheduled, external_congr_code, ih]
  | submit code next ih => intro c st ss i j o; simp only [pscheduled, external_congr_code, ih]
  | advance proposed next ih => intro c st ss i j o; simp only [pscheduled, ih]

/-- Quick model provider: identical to `MfFix.providerWithAG` except `base.code` runs
`quickNativeCode` with `(eg, tg, g4, ndCheck)` (`publicCheck := ndCheck`). -/
def quickProvider {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (initial simInitial : WalletStore)
    (A : Nat → Fin 16 → Bool)
    (eg : List Q4 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → CallCost) (charges : ManySpend.Request → CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes) :
    ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit
      WalletStore WalletStore (WireMulti.Seed rows) PC50 (WireMulti.SimSample rows) :=
  let baseRP := providerWithAG attAdapter rows fallback entry side rel initial simInitial
    A eg tg (fun ch => g4 ch && ndCheck ch) cost charges serialize exposed
  { baseRP with
    base := { baseRP.base with
      code := fun i c r x w pc st seed =>
        let j := Multi.lookup rows fallback x
        let row := rows j
        let P := row.protocol
        quickNativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.earlyGuard P.traceGuard g4 ndCheck P.domain row.aw row.ae serialize
          i c r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) } }

/-- Guard sufficiency predicate for a compiled payment list: whenever `tg`, `g4`, and
`ndCheck` all pass at a challenge `ch`, the model's `specPassT` (`publicCheck`) passes. -/
def QuickSufficient (U : List CompiledPayment)
    (tg g4 ndCheck : PublicChallenges7 → Bool) : Prop :=
  ∀ c ∈ U, ∀ (w : Witness F) (x : AspisRR.Public) (h : AspisRR.History) (ch : PublicChallenges7),
    tg ch = true → g4 ch = true → ndCheck ch = true →
    let P := AllPay.protocol c.effects c.payment c.compiled
    (input Compile.maskPivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal
      P.domain P.queryPoint P.foldPoint P.earlyGuard P.traceGuard g4
      c.effects.allocateWeights c.effects.allocateEvaluation w x h).publicCheck ch = true

/-- Pointwise real-world observation equality between `quickProvider` and `MfFix.providerWithAG`
with combined guard `fun ch => g4 ch && ndCheck ch`. -/
theorem quickProvider_pobservation_real_eq
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (tg g4 ndCheck : PublicChallenges7 → Bool)
    (htg : ∀ c ∈ U, c.effects.traceGuard = tg)
    (hg4 : ∀ c ∈ U, c.effects.guard4 = g4)
    (hsuf : QuickSufficient U tg g4 ndCheck)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide
      (compiledRows (anyTable (U.map (withCombinedGuard4 ndCheck))))
      (anyFallback (U.map (withCombinedGuard4 ndCheck)) (withCombinedGuard4 ndCheck c0) (List.mem_map_of_mem h0))
      (anyEntry (U.map (withCombinedGuard4 ndCheck)) (withCombinedGuard4 ndCheck c0) (List.mem_map_of_mem h0))
      mu nu epsChk)
    (rel : RelSpec
      (compiledRows (anyTable (U.map (withCombinedGuard4 ndCheck))))
      (anyEntry (U.map (withCombinedGuard4 ndCheck)) (withCombinedGuard4 ndCheck c0) (List.mem_map_of_mem h0)))
    (st0 simSt0 : WalletStore)
    (A : Nat → Fin 16 → Bool) (eg : List Q4 → Bool)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (env : HonestCall.Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 ndCheck))))))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State
      (WireMulti.Seed (compiledRows (anyTable (U.map (withCombinedGuard4 ndCheck)))))) :
    let U' := U.map (withCombinedGuard4 ndCheck)
    let c0' := withCombinedGuard4 ndCheck c0
    let h0' : c0' ∈ U' := List.mem_map_of_mem h0
    let schedule := anyTable U'
    let fallback := anyFallback U' c0' h0'
    let entry := anyEntry U' c0' h0'
    let rows := compiledRows schedule
    let RPq := quickProvider rows fallback entry side rel st0 simSt0 A eg tg g4 ndCheck cost charges serialize exposed
    let RPd := providerWithAG attAdapter rows fallback entry side rel st0 simSt0 A eg tg
      (fun ch => g4 ch && ndCheck ch) cost charges serialize exposed
    pobservation (pexecution RPq env .real () C d) =
    pobservation (pexecution RPd env .real () C d) := by
  intro U' c0' h0' schedule fallback entry rows RPq RPd
  apply pobservation_real_congr_code RPd _ env () C d
  intro i c' r x w pc st seed
  dsimp only [RPd, providerWithAG, MsFinal.provider]
  set j := Multi.lookup rows fallback x
  have hj : schedule[j] ∈ U' := anyTable_mem U' j
  obtain ⟨c1, hc1, hcj⟩ := List.mem_map.mp hj
  have htg_j : (rows j).protocol.traceGuard = tg := by
    show schedule[j].effects.traceGuard = tg
    rw [← hcj]; exact htg c1 hc1
  have hg4_j : (rows j).protocol.guard4 = fun ch => g4 ch && ndCheck ch := by
    show schedule[j].effects.guard4 = fun ch => g4 ch && ndCheck ch
    rw [← hcj]
    show (fun ch => c1.effects.guard4 ch && ndCheck ch) = fun ch => g4 ch && ndCheck ch
    rw [hg4 c1 hc1]
  have hsuf_j : ∀ ch, (rows j).protocol.traceGuard ch = true → g4 ch = true → ndCheck ch = true →
      (input Compile.maskPivot (rows j).protocol.g (rows j).protocol.base
        (protocolLayout (rows j).protocol) (rows j).protocol.words (rows j).protocol.tower
        (rows j).protocol.ext (rows j).protocol.terminal (rows j).protocol.domain
        (rows j).protocol.queryPoint (rows j).protocol.foldPoint
        (rows j).protocol.earlyGuard (rows j).protocol.traceGuard g4
        (rows j).aw (rows j).ae w x st.history).publicCheck ch = true := by
    intro ch htc hgc hndc
    rw [htg_j] at htc
    have hs := hsuf c1 hc1 w x st.history ch htc hgc hndc
    dsimp only [rows, compiledRows, compiledRow]
    rw [← hcj]
    exact hs
  have hrun := quickNativeCode_run_eq_defaultWithND Compile.maskPivot
    (rows j).protocol.g (rows j).protocol.base (rows j).protocol.words
    (protocolLayout (rows j).protocol) (rows j).protocol.tower (rows j).protocol.ext
    (rows j).protocol.terminal (rows j).protocol.queryPoint (rows j).protocol.foldPoint
    (rows j).protocol.earlyGuard (rows j).protocol.traceGuard g4 ndCheck
    (rows j).protocol.domain (rows j).aw (rows j).ae serialize
    i r x w pc st (Multi.projectSeed (WireMulti.protocols rows) j seed) d.oracle hsuf_j
  rw [hg4_j]
  exact hrun

theorem returned_withCombinedGuard4 (U : List CompiledPayment) (ndCheck : PublicChallenges7 → Bool)
    (h : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled) :
    ∀ c ∈ U.map (withCombinedGuard4 ndCheck), I3.CompileReturn32 c.payment c.compiled := by
  intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact h c1 hc1

theorem weights_withCombinedGuard4 (U : List CompiledPayment) (ndCheck : PublicChallenges7 → Bool)
    (h : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true) :
    ∀ c ∈ U.map (withCombinedGuard4 ndCheck), ∀ material key, c.effects.allocateWeights material key = true := by
  intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact h c1 hc1

theorem evaluation_withCombinedGuard4 (U : List CompiledPayment) (ndCheck : PublicChallenges7 → Bool)
    (h : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true) :
    ∀ c ∈ U.map (withCombinedGuard4 ndCheck), ∀ query, c.effects.allocateEvaluation query = true := by
  intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact h c1 hc1

theorem hmu_withCombinedGuard4 (U : List CompiledPayment) (ndCheck : PublicChallenges7 → Bool)
    (mu : PC50 → ℚ) (h : ∀ c ∈ U, c.effects.mu = mu) :
    ∀ c ∈ U.map (withCombinedGuard4 ndCheck), c.effects.mu = mu := by
  intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact h c1 hc1

theorem hnu_withCombinedGuard4 (U : List CompiledPayment) (ndCheck : PublicChallenges7 → Bool)
    (nu : CoinCoord50 → State → ℚ) (h : ∀ c ∈ U, c.effects.nu = nu) :
    ∀ c ∈ U.map (withCombinedGuard4 ndCheck), c.effects.nu = nu := by
  intro c hc; obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hc; exact h c1 hc1

theorem quickProvider_pobservation_sim_eq
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
    {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
    (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
    (rel : RelSpec rows entry)
    (st0 simSt0 : WalletStore)
    (A : Nat → Fin 16 → Bool) (eg : List Q4 → Bool) (tg g4 ndCheck : PublicChallenges7 → Bool)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8) (exposed : Wire → List Bytes)
    (env : HonestCall.Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (WireMulti.Seed rows))
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State (WireMulti.Seed rows)) :
    let RPq := quickProvider rows fallback entry side rel st0 simSt0 A eg tg g4 ndCheck cost charges serialize exposed
    let RPd := providerWithAG attAdapter rows fallback entry side rel st0 simSt0 A eg tg
      (fun ch => g4 ch && ndCheck ch) cost charges serialize exposed
    pobservation (pexecution RPq env .simulated () C d) =
    pobservation (pexecution RPd env .simulated () C d) := by
  intro RPq RPd
  exact congrArg pobservation (pexecution_simulated_congr_code RPd _ env () C d)

#print axioms quickNativeCode_run_eq_defaultWithND
#print axioms quickProvider_pobservation_real_eq
#print axioms quickProvider_pobservation_sim_eq

end ManySpend.Quick
end
