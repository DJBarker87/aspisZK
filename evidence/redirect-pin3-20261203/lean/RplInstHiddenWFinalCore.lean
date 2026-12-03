import RplHiddenWSwapHit
import RplHiddenWFiberCore
import RplInstCallKInfoProps
import SimFreshBound

/-! Final withheld-call hidden-read bound for `ManySpend.Rpl.provider` (JOB gm-hidden2):
Defines the explicit closed-form bound `B3w b S_reads I_reads` and proves
`hiddenReadWithheld_bound : HiddenReadWithheldTarget ... hN cover B3w`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.FiniteLaw ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.Rpl ManySpend.RplCoupling
open ManySpend.FiniteTree ManySpend.TraceFold ManySpend.SimFresh
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

/-- DO (2) & DO (3): ONE explicit closed-form bound for `HiddenReadWithheld`. -/
def B3w (b : HonestCall.Budget) (S_reads I_reads : Nat) : ℚ :=
  (b.calls : ℚ) * (
    (((b.calls - 1 : Nat) : ℚ) * 64) / (2 : ℚ)^190 +
    ((b.work + S_reads + I_reads + 120 * b.calls : Nat) : ℚ) *
      (1 / (2 : ℚ)^186 + 107080 / (2 : ℚ)^256) +
    ((8 * 1188 * 1188 : Nat) : ℚ) / (2 : ℚ)^256)

theorem expectation_mono_support {T : Type} (L : Law T) (f g : T → ℚ)
    (h : ∀ t ∈ L.weights.map Prod.fst, f t ≤ g t) :
    expectation L f ≤ expectation L g := by
  have core : ∀ xs : List (T × ℚ), (∀ z ∈ xs, 0 ≤ z.2) →
      (∀ t ∈ xs.map Prod.fst, f t ≤ g t) → listExpect xs f ≤ listExpect xs g := by
    intro xs
    induction xs with
    | nil => intro _ _; exact le_refl _
    | cons z xs ih =>
      intro hn hs
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hs z.1 (List.mem_cons_self)) (hn z List.mem_cons_self))
        (ih (fun w hw => hn w (List.mem_cons_of_mem z hw))
            (fun t ht => hs t (List.mem_cons_of_mem z.1 ht)))
  exact core L.weights L.nonnegative h

theorem expectation_sum_finset {T ι : Type} (L : Law T) (S : Finset ι) (f : ι → T → ℚ) :
    expectation L (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, expectation L (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [expectation_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ManySpend.FiniteLaw.expectation_add, ih]

section FinalBound

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Wire → List Bytes)
    (dom : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : HonestCall.Law PC50)

set_option hygiene false in
local notation "RPL_inst" =>
  ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant
    (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed

theorem cleanHit_expectation_le
    (hN : NonceAtom wallet)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ dom)
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (b_calls M : Nat) (hb : b_calls ≤ n) (hC : CallsBelow b_calls C)
    (k : Fin n) (hk : k.val < b_calls)
    (real orig : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    expectation (uniformLaw (↥dom → State)) (fun table =>
      expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) (fun sk =>
        let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
          dom n rest table real (replaceSeed orig k sk)
        let cr := runCleanCap M d.oracle
          (cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
            family policy familyTyped familyValid allocation initial simInitial cost charges exposed
            k.val Env d C () initial simInitial 0 0 0) OracleState.empty
        indicator (∃ x ss_k s_k dig_k j_sel pub replay,
          cr.callKInfo = some (x, ss_k, s_k, dig_k) ∧
          callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k)
            sk.simCoins dig_k id sk.publicTape = .inr (some (j_sel, pub, replay)) ∧
          ∃ q ∈ forbiddenList cr,
            (∃ a, (q, a) ∈ (evalProgram (effective s_k.patches d.oracle)
              (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
                earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x)
                x ss_k sk.simCoins sk.publicTape dig_k)).1.2) ∨
            q ∈ progQueryList (effective s_k.patches d.oracle)
              (readTasks (treeTasks pub)
                (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (sk.publicTape j_sel).tc)).queries)
                  (sk.publicTape j_sel).tr))))) ≤
      ((M + 120 * b_calls : Nat) : ℚ) * epsPProved +
      ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
  -- Clean trace depends only on `orig` (independent of `table` and `sk`)!
  let d0 : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) :=
    drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
      dom n rest (fun _ => 0) real orig
  let ct : CleanTrace := cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed
    k.val Env d0 C () initial simInitial 0 0 0
  have hct_eq : ∀ (table : ↥dom → State) (sk : S pivot g base words layout tower ext terminal queryPoint foldPoint),
      cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        k.val Env (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
          dom n rest table real (replaceSeed orig k sk)) C () initial simInitial 0 0 0 = ct := by
    intro table sk
    apply cleanCampaign_indep_k
    · rfl
    · intro i hi
      simp only [d0, drawOfInd, seedAt]
      by_cases hin : i < n
      · simp only [dif_pos hin, replaceSeed]
        have hne : (⟨i, hin⟩ : Fin n) ≠ k := fun h => hi (congrArg Fin.val h)
        simp [hne]
      · simp only [dif_neg hin]
    · intro i hi
      simp only [d0, drawOfInd, seedAt]
      by_cases hin : i < n
      · simp only [dif_pos hin, replaceSeed]
        have hne : (⟨i, hin⟩ : Fin n) ≠ k := fun h => hi (congrArg Fin.val h)
        simp [hne]
      · simp only [dif_neg hin]
  -- Define fiber map `τ : (↥dom → State) → CleanRec`
  let τ : (↥dom → State) → CleanRec := fun table =>
    runCleanCap M (extendTable dom rest.outside table) ct OracleState.empty
  -- Define hit predicate on `(table, pc, tape)`
  let Hit : (↥dom → State) → PC50 →
      Tape pivot g base words layout tower ext terminal queryPoint foldPoint → Prop :=
    fun table pc tape =>
      let cr := τ table
      ∃ x ss_k s_k dig_k j_sel pub replay,
        cr.callKInfo = some (x, ss_k, s_k, dig_k) ∧
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k)
          pc dig_k id tape = .inr (some (j_sel, pub, replay)) ∧
        ∃ q ∈ forbiddenList cr,
          (∃ a, (q, a) ∈ (evalProgram (effective s_k.patches (extendTable dom rest.outside table))
            (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x)
              x ss_k pc tape dig_k)).1.2) ∨
          q ∈ progQueryList (effective s_k.patches (extendTable dom rest.outside table))
            (readTasks (treeTasks pub)
              (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j_sel).tc)).queries)
                (tape j_sel).tr))
  -- Rewrite LHS using `hct_eq` and unfold `seedLaw` into `(pc, tape)`
  have hlhs : expectation (uniformLaw (↥dom → State)) (fun table =>
      expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) (fun sk =>
        let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
          dom n rest table real (replaceSeed orig k sk)
        let cr := runCleanCap M d.oracle
          (cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
            family policy familyTyped familyValid allocation initial simInitial cost charges exposed
            k.val Env d C () initial simInitial 0 0 0) OracleState.empty
        indicator (∃ x ss_k s_k dig_k j_sel pub replay,
          cr.callKInfo = some (x, ss_k, s_k, dig_k) ∧
          callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k)
            sk.simCoins dig_k id sk.publicTape = .inr (some (j_sel, pub, replay)) ∧
          ∃ q ∈ forbiddenList cr,
            (∃ a, (q, a) ∈ (evalProgram (effective s_k.patches d.oracle)
              (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
                earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x)
                x ss_k sk.simCoins sk.publicTape dig_k)).1.2) ∨
            q ∈ progQueryList (effective s_k.patches d.oracle)
              (readTasks (treeTasks pub)
                (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (sk.publicTape j_sel).tc)).queries)
                  (sk.publicTape j_sel).tr))))) =
      expectation wallet (fun pc =>
        expectation (tableTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint dom) (fun z =>
          indicator (Hit z.1 pc z.2))) := by
    have h1 : ∀ table,
        expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) (fun sk =>
          let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
            dom n rest table real (replaceSeed orig k sk)
          let cr := runCleanCap M d.oracle
            (cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
              family policy familyTyped familyValid allocation initial simInitial cost charges exposed
              k.val Env d C () initial simInitial 0 0 0) OracleState.empty
          indicator (∃ x ss_k s_k dig_k j_sel pub replay,
            cr.callKInfo = some (x, ss_k, s_k, dig_k) ∧
            callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k)
              sk.simCoins dig_k id sk.publicTape = .inr (some (j_sel, pub, replay)) ∧
            ∃ q ∈ forbiddenList cr,
              (∃ a, (q, a) ∈ (evalProgram (effective s_k.patches d.oracle)
                (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
                  earlyGuard traceGuard guard4 serialize variant (fun x _ => ready x)
                  x ss_k sk.simCoins sk.publicTape dig_k)).1.2) ∨
              q ∈ progQueryList (effective s_k.patches d.oracle)
                (readTasks (treeTasks pub)
                  (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (sk.publicTape j_sel).tc)).queries)
                    (sk.publicTape j_sel).tr)))) =
        expectation wallet (fun pc =>
          expectation (publicTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint) (fun tape =>
            indicator (Hit table pc tape))) := by
      intro table
      have horacle : ∀ sim, (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
          dom n rest table real sim).oracle = extendTable dom rest.outside table := by
        intro sim; funext q; unfold drawOfInd drawOf extendTable
        by_cases hq : q ∈ dom <;> simp [hq]
      simp_rw [hct_eq, horacle]
      simp only [seedLaw, expectation_bind, expectation_push, expectation_const]
      rfl
    simp_rw [h1]
    rw [expectation_comm]
    congr 1; funext pc
    simp only [tableTapeLaw, expectation_bind, expectation_push]
    convert rfl
  rw [hlhs]
  -- Define fiber-indexed swap `Φ pc cr z`
  let Φ : PC50 → CleanRec →
      ((↥dom → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) →
      ((↥dom → State) × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) :=
    fun pc cr z =>
      match cr.callKInfo with
      | some (x, ss_k, s_k, _) =>
        if x.pubBytes ∈ cr.reads then
          selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 dom (blockedOf dom cr) cover
            (adapterView variant (fun x _ => ready x) x ss_k) pc
            (fun H' => effective s_k.patches (extendTable dom rest.outside H') x.pubBytes) z
        else z
      | none => z
  -- Apply `fiber_expectation_transfer` for each fixed `pc`
  have htransfer : ∀ pc,
      expectation (tableTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint dom) (fun z =>
        indicator (Hit z.1 pc z.2)) =
      expectation (tableTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint dom) (fun z =>
        indicator (Hit (Φ pc (τ z.1) z).1 pc (Φ pc (τ z.1) z).2)) := by
    intro pc
    let TT := tableTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint dom
    exact Core.fiber_expectation_transfer
      (E := expectation TT)
      (E_sum := fun S f => expectation_sum_finset TT S f)
      (E_congr := fun f1 f2 h => by have : f1 = f2 := funext h; rw [this])
      τ (Φ pc)
      (by
        intro cr f
        dsimp only [Φ]
        cases hinfo : cr.callKInfo with
        | none => rfl
        | some info =>
          rcases info with ⟨x, ss_k, s_k, dig_k⟩
          by_cases hxr : x.pubBytes ∈ cr.reads
          · simp only [hxr, ite_true, TT, tableTapeLaw_expectation]
            exact selectedTapeSwap_mass pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 dom (blockedOf dom cr) cover
              (adapterView variant (fun x _ => ready x) x ss_k) pc
              (fun H' => effective s_k.patches (extendTable dom rest.outside H') x.pubBytes)
              (fun j H tape => anchorKeep_of_mem_reads pivot g base words layout tower ext terminal queryPoint foldPoint
                dom cover rest.outside cr s_k x.pubBytes hxr j H tape) f
          · simp only [hxr, ite_false])
      (by
        intro cr z
        dsimp only [Φ]
        cases hinfo : cr.callKInfo with
        | none => exact Iff.rfl
        | some info =>
          rcases info with ⟨x, ss_k, s_k, dig_k⟩
          by_cases hxr : x.pubBytes ∈ cr.reads
          · simp only [hxr, ite_true]
            apply runCleanCap_fiber_iff dom rest.outside M ct OracleState.empty cr _ z.1
            intro q hqb
            dsimp only [selectedTapeSwap, choiceTapeSwap]
            cases selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
                earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k) pc
                (effective s_k.patches (extendTable dom rest.outside z.1) x.pubBytes) z.2 with
            | none => rfl
            | some j =>
              exact fixedAttemptSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
                dom (blockedOf dom cr) cover j z.1 z.2 q hqb
          · simp only [hxr, ite_false])
      (fun z => indicator (Hit z.1 pc z.2))
  simp_rw [htransfer]
  -- Swap `E_wallet` back inside `E_table`!
  have hswap_back :
      expectation wallet (fun pc =>
        expectation (tableTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint dom) (fun z =>
          indicator (Hit (Φ pc (τ z.1) z).1 pc (Φ pc (τ z.1) z).2))) =
      expectation (uniformLaw (↥dom → State)) (fun table =>
        expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) (fun sk =>
          indicator (Hit (Φ sk.simCoins (τ table) (table, sk.publicTape)).1 sk.simCoins
            (Φ sk.simCoins (τ table) (table, sk.publicTape)).2))) := by
    have h1 : ∀ pc,
        expectation (tableTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint dom) (fun z =>
          indicator (Hit (Φ pc (τ z.1) z).1 pc (Φ pc (τ z.1) z).2)) =
        expectation (uniformLaw (↥dom → State)) (fun table =>
          expectation (publicTapeLaw pivot g base words layout tower ext terminal queryPoint foldPoint) (fun tape =>
            indicator (Hit (Φ pc (τ table) (table, tape)).1 pc (Φ pc (τ table) (table, tape)).2))) := by
      intro pc
      simp only [tableTapeLaw, expectation_bind, expectation_push]
      convert rfl
    simp_rw [h1]
    rw [expectation_comm]
    congr 1; funext table
    simp only [seedLaw, expectation_bind, expectation_push, expectation_const]
  rw [hswap_back]
  -- Bound the inner `seedLaw` expectation for each fixed `table`!
  apply expectation_le_const
  intro table
  let cr := τ table
  cases hinfo : cr.callKInfo with
  | none =>
    -- If `cr.callKInfo = none`, `Φ` is identity, so `Hit` is False!
    have hzero : ∀ sk : S pivot g base words layout tower ext terminal queryPoint foldPoint,
        indicator (Hit (Φ sk.simCoins cr (table, sk.publicTape)).1 sk.simCoins
        (Φ sk.simCoins cr (table, sk.publicTape)).2) = 0 := by
      intro sk
      have hΦ : Φ sk.simCoins cr (table, sk.publicTape) = (table, sk.publicTape) := by
        dsimp only [Φ]; rw [hinfo]
      rw [hΦ]
      have hfalse : ¬ Hit table sk.simCoins sk.publicTape := by
        rintro ⟨x, ss_k, s_k, dig_k, _, _, _, h, _⟩
        rw [hinfo] at h; cases h
      simp only [indicator, if_neg hfalse]
    have hnn : (0 : ℚ) ≤ ((M + 120 * b_calls : Nat) : ℚ) * epsPProved +
        ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
      have heps : (0 : ℚ) ≤ epsPProved := by rw [epsPProved_eq]; positivity
      positivity
    calc expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) _
        = expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) (fun _ => 0) := by
            congr 1; funext sk; exact hzero sk
      _ = 0 := expectation_const _ 0
      _ ≤ _ := hnn
  | some info =>
    rcases info with ⟨x, ss_k, s_k, dig_k⟩
    obtain ⟨hpatch_or, hx_read, hdig⟩ := runCleanCap_callKInfo_props' M (extendTable dom rest.outside table)
      ct OracleState.empty [] (fun _ hm => by simp [OracleState.empty] at hm) hinfo
    have hpatch : ∀ e ∈ s_k.patches, e.1 ∈ cr.patched := fun e he => by
      rcases hpatch_or e he with h1 | h2
      · simp at h1
      · exact h2
    -- Pointwise implication via `selectedTapeSwap_hit_implies_bad`!
    have hpt : ∀ sk : S pivot g base words layout tower ext terminal queryPoint foldPoint,
        indicator (Hit (Φ sk.simCoins cr (table, sk.publicTape)).1 sk.simCoins
          (Φ sk.simCoins cr (table, sk.publicTape)).2) ≤
        indicator (∃ j : Fin PTOP.CallLawPivot.K,
          let tc := publicTCReader (sk.publicTape j).tc
          let qs := (decodePublic40 tc).queries
          let old := finiteReader (publicTRPositions qs) (sk.publicTape j).tr
          let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
            (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint (sk.publicTape j).tc (sk.publicTape j).fields)
          ¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup) +
        indicator (∃ j pub replay,
          callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k)
            sk.simCoins dig_k id sk.publicTape = .inr (some (j, pub, replay)) ∧
          let tc := publicTCReader (sk.publicTape j).tc
          let old := finiteReader (publicTRPositions (decodePublic40 tc).queries) (sk.publicTape j).tr
          ∃ a ∈ (transcriptLogX x pub tc ++
                 headReadsX x (variant x) dig_k (publicCoins sk.simCoins j.val).1 old ++
                 topPatches old).map Prod.fst ++
                (treeTasks pub).map (fun t => t.address old),
            a ∈ forbiddenList cr) := by
      intro sk
      refine le_trans (Core.ind_mono ?_) (Core.ind_or_le _ _)
      intro hhit_post
      have hΦ_eq : Φ sk.simCoins cr (table, sk.publicTape) =
          selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 dom (blockedOf dom cr) cover
            (adapterView variant (fun x _ => ready x) x ss_k) sk.simCoins
            (fun H' => effective s_k.patches (extendTable dom rest.outside H') x.pubBytes)
            (table, sk.publicTape) := by
        dsimp only [Φ]; rw [hinfo]; exact if_pos hx_read
      have hτ_post : τ (Φ sk.simCoins cr (table, sk.publicTape)).1 = cr := by
        have hfib : ∀ q ∈ blockedOf dom cr,
            (Φ sk.simCoins cr (table, sk.publicTape)).1 q = table q := by
          intro q hqb
          rw [hΦ_eq]
          dsimp only [selectedTapeSwap, choiceTapeSwap]
          cases selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 (adapterView variant (fun x _ => ready x) x ss_k) sk.simCoins
              (effective s_k.patches (extendTable dom rest.outside table) x.pubBytes) sk.publicTape with
          | none => rfl
          | some j =>
            exact fixedAttemptSwap_preserves_reads pivot g base words layout tower ext terminal queryPoint foldPoint
              dom (blockedOf dom cr) cover j table sk.publicTape q hqb
        exact (runCleanCap_fiber_iff dom rest.outside M ct OracleState.empty cr _ table hfib).mpr rfl
      rcases hhit_post with ⟨x', ss_k', s_k', dig_k', j_sel, pub', replay', hinfo', hdraw', hq'⟩
      rw [hτ_post] at hinfo' hq'
      rw [hinfo, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hinfo'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hinfo'
      rw [hΦ_eq] at hdraw' hq'
      exact selectedTapeSwap_hit_implies_bad pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant ready dom cover rest.outside cr
        x ss_k s_k dig_k hinfo hpatch hx_read sk.simCoins table sk.publicTape hdig j_sel pub' replay' hdraw' hq'
    -- Bound expectation of the sum using `treeTasks_nodup_seedLaw_bound` and `rpl_patch_and_tasks_fresh`!
    have hlen : (forbiddenList cr).length ≤ M + 120 * b_calls := by
      simp only [forbiddenList, List.length_append]
      have h1 : cr.reads.length ≤ M := runCleanCap_reads_length M _ ct OracleState.empty
      let d_tab := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        dom n rest table real orig
      have hct_tab : cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
          family policy familyTyped familyValid allocation initial simInitial cost charges exposed
          k.val Env d_tab C () initial simInitial 0 0 0 = ct :=
        cleanCampaign_indep_k pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
          family policy familyTyped familyValid allocation initial simInitial cost charges exposed
          k.val Env d_tab d0 rfl (fun _ _ => rfl) (fun _ _ => rfl) C () initial simInitial 0 0 0
      have h2 : cr.patched.length ≤ 120 * (b_calls - 0) := by
        have h2' := cleanCampaign_patched_length_le pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
          family policy familyTyped familyValid allocation initial simInitial cost charges exposed
          k.val b_calls Env d_tab C () initial simInitial 0 0 0 M OracleState.empty hC
        have hor : d_tab.oracle = extendTable dom rest.outside table := by
          funext q; unfold d_tab drawOfInd drawOf extendTable
          by_cases hq : q ∈ dom <;> simp [hq]
        rw [hct_tab, hor] at h2'
        exact h2'
      simp only [Nat.sub_zero] at h2
      omega
    have hnodup := treeTasks_nodup_seedLaw_bound pivot g base words layout tower ext terminal queryPoint foldPoint wallet
    have hfresh := rpl_patch_and_tasks_fresh pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 wallet hN (adapterView variant (fun x _ => ready x) x ss_k) dig_k (forbiddenList cr)
    have heps : (0 : ℚ) ≤ epsPProved := by rw [epsPProved_eq]; positivity
    have hlen_q : ((forbiddenList cr).length : ℚ) ≤ ((M + 120 * b_calls : Nat) : ℚ) := by exact_mod_cast hlen
    calc expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) _
        ≤ expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) _ :=
          expectation_mono _ _ _ hpt
      _ = _ + _ := ManySpend.FiniteLaw.expectation_add _ _ _
      _ ≤ ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) +
          ((forbiddenList cr).length : ℚ) * epsPProved := add_le_add hnodup hfresh
      _ ≤ ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) +
          ((M + 120 * b_calls : Nat) : ℚ) * epsPProved :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen_q heps)
      _ = ((M + 120 * b_calls : Nat) : ℚ) * epsPProved +
          ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := add_comm _ _


end FinalBound
end ManySpend.RplHiddenW
end
