import AspisRRFixCSwap
import AspisRRFixBFinal

/-! Final FixC composed redirect-resistance theorems + F2 read+patch CE checks:
1. Counterexample verification under `SimSwapCloseBelowRP`:
   - `ce_fixC_F2_readPatch_repaired`: `(ceRPSwap, ceRPLSwap)` satisfies the full
     `SimSwapCloseBelowRP` at `epsRead = 1/2, delta0 = 0` for EVERY start state `s`,
     covering both Audit 2's read-history state `⟨[], [((), .requester)]⟩` and
     `fixB`'s uncounted-patches residual `⟨[((), false, 0)], []⟩`.
2. Final composed theorems (identical to `fixB` except `SimSwapCloseBelowRP` +
   `ProviderPatchCapBelow RPL b.calls P` and swap term
   `b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)`):
   - `rr_delivered_generic_final_fixC_for` / `_of_withheld` / product-law `rr_delivered_generic_final_fixC`
   - `rr_contract_generic_final_fixC_for` / `_of_withheld` / product-law `rr_contract_generic_final_fixC`. -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixC
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll5 AspisRR.BlitzAll6 AspisRR.BlitzAll7
open AspisRR.BlitzEvent
open AspisRR.BlitzB3fix
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzBoundary (mapProg extPub)
open AspisRR.BlitzB2aW2 (ParserByBytes)
open AspisRR.BlitzB2d (TranscriptShape BindingShape)
open AspisRR.BlitzAll4
open AspisRR.RoundKS14 (decision separatedNode)
open FS (emptyTable)
open AspisRR.BlitzGlue
open AspisRR.BlitzLevelBridge (Klevel)
open HonestCall HonestCall.Rev2 AspisRR.RealStatement AspisRR.RealComposition AspisRR.RealWitnessGame
  AspisRR.RealDelivered AspisRR.RealDeliveredB AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealAssemble
  AspisRR.RealKSBridge AspisRR.RealAssembleFinal AspisRR.RealHidden AspisRR.RealSwap
  AspisRR.RealSwapFinal AspisRR.RealReuse AspisRR.RealReuseKS
open AspisRR.RealKSBridge2 (Ksplit SimLiveBelow hK_split)
open AspisRR.RealCaseR (Req ValidReq kernelC)
open AspisR1.BinCombinedMerkleCollision (kappa)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open AspisR1.OraclePortStoredExperimentC4 (Input)
open AspisV8R19.OracleResampling (mean)
open AspisV8R19.MemoizedProgramLaw (eval)
open AspisRR.FixB AspisRR.FixB.Swap AspisRR.FixC.Swap
attribute [local instance] Classical.propDecidable

/-! ### 1. F2 read+patch counterexample checks under `SimSwapCloseBelowRP` -/

section CounterexampleChecks

private def ceBaseSwap :
    Provider Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Bool Unit Unit where
  publicOf := fun _ _ _ => ()
  allowed := fun _ _ => True
  allowedDecidable := fun _ _ => isTrue trivial
  wellFormed := fun _ => True
  relation := fun _ _ => True
  relationDecidable := fun _ _ => isTrue trivial
  fixedFamily := fun _ _ => True
  witnessFor := fun _ _ _ => ()
  witnessFromFamily := fun _ _ _ _ => trivial
  allowedWellFormed := fun _ _ _ _ => trivial
  allowedWitness := fun _ _ _ _ => trivial
  witnessValid := fun _ _ => True
  allocationTotal := fun _ _ => True
  witnessValid_added := fun _ _ _ _ => trivial
  allocation_total_added := fun _ _ _ => trivial
  observeRead := fun _ _ _ => ()
  simObserveRead := fun _ _ _ => ()
  initial := ()
  simInitial := ()
  sampler := fun _ _ _ _ _ _ => .done ((), ())
  code := fun _ _ _ _ _ _ _ _ => .done (none, ())
  simulate := ⟨fun _ _ _ _ _ _ => .done ((), ()), fun _ _ _ _ _ _ _ => .done (none, ())⟩
  publicationStatement := fun _ => ()
  cost := fun _ => ⟨0, 0⟩
  charges := fun _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def ceRPSwap :
    ProgProvider Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Bool Unit Unit where
  base := ceBaseSwap
  simulateP :=
    ⟨fun _ _ _ _ _ _ => .done ((), ()),
     fun _ _ _ _ _ _ _ => .ask () fun a => .done ((some a, []), ())⟩
  exposed := fun _ => []

private def ceRPLSwap :
    ProgProvider Unit Unit Unit Unit Bool Unit Bool Unit Unit Unit Bool Unit Unit where
  base := ceBaseSwap
  simulateP :=
    ⟨fun _ _ _ _ _ _ => .done ((), ()),
     fun _ _ _ _ _ _ cc => .done ((some cc, [((), cc)]), ())⟩
  exposed := fun _ => []

private def olawB : HonestCall.Law (Unit → Bool) where
  weights := [(fun _ => false, (1 / 2 : ℚ)), (fun _ => true, (1 / 2 : ℚ))]
  nonnegative := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> norm_num
  normalized := by norm_num

private def slawB (_ : Nat) : HonestCall.Law (Bool × Bool) where
  weights := [((false, false), (1 / 2 : ℚ)), ((false, true), (1 / 2 : ℚ))]
  nonnegative := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> norm_num
  normalized := by norm_num

/-- FixC F2 check: `(ceRPSwap, ceRPLSwap)` satisfies the FULL `SimSwapCloseBelowRP` at
`epsRead = 1/2, delta0 = 0` for EVERY start state `s` (empty, read-history, and non-empty-patch). -/
theorem ce_fixC_F2_readPatch_repaired :
    SimSwapCloseBelowRP ceRPSwap ceRPLSwap 1 (fun i => pairLaw olawB (slawB i)) (1 / 2) 0 := by
  refine ⟨rfl, ?_⟩
  intro i hi c r x ss s
  have hi0 : i = 0 := by omega
  subst hi0
  cases c; cases r; cases x; cases ss
  cases hp : s.patches with
  | nil =>
    cases hr : s.reads with
    | nil =>
      let φ : CallDraw Unit Bool Bool → CallDraw Unit Bool Bool := fun u => (fun _ => u.2.2, (u.2.1, u.1 ()))
      refine ⟨φ, fun _ _ _ hm => by simp at hm, ?_, ?_⟩
      · intro ev
        simp only [HonestCall.Law.mass, pairLaw, pairW, olawB, slawB, φ, List.map, List.append_nil,
          List.sum_cons, List.sum_nil]
        by_cases h00 : ev (fun _ => false, (false, false)) <;>
          by_cases h01 : ev (fun _ => false, (false, true)) <;>
          by_cases h10 : ev (fun _ => true, (false, false)) <;>
          by_cases h11 : ev (fun _ => true, (false, true)) <;>
          simp [h00, h01, h10, h11] <;> norm_num
      · intro G _
        have hgood : ∀ u : CallDraw Unit Bool Bool, SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u) := by
          intro u
          have hsEq : s = ⟨[], []⟩ := by cases s; simp at hp hr; subst hp; subst hr; rfl
          rw [hsEq]
          refine ⟨?_, ?_⟩
          · simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
              effective, findPatch, install, classify, findReader, φ]
          · intro q; cases q
            simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
              effective, findPatch, install, classify, findReader, Free, φ]
        have h0 : (pairLaw olawB (slawB 0)).mass (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u)) = 0 := by
          have heq : (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u)) = fun _ => False := by
            funext u; simp [hgood u]
          rw [heq]; simp [HonestCall.Law.mass, pairLaw, pairW, olawB, slawB]
        rw [h0]; simp
    | cons hd tl =>
      refine ⟨id, fun _ _ _ _ => rfl, fun _ => rfl, fun G hG => ?_⟩
      have hle : (pairLaw olawB (slawB 0)).mass (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u u) ≤
          (1 / 2 : ℚ) * (pairLaw olawB (slawB 0)).mass G := by
        have hdiag : ∀ u : CallDraw Unit Bool Bool, u.1 () = u.2.2 →
            SwapClose ceRPSwap ceRPLSwap 0 () () () () s u u := by
          intro u heq
          refine ⟨?_, ?_⟩
          · simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
              effective, hp, findPatch, heq]
          · intro q; cases q
            have hfr : findReader (hd :: tl) () = some hd.2 := by
              cases hd with | mk q' o' => cases q'; simp [findReader]
            simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
              effective, hp, findPatch, install, classify, hr, hfr, Free, findReader]
        have hG0 : G (fun _ => false, (false, false)) ↔ G (fun _ => false, (false, true)) :=
          hG _ _ (fun q o _ => by cases q; rfl)
        have hG1 : G (fun _ => true, (false, false)) ↔ G (fun _ => true, (false, true)) :=
          hG _ _ (fun q o _ => by cases q; rfl)
        have hd0 := hdiag (fun _ => false, (false, false)) rfl
        have hd1 := hdiag (fun _ => true, (false, true)) rfl
        simp only [HonestCall.Law.mass, pairLaw, pairW, olawB, slawB, List.map, List.append_nil,
          List.sum_cons, List.sum_nil]
        by_cases g0 : G (fun _ => false, (false, false)) <;>
          by_cases g1 : G (fun _ => true, (false, false)) <;>
          by_cases h01 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => false, (false, true)) (fun _ => false, (false, true)) <;>
          by_cases h10 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => true, (false, false)) (fun _ => true, (false, false)) <;>
          simp [← hG0, ← hG1, g0, g1, hd0, hd1, h01, h10] <;> norm_num
      have hge1 : (1 : ℚ) ≤ (((hd :: tl).length + 0 : Nat) : ℚ) := by simp
      have hscale : (1 / 2 : ℚ) * (pairLaw olawB (slawB 0)).mass G ≤
          ((((hd :: tl).length + 0 : Nat) : ℚ) * (1 / 2 : ℚ) + 0) * (pairLaw olawB (slawB 0)).mass G :=
        mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg _ _)
      exact le_trans hle hscale
  | cons p ps =>
    obtain ⟨q0, a0, o0⟩ := p
    cases q0
    refine ⟨id, fun _ _ _ _ => rfl, fun _ => rfl, fun G hG => ?_⟩
    have hcls : classify s () ≠ .installed := by
      unfold classify
      cases findReader s.reads () with
      | some o => simp
      | none => simp [hp, findPatch]
    have hins : ∀ b : Bool, (install 0 [((), b)] s).1 = s := by
      intro b
      change (match classify s () with
        | .installed => { s with patches := ((), b, 0) :: s.patches }
        | _ => s) = s
      cases h : classify s () with
      | installed => exact (hcls h).elim
      | readBefore _ => rfl
      | patchedBefore _ => rfl
    have hmatch : ∀ u : CallDraw Unit Bool Bool, u.2.2 = a0 →
        SwapClose ceRPSwap ceRPLSwap 0 () () () () s u u := by
      intro u hu
      refine ⟨?_, ?_⟩
      · simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
          effective, hp, findPatch, hu]
      · intro q; cases q
        simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
          install, hins, effective, hp, findPatch, Free]
    have hG0 : G (fun _ => false, (false, false)) ↔ G (fun _ => false, (false, true)) :=
      hG _ _ (fun q o _ => by cases q; rfl)
    have hG1 : G (fun _ => true, (false, false)) ↔ G (fun _ => true, (false, true)) :=
      hG _ _ (fun q o _ => by cases q; rfl)
    have hle : (pairLaw olawB (slawB 0)).mass (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u u) ≤
        (1 / 2 : ℚ) * (pairLaw olawB (slawB 0)).mass G := by
      cases a0 with
      | false =>
        have h00 := hmatch (fun _ => false, (false, false)) rfl
        have h10 := hmatch (fun _ => true, (false, false)) rfl
        simp only [HonestCall.Law.mass, pairLaw, pairW, olawB, slawB, List.map, List.append_nil,
          List.sum_cons, List.sum_nil]
        by_cases g0 : G (fun _ => false, (false, false)) <;>
          by_cases g1 : G (fun _ => true, (false, false)) <;>
          by_cases h01 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => false, (false, true)) (fun _ => false, (false, true)) <;>
          by_cases h11 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => true, (false, true)) (fun _ => true, (false, true)) <;>
          simp [← hG0, ← hG1, g0, g1, h00, h10, h01, h11] <;> norm_num
      | true =>
        have h01 := hmatch (fun _ => false, (false, true)) rfl
        have h11 := hmatch (fun _ => true, (false, true)) rfl
        simp only [HonestCall.Law.mass, pairLaw, pairW, olawB, slawB, List.map, List.append_nil,
          List.sum_cons, List.sum_nil]
        by_cases g0 : G (fun _ => false, (false, false)) <;>
          by_cases g1 : G (fun _ => true, (false, false)) <;>
          by_cases h00 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => false, (false, false)) (fun _ => false, (false, false)) <;>
          by_cases h10 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => true, (false, false)) (fun _ => true, (false, false)) <;>
          simp [← hG0, ← hG1, g0, g1, h00, h10, h01, h11] <;> norm_num
    have hge1 : (1 : ℚ) ≤ ((s.reads.length + (((), a0, o0) :: ps).length : Nat) : ℚ) := by
      have : 1 ≤ s.reads.length + (((), a0, o0) :: ps).length := by simp only [List.length_cons]; omega
      exact_mod_cast this
    have hscale : (1 / 2 : ℚ) * (pairLaw olawB (slawB 0)).mass G ≤
        (((s.reads.length + (((), a0, o0) :: ps).length : Nat) : ℚ) * (1 / 2 : ℚ) + 0) * (pairLaw olawB (slawB 0)).mass G :=
      mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg _ _)
    exact le_trans hle hscale

/-- Explicit state check #1: Audit 2's read-history state `⟨[], [((), .requester)]⟩` is
satisfiable under `SimSwapCloseBelowRP` at `epsRead = 1/2, delta0 = 0`. -/
theorem ce_fixC_F2_readHistory_state :
    let s : OracleState Unit Bool := ⟨[], [((), .requester)]⟩
    ∃ φ : CallDraw Unit Bool Bool → CallDraw Unit Bool Bool,
      (∀ u q o, (q, o) ∈ s.reads → (φ u).1 q = u.1 q) ∧
      (∀ ev : CallDraw Unit Bool Bool → Prop,
        (pairLaw olawB (slawB 0)).mass (fun u => ev (φ u)) = (pairLaw olawB (slawB 0)).mass ev) ∧
      ∀ G : CallDraw Unit Bool Bool → Prop, ReadDetermined s G →
        (pairLaw olawB (slawB 0)).mass (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u)) ≤
          (((s.reads.length + s.patches.length : Nat) : ℚ) * (1 / 2 : ℚ) + 0) * (pairLaw olawB (slawB 0)).mass G :=
  ce_fixC_F2_readPatch_repaired.2 0 (by omega) () () () () ⟨[], [((), .requester)]⟩

/-- Explicit state check #2: `fixB`'s uncounted-patches residual state `⟨[((), false, 0)], []⟩`
is now satisfiable under `SimSwapCloseBelowRP` at `epsRead = 1/2, delta0 = 0`. -/
theorem ce_fixC_F2_uncounted_patches_state :
    let s : OracleState Unit Bool := ⟨[((), false, 0)], []⟩
    ∃ φ : CallDraw Unit Bool Bool → CallDraw Unit Bool Bool,
      (∀ u q o, (q, o) ∈ s.reads → (φ u).1 q = u.1 q) ∧
      (∀ ev : CallDraw Unit Bool Bool → Prop,
        (pairLaw olawB (slawB 0)).mass (fun u => ev (φ u)) = (pairLaw olawB (slawB 0)).mass ev) ∧
      ∀ G : CallDraw Unit Bool Bool → Prop, ReadDetermined s G →
        (pairLaw olawB (slawB 0)).mass (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u)) ≤
          (((s.reads.length + s.patches.length : Nat) : ℚ) * (1 / 2 : ℚ) + 0) * (pairLaw olawB (slawB 0)).mass G :=
  ce_fixC_F2_readPatch_repaired.2 0 (by omega) () () () () ⟨[((), false, 0)], []⟩

end CounterexampleChecks

/-! ### 2. Delivered final theorems (FixC) -/

/-- Delivered generic final theorem (FixC): identical to `fixB` except `SimSwapCloseBelowRP` +
`ProviderPatchCapBelow RPL b.calls P` and swap term
`b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)`. -/
theorem rr_delivered_generic_final_fixC_for
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    (hHidden : HiddenReadBoundW RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Nr := by
    intro d hd H
    have h1 := readsFrom_all_le_split (entries (simJournal RPL E ctx C { d with oracle := H }))
    exact Nat.le_trans h1 (Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (hBudget d hd H).1 (hReads d hd H).1) (hReads d hd H).2)
      (Nat.le_add_right _ _))
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toIn hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hRt := rootInclusion_fixB RPL E V ctx D toIn law C pad b.submissions iv Nr
    StmtOK b.calls P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred
    (fun d hd H => (hb d hd H).2.2.2)
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H))
    call invOf hProv hInv
  have hTarget := targetHitBound_of_coinOnly law prog Nr b.calls P labels hCoin.1 extra hcount
  have hTransport' := transport_swap_RP RP RPL E ctx b.calls Nr P (fun i => pairLaw olaw (slaw i))
    epsRead delta0 hEpsRead hDelta0 hSwap hPatchCap law
    (swapResampleBelow_of law olaw b.calls slaw hI hC) C hCalls hQ eps0 hTransport
  have hK := AspisRR.BlitzBoundary.hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toIn D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_fixB RPL E V ctx D toIn law C pad b.submissions iv Nr
    StmtOK b.calls P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred olaw
    (fun d hd H => (hb d hd H).2.2.2)
    call (fun d owner k => checkedSelectorK K (rawDecoderAtFixB RPL E V ctx D toIn law C pad b.submissions iv Nr
      tgt b.calls call invOf d owner k))
    _ _ _ _ hI hGp hcount
    (fun d owner k log a g h => checkedSelectorK_valid K _ log a g h)
    hTarget hRt hEarlier hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) := by
    intro c
    exact core_for RPL E V ctx RelS law (extPub toIn D c) C
      (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0))
      (fun d => cTbl (simJournal RPL E ctx C d))
      (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) hTransport' hAligned
      (fun d h => (winAnyC_reduction RPL E V ctx RelS d x0 C (extPub toIn D c)).mp h)
  have hm := cmean_mono hc
  simp only [cmean_add, cmean_const] at hm
  have e : (fun d => RedirectDelivered RPL.base V (visible (realLog RPL E ctx C d))) =
      (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

/-- Delivered generic final theorem (FixC) taking the shrunken `WithheldOnlyPointRead` bound. -/
theorem rr_delivered_generic_final_fixC_of_withheld
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) :=
  fun hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads hAligned hLive hI hC hGp
    hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_delivered_generic_final_fixC_for RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4 b S I N P K
    StmtOK labels extra pad call invOf iv Vsrc hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldOnly RPL E V ctx toIn StmtOK b.calls P labels extra (extPub toIn D) law C
      hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld)

/-- Product-law specialization of `rr_delivered_generic_final_fixC_of_withheld`. -/
theorem rr_delivered_generic_final_fixC
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let claw := independentCoins base b.calls zero
    let olaw := carrierLaw (carrierOf D pad b.submissions (claw.weights.map fun z => mapProg toIn (coupledOf RPL E ctx C z.1)))
    let law := prodLaw claw olaw
    let slaw := coinMarginal b.calls zero
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro claw olaw law slaw Nr M tgt hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads hAligned hLive
    hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld
  have hI : OracleResample law olaw := prodLaw_resample claw olaw
  have hC : CoinResampleBelow law b.calls slaw :=
    coinResampleBelow_of_coinResample law b.calls slaw (prodLaw_coin claw olaw slaw (independentCoins_resample base b.calls zero))
  have hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw
      (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []) := by
    intro d hd
    obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw olaw d hd
    apply realizesLazyFor_sub
    apply sub_carrierOf D pad b.submissions
    rw [coupledOf_oracle]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  exact rr_delivered_generic_final_fixC_of_withheld RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4
    b S I N P K StmtOK labels extra pad call invOf iv Vsrc hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget
    hReads hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld

/-! ### 3. Contract final theorems (FixC) -/

/-- Contract generic final theorem (FixC): derives `FamilySimSwapFor` from `SimSwapCloseBelowRP`
and `ProviderPatchCapBelow RPL b.calls P`. -/
theorem rr_contract_generic_final_fixC_for
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    (hHidden : HiddenReadBoundW RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hHidden
  have parser' : ParserByBytes V := by rw [hVsrc]; exact parser
  have hb : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) callerOrigin ≤ b.work ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I ∧
      subEvents (entries (simJournal RPL E ctx C { d with oracle := H })) ≤ b.submissions := by
    intro d hd H
    exact ⟨(hBudget d hd H).1, (hReads d hd H).1, (hReads d hd H).2,
      budget_submissions b _ (hBudget d hd H)⟩
  have hQ : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) (fun _ => true) ≤ Nr := by
    intro d hd H
    have h1 := readsFrom_all_le_split (entries (simJournal RPL E ctx C { d with oracle := H }))
    exact Nat.le_trans h1 (Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add (hBudget d hd H).1 (hReads d hd H).1) (hReads d hd H).2)
      (Nat.le_add_right _ _))
  have hcount : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State, (eval H (prog d)).1.length ≤ Nr := by
    intro d hd
    exact AspisRR.BlitzBoundary.mapped_reads_of_budget RPL E ctx D C d pad b.work S I b.submissions toIn hver
      (fun H => ⟨(hb d hd H).1, (hb d hd H).2.1, (hb d hd H).2.2.1⟩)
  have hRt := rootInclusion_fixB RPL E V ctx D toIn law C pad b.submissions iv Nr
    StmtOK b.calls P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred
    (fun d hd H => (hb d hd H).2.2.2)
    (fun d hd H => (firstReads_le_len emptyTable _).trans (hcount d hd H))
    call invOf hProv hInv
  have hTarget := targetHitBound_of_coinOnly law prog Nr b.calls P labels hCoin.1 extra hcount
  have hTransport' := family_transport_swap_RP RP RPL E ctx b.calls Nr P (fun i => pairLaw olaw (slaw i))
    epsRead delta0 hEpsRead hDelta0 hSwap hPatchCap law
    (swapResampleBelow_of law olaw b.calls slaw hI hC) C hCalls hQ eps0 hTransport
  have hK := AspisRR.BlitzBoundary.hK_level RPL E ctx D law olaw C b.work S N I b.submissions toIn hver hstmt
    (fun d hd => ⟨pad, hGp d hd⟩) hb hLive
  have h3 : cmean (fun c : Coins => law.mass (fun d =>
      WithheldPatchFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d))) ≤ B3 := by
    rw [cmean_eq_mean]; exact hHidden
  have hv := vpfC_avg_le RPL E V ctx RelS (extPub toIn D) law olaw hI C _ hK
  have hfresh := third_wave_fresh_bound_fixB RPL E V ctx D toIn law C pad b.submissions iv Nr
    StmtOK b.calls P K labels extra hver hstmt parser' hCalls hStmtOK hGram hNoFail hCoin hPred olaw
    (fun d hd H => (hb d hd H).2.2.2)
    call (fun d owner k => checkedSelectorK K (rawDecoderAtFixB RPL E V ctx D toIn law C pad b.submissions iv Nr
      tgt b.calls call invOf d owner k))
    _ _ _ _ hI hGp hcount
    (fun d owner k log a g h => checkedSelectorK_valid K _ log a g h)
    hTarget hRt hEarlier hv h3
  have hc : ∀ c : Coins,
      law.mass (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) ≤
      law.mass (fun d => FreshFailureC RPL V RelS (extPub toIn D c) (simJournal RPL E ctx C d)) +
        (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) +
        witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
    intro c
    exact contract_real_bound_own_family RPL E V RelS ctx x0 law C (extPub toIn D c)
      (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) hOwnAligned hTransport' hRealAligned
  have hm := cmean_mono hc
  simp only [cmean_add, cmean_const] at hm
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

/-- Contract generic final theorem (FixC) taking the shrunken `WithheldOnlyPointRead` bound. -/
theorem rr_contract_generic_final_fixC_of_withheld
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (law : HonestCall.Law (Draw Secrets Bytes State Seed)) (olaw : HonestCall.Law (Bytes → State))
    (slaw : Nat → HonestCall.Law (Seed × Seed))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let prog := fun d => AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) :=
  fun hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_contract_generic_final_fixC_for RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4 b S I N P K
    StmtOK labels extra pad call invOf iv Vsrc hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned
    hCalls hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldOnly RPL E V ctx toIn StmtOK b.calls P labels extra (extPub toIn D) law C
      hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld)

/-- Product-law specialization of `rr_contract_generic_final_fixC_of_withheld`. -/
theorem rr_contract_generic_final_fixC
    {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample Statement Nullifier : Type}
    [Fintype Seed] [Nonempty Seed]
    (RP RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (V : PublicParser Pub Statement Nullifier)
    (ctx : Ctx) (D : Decoder) (toIn : Publication → Input) (x0 : Pub)
    (base : HonestCall.Law (Draw Secrets Bytes State Seed)) (zero : Seed × Seed)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (eps0 epsRead delta0 B3 B4 : ℚ) (b : HonestCall.Budget) (S I N P K : Nat)
    (StmtOK : Pub → Prop)
    (labels : Nat → Seed → Seed → List State) (extra : List State)
    (pad : Input)
    (call : Draw Secrets Bytes State Seed → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (invOf : Draw Secrets Bytes State Seed → Fin b.calls → Fin 3 → Finset (Fin (2^18)))
    (iv : State)
    (Vsrc : PublicParser Pub Statement Nullifier) :
    let claw := independentCoins base b.calls zero
    let olaw := carrierLaw (carrierOf D pad b.submissions (claw.weights.map fun z => mapProg toIn (coupledOf RPL E ctx C z.1)))
    let law := prodLaw claw olaw
    let slaw := coinMarginal b.calls zero
    let Nr := b.work + S + I + b.submissions * 1111
    let M := extra.length + b.calls * P
    let tgt := coinTargets b.calls labels extra
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    (hOwnAligned : OwnProveAligned RPL.base E)
    (hTransport : FamilyVisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowRP RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    (hRealAligned : ∀ d ∈ law.weights.map Prod.fst, DeliveredAligned RPL.base V (realLog RPL E ctx C d))
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hPatchCap : ProviderPatchCapBelow RPL b.calls P)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    (hWithheld : law.mass (fun d => WithheldOnlyPointRead (simJournal RPL E ctx C d)) ≤ B3),
    law.mass (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * (((Nr + b.calls * P : Nat) : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro claw olaw law slaw Nr M tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hLive hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv hEarlier hInv hWithheld
  have hI : OracleResample law olaw := prodLaw_resample claw olaw
  have hC : CoinResampleBelow law b.calls slaw :=
    coinResampleBelow_of_coinResample law b.calls slaw (prodLaw_coin claw olaw slaw (independentCoins_resample base b.calls zero))
  have hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw
      (AspisRR.RoundKS2.camp D dsep (advOf pad (mapProg toIn (coupledOf RPL E ctx C d))) b.submissions [] []) := by
    intro d hd
    obtain ⟨z, hz, H, rfl⟩ := mem_prodLaw claw olaw d hd
    apply realizesLazyFor_sub
    apply sub_carrierOf D pad b.submissions
    rw [coupledOf_oracle]
    exact List.mem_map.mpr ⟨z, hz, rfl⟩
  exact rr_contract_generic_final_fixC_of_withheld RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4
    b S I N P K StmtOK labels extra pad call invOf iv Vsrc hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap
    hRealAligned hCalls hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hPatchCap hCoin hPred hProv
    hEarlier hInv hWithheld

#check @ce_fixC_F2_readPatch_repaired
#check @ce_fixC_F2_readHistory_state
#check @ce_fixC_F2_uncounted_patches_state
#check @rr_delivered_generic_final_fixC_of_withheld
#check @rr_delivered_generic_final_fixC
#check @rr_contract_generic_final_fixC_of_withheld
#check @rr_contract_generic_final_fixC
#print axioms ce_fixC_F2_readPatch_repaired
#print axioms ce_fixC_F2_readHistory_state
#print axioms ce_fixC_F2_uncounted_patches_state
#print axioms rr_delivered_generic_final_fixC_of_withheld
#print axioms rr_delivered_generic_final_fixC
#print axioms rr_contract_generic_final_fixC_of_withheld
#print axioms rr_contract_generic_final_fixC
end AspisRR.FixC
end
