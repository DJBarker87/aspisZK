import AspisRRFixBSwap
import AspisRRFixBRoot
import AspisRRMergeAFinal

/-! Final FixB composed redirect-resistance theorems + Audit 2 counterexample checks:
1. Counterexample verification against Audit 2 (`AspisRRAudit2CE.lean`):
   - F1 (shift1 overflow): `ceRP1` satisfies `PatchAnswersCoinOnly` + `DeliveredTranscriptPred` with `P = 1, extra = []`.
   - F1 (adaptive `H`-dependent): `ceRP2` FAILS `PatchAnswersCoinOnly` for every `P < |State|`.
   - F2 (read-vs-program swap): `ceRPSwap`/`ceRPLSwap` satisfies `SimSwapCloseBelowR` at `epsRead = 1/2, delta0 = 0`
     on empty-patch states (breaking Audit 2's read-history obstruction); also documents and proves the residual
     non-empty-patch obstruction `⟨[((), false, 0)], []⟩` forcing `delta0 ≥ 1/2` if `s.patches.length` is uncounted.
   - F3 (delivered failed call): `ceRP_w3` FAILS `NoPatchOnFailure`.
   - F4 (`CoinResampleBelow`): satisfiable with uniform 2-point `slaw` at all ordinals, where `CoinResample` fails.
2. Final composed theorems:
   - `rr_delivered_generic_final_fixB_for` / `_of_withheld` / product-law `rr_delivered_generic_final_fixB`
   - `rr_contract_generic_final_fixB_for` / `_of_withheld` / product-law `rr_contract_generic_final_fixB`
     (with `hFamilySwap` dropped and derived from `SimSwapCloseBelowR`, zero unused premises). -/

set_option autoImplicit false
noncomputable section
namespace AspisRR.FixB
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
open AspisRR.FixB.Swap
attribute [local instance] Classical.propDecidable

/-! ### 1. Audit 2 counterexample checks (verifying every repair is real) -/

section CounterexampleChecks

private def ceState (b : Fin 256) : State := fun _ => b

private def ceBase1 (padIn : Input) :
    Provider Unit Pub Unit Unit Input Bytes State Unit Unit Unit (Fin 256) Unit Unit where
  publicOf := fun _ _ _ => padIn.statement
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
  code := fun _ _ _ _ _ _ _ _ => .done (some padIn, ())
  simulate := ⟨fun _ _ _ _ _ _ => .done ((), ()), fun _ _ _ _ _ _ _ => .done (some padIn, ())⟩
  publicationStatement := Input.statement
  cost := fun _ => ⟨0, 0⟩
  charges := fun _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def ceRP1 (padIn : Input) :
    ProgProvider Unit Pub Unit Unit Input Bytes State Unit Unit Unit (Fin 256) Unit Unit where
  base := ceBase1 padIn
  simulateP :=
    ⟨fun _ _ _ _ _ _ => .done ((), ()),
     fun _ _ _ _ _ _ cc => .done ((some padIn, [(AspisRR.Fixed.challengeInput (ceState cc), ceState cc)]), ())⟩
  exposed := fun _ => []

/-- F1 check #1 (shift1 overflow repaired): Audit 2's `ceRP1` (which forced `256 ≤ extra.length`
under old `FixedDeliveredTargetCoverP + patchTargets`) satisfies ALL FixB F1/F3/F4 premises
with `P = 1` and `extra = []`. -/
theorem ce_fixB_F1_shift1_satisfiable (padIn : Input) :
    DeliveredPatchGrammarOK (ceRP1 padIn) id (fun _ => True) 1 ∧
    NoPatchOnFailure (ceRP1 padIn) (fun _ => True) 1 ∧
    PatchAnswersCoinOnly (ceRP1 padIn) 1 1 (fun _ _ cc => [ceState cc]) ∧
    DeliveredTranscriptPred (ceRP1 padIn) id (fun _ => True) 1 (fun _ _ cc => [ceState cc]) [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _ c r x _ m ss cc qa hqa
    simp only [List.mem_singleton] at hqa; subst hqa
    exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ceState cc, rfl⟩)))
  · intro i _ c r x _ m ss cc hnone; cases hnone
  · refine ⟨fun _ _ _ _ => le_refl 1, ?_⟩
    intro i _ c r x ss sc cc qa hqa
    simp only [List.mem_singleton] at hqa; subst hqa
    exact List.mem_singleton_self _
  · intro i _ c r x _ ss sc cc qa hqa _ _ _ s hdp
    simp only [List.mem_singleton] at hqa; subst hqa
    rw [duplexPred_challenge] at hdp
    cases hdp
    exact Or.inl (by simp)

private def ceBase2 (padIn : Input) :
    Provider Unit Pub Unit State Input Bytes State Unit Unit Unit Unit Unit Unit where
  publicOf := fun _ _ _ => padIn.statement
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
  code := fun _ _ _ _ _ _ _ _ => .done (some padIn, ())
  simulate := ⟨fun _ _ _ _ _ _ => .done ((), ()), fun _ _ _ _ _ _ _ => .done (some padIn, ())⟩
  publicationStatement := Input.statement
  cost := fun _ => ⟨0, 0⟩
  charges := fun _ => ⟨0, 0, 0, 0, 0, 0, 0⟩

private def ceRP2 (padIn : Input) :
    ProgProvider Unit Pub Unit State Input Bytes State Unit Unit Unit Unit Unit Unit where
  base := ceBase2 padIn
  simulateP :=
    ⟨fun _ _ _ _ _ _ => .done ((), ()),
     fun _ _ r _ _ _ _ => .done ((some padIn, [(AspisRR.Fixed.challengeInput r, r)]), ())⟩
  exposed := fun _ => []

/-- F1 check #2 (adaptive `H`-dependent provider rejected): Audit 2's `ceRP2` FAILS
`PatchAnswersCoinOnly` for every `P < Fintype.card State` (forces `|State| ≤ P`). -/
theorem ce_fixB_F1_adaptive_rejected (padIn : Input) (P : Nat)
    (labels : Nat → Unit → Unit → List State)
    (hCoin : PatchAnswersCoinOnly (ceRP2 padIn) 1 P labels) :
    Fintype.card State ≤ P := by
  have hall : ∀ s : State, s ∈ labels 0 () () := fun s =>
    hCoin.2 0 (by omega) () s padIn.statement () () () (AspisRR.Fixed.challengeInput s, s) (List.mem_singleton_self _)
  have hsub : (Finset.univ : Finset State) ⊆ (labels 0 () ()).toFinset :=
    fun s _ => List.mem_toFinset.mpr (hall s)
  calc Fintype.card State = (Finset.univ : Finset State).card := rfl
    _ ≤ (labels 0 () ()).toFinset.card := Finset.card_le_card hsub
    _ ≤ (labels 0 () ()).length := List.toFinset_card_le _
    _ ≤ P := hCoin.1 0 (by omega) () ()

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

/-- F2 check #1: on Audit 2's read-history state `s = ⟨[], [((), .requester)]⟩` (and on
any empty-patch state), `(ceRPSwap, ceRPLSwap)` satisfies the linear-in-reads bound with
`epsRead = 1/2, delta0 = 0` (Audit 2's read-history obstruction no longer forces `delta0 ≥ 1/2`). -/
theorem ce_fixB_F2_readHistory_repaired :
    ∀ (s : OracleState Unit Bool), s.patches = [] →
      ∃ φ : CallDraw Unit Bool Bool → CallDraw Unit Bool Bool,
        (∀ u q o, (q, o) ∈ s.reads → (φ u).1 q = u.1 q) ∧
        (∀ ev : CallDraw Unit Bool Bool → Prop,
          (pairLaw olawB (slawB 0)).mass (fun u => ev (φ u)) = (pairLaw olawB (slawB 0)).mass ev) ∧
        ∀ G : CallDraw Unit Bool Bool → Prop, ReadDetermined s G →
          (pairLaw olawB (slawB 0)).mass (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u)) ≤
            ((s.reads.length : ℚ) * (1 / 2 : ℚ) + 0) * (pairLaw olawB (slawB 0)).mass G := by
  intro s hsp
  cases hr : s.reads with
  | nil =>
    -- Exact 0-error coupling swapping oracle bit with code-coin bit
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
        have hsEq : s = ⟨[], []⟩ := by cases s; simp at hsp hr; subst hsp; subst hr; rfl
        rw [hsEq]
        refine ⟨?_, ?_⟩
        · simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
            effective, findPatch, install, classify, findReader, φ]
        · intro q
          cases q
          simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
            effective, findPatch, install, classify, findReader, Free, φ]
      have h0 : (pairLaw olawB (slawB 0)).mass (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u)) = 0 := by
        have heq : (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u)) = fun _ => False := by
          funext u; simp [hgood u]
        rw [heq]; simp [HonestCall.Law.mass, pairLaw, pairW, olawB, slawB]
      rw [h0]
      simp
  | cons hd tl =>
    -- `s.reads.length ≥ 1`, so `id` gives bad mass ≤ (1/2) * mass G ≤ s.reads.length * (1/2) * mass G
    refine ⟨id, fun _ _ _ _ => rfl, fun _ => rfl, fun G _ => ?_⟩
    have hge1 : (1 : ℚ) ≤ ((hd :: tl).length : ℚ) := by simp
    have hle : (pairLaw olawB (slawB 0)).mass (fun u => G u ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u u) ≤
        (1 / 2 : ℚ) * (pairLaw olawB (slawB 0)).mass G := by
      -- For `u.1 () = u.2.2` and `s.patches = []`, `SwapClose` holds (both return `some (u.1 ())` and leave same effective)
      have hdiag : ∀ u : CallDraw Unit Bool Bool, u.1 () = u.2.2 →
          SwapClose ceRPSwap ceRPLSwap 0 () () () () s u u := by
        intro u heq
        refine ⟨?_, ?_⟩
        · simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
            effective, hsp, findPatch, heq]
        · intro q
          cases q
          have hfr : findReader (hd :: tl) () = some hd.2 := by
            cases hd with | mk q' o' => cases q'; simp [findReader]
          simp [simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
            effective, hsp, findPatch, install, classify, hr, hfr, Free, findReader]
      -- On the 4 atoms of `pairLaw olawB (slawB 0)`, `G` depends only on `u.1 ()` since `() ∈ s.reads`
      have hG0 : G (fun _ => false, (false, false)) ↔ G (fun _ => false, (false, true)) :=
        ‹ReadDetermined s G› _ _ (fun q o _ => by cases q; rfl)
      have hG1 : G (fun _ => true, (false, false)) ↔ G (fun _ => true, (false, true)) :=
        ‹ReadDetermined s G› _ _ (fun q o _ => by cases q; rfl)
      have hd0 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => false, (false, false)) (fun _ => false, (false, false)) :=
        hdiag _ rfl
      have hd1 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => true, (false, true)) (fun _ => true, (false, true)) :=
        hdiag _ rfl
      simp only [HonestCall.Law.mass, pairLaw, pairW, olawB, slawB, List.map, List.append_nil,
        List.sum_cons, List.sum_nil]
      by_cases g0 : G (fun _ => false, (false, false)) <;>
        by_cases g1 : G (fun _ => true, (false, false)) <;>
        by_cases h01 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => false, (false, true)) (fun _ => false, (false, true)) <;>
        by_cases h10 : SwapClose ceRPSwap ceRPLSwap 0 () () () () s (fun _ => true, (false, false)) (fun _ => true, (false, false)) <;>
        simp [← hG0, ← hG1, g0, g1, hd0, hd1, h01, h10] <;> norm_num
    have hscale : (1 / 2 : ℚ) * (pairLaw olawB (slawB 0)).mass G ≤
        (((hd :: tl).length : ℚ) * (1 / 2 : ℚ) + 0) * (pairLaw olawB (slawB 0)).mass G := by
      have hm0 := mass_nonneg (pairLaw olawB (slawB 0)) G
      have h1 : (1 / 2 : ℚ) ≤ ((hd :: tl).length : ℚ) * (1 / 2 : ℚ) + 0 := by linarith
      exact mul_le_mul_of_nonneg_right h1 hm0
    exact le_trans hle hscale

/-- F2 residual check (honest note per COMMON.md): if `s.patches` is non-empty while `s.reads = []`
(e.g., `s = ⟨[((), false, 0)], []⟩`), `SimSwapCloseBelowR` (which counts `s.reads.length` only)
STILL forces `1/2 ≤ delta0` on `(ceRPSwap, ceRPLSwap)` — a full read+patch repair counts
`s.reads.length + s.patches.length`. -/
theorem ce_fixB_F2_uncounted_patches_residual (epsRead delta0 : ℚ)
    (hS : SimSwapCloseBelowR ceRPSwap ceRPLSwap 1 (fun i => pairLaw olawB (slawB i)) epsRead delta0) :
    (1 / 2 : ℚ) ≤ delta0 := by
  let s : OracleState Unit Bool := ⟨[((), false, 0)], []⟩
  obtain ⟨φ, _, hpres, hbad⟩ := hS.2 0 (by omega) () () () () s
  have hb := hbad (fun _ => True) (fun _ _ _ => Iff.rfl)
  simp only [s, List.length_nil, Nat.cast_zero, zero_mul, zero_add, mass_true, mul_one] at hb
  have hnotClose : ∀ u : CallDraw Unit Bool Bool, (φ u).2.2 = true →
      ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u) := by
    intro u htrue hcl
    have hres := hcl.1
    simp [s, simPhaseCall, ceRPSwap, ceRPLSwap, plift, embed, lift, PTrace.bind, PTrace.runFrom,
      effective, findPatch, htrue] at hres
  have hge : (1 / 2 : ℚ) ≤ (pairLaw olawB (slawB 0)).mass
      (fun u => True ∧ ¬ SwapClose ceRPSwap ceRPLSwap 0 () () () () s u (φ u)) := by
    have hm1 : (pairLaw olawB (slawB 0)).mass (fun u : CallDraw Unit Bool Bool => u.2.2 = true) = 1 / 2 := by
      simp [HonestCall.Law.mass, pairLaw, pairW, olawB, slawB]; norm_num
    rw [← hm1, ← hpres (fun u : CallDraw Unit Bool Bool => u.2.2 = true)]
    exact mass_mono _ _ _ (fun u hu => ⟨trivial, hnotClose u hu⟩)
  exact le_trans hge hb

/-- F3 check: Audit 2's delivered-failed-call counterexample (`reply = none` with non-empty patch)
FAILS `NoPatchOnFailure`. -/
theorem ce_fixB_F3_failed_patch_rejected (padIn : Input) :
    ¬ NoPatchOnFailure
      (⟨{ publicOf := fun _ _ _ => padIn.statement,
          allowed := fun _ _ => True, allowedDecidable := fun _ _ => isTrue trivial,
          wellFormed := fun _ => True, relation := fun _ _ => True,
          relationDecidable := fun _ _ => isTrue trivial, fixedFamily := fun _ _ => True,
          witnessFor := fun _ _ _ => (), witnessFromFamily := fun _ _ _ _ => trivial,
          allowedWellFormed := fun _ _ _ _ => trivial, allowedWitness := fun _ _ _ _ => trivial,
          witnessValid := fun _ _ => True, allocationTotal := fun _ _ => True,
          witnessValid_added := fun _ _ _ _ => trivial, allocation_total_added := fun _ _ _ => trivial,
          observeRead := fun _ _ _ => (), simObserveRead := fun _ _ _ => (),
          initial := (), simInitial := (),
          sampler := fun _ _ _ _ _ _ => .done ((), ()),
          code := fun _ _ _ _ _ _ _ _ => .done (none, ()),
          simulate := ⟨fun _ _ _ _ _ _ => .done ((), ()), fun _ _ _ _ _ _ _ => .done (none, ())⟩,
          publicationStatement := Input.statement,
          cost := fun _ => ⟨0, 0⟩, charges := fun _ => ⟨0, 0, 0, 0, 0, 0, 0⟩ },
        ⟨fun _ _ _ _ _ _ => .done ((), ()),
         fun _ _ _ _ _ _ _ => .done ((none, [([], ceState 0)]), ())⟩,
        fun _ => []⟩ :
        ProgProvider Unit Pub Unit Unit Input Bytes State Unit Unit Unit Unit Unit Unit)
      (fun _ => True) 1 := by
  intro hnf
  have h := hnf 0 (by omega) () () padIn.statement trivial () () () rfl
  simp at h

private def ceDrawB (b : Bool) : Draw Unit Unit Bool Bool where
  family := ()
  oracle := fun _ => false
  samplerCoins := fun _ => false
  codeCoins := fun _ => false
  simSamplerCoins := fun _ => false
  simCodeCoins := fun k => if k = 0 then b else false
  ownCoins := fun _ => false

private def ceLawB : HonestCall.Law (Draw Unit Unit Bool Bool) where
  weights := [(ceDrawB false, (1 / 2 : ℚ)), (ceDrawB true, (1 / 2 : ℚ))]
  nonnegative := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> norm_num
  normalized := by norm_num

/-- F4 check: `CoinResampleBelow` holds at `n = 1` with uniform 2-point `slawB` at ALL ordinals,
whereas unrestricted `CoinResample` fails at `k = 1`. -/
theorem ce_fixB_F4_coinResampleBelow_repaired :
    CoinResampleBelow ceLawB 1 slawB ∧ ¬ CoinResample ceLawB slawB := by
  constructor
  · intro k hk ev
    have hk0 : k = 0 := by omega
    subst hk0
    have hset : ∀ b1 b2 : Bool, setCoins (ceDrawB b1) 0 (false, b2) = ceDrawB b2 := by
      intro b1 b2
      cases b1 <;> cases b2 <;>
        (simp only [setCoins, ceDrawB]; congr 1 <;> funext m <;> cases m <;> rfl)
    simp only [HonestCall.Law.mass, ceLawB, slawB, hset, List.map, List.sum_cons, List.sum_nil]
    by_cases h0 : ev (ceDrawB false) <;> by_cases h1 : ev (ceDrawB true) <;> simp [h0, h1] <;> norm_num
  · intro hC
    have h1 := hC 1 (fun d => d.simCodeCoins 1 = true)
    simp only [HonestCall.Law.mass, ceLawB, slawB, setCoins, ceDrawB, List.map, List.sum_cons,
      List.sum_nil] at h1
    norm_num at h1

end CounterexampleChecks

/-! ### 2. Delivered final theorems (FixB) -/

/-- Delivered generic final theorem (FixB): repairs F1 (coin-only labels + `DeliveredTranscriptPred`,
no `FixedDeliveredTargetCoverP` or `starts`), F2 (`SimSwapCloseBelowR` with linear read loss),
F3 (`NoPatchOnFailure`), and F4 (`CoinResampleBelow`, `StmtOK`-guarded grammar, cap `K`). -/
theorem rr_delivered_generic_final_fixB_for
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
    -- System description: verifier and publication projection.
    ∀ (hver : ∀ p, E.verify p = verifyI D (toIn p)) (hstmt : ∀ p, RPL.base.publicationStatement p = (toIn p).statement)
    -- Privacy lane: original simulator transport and read-bounded one-call swap (F2).
    (hTransport : VisibleTransportFor RP E ctx law C eps0)
    (hEpsRead : 0 ≤ epsRead) (hDelta0 : 0 ≤ delta0)
    (hSwap : SimSwapCloseBelowR RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
    -- Campaign owner: structural call ceiling, and one budget on every oracle.
    (hCalls : CallsBelow b.calls C)
    (hBudget : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      Budgeted b (entries (simJournal RPL E ctx C { d with oracle := H })))
    -- Provider/system owner: simulator and verifier service read envelopes.
    (hReads : ∀ d ∈ law.weights.map Prod.fst, ∀ H : Bytes → State,
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL E ctx C { d with oracle := H })) verOrigin ≤ I)
    -- Provider owner: alignment and live simulator read grammar.
    (hAligned : SimDeliveredAlignedFor RPL E V ctx law C)
    (hLive : ∀ d ∈ law.weights.map Prod.fst, SimLiveBelow D (mapProg toIn (coupledOf RPL E ctx C d)) N)
    -- Law resampling (F4: `CoinResampleBelow`) and lazy realization.
    (hI : OracleResample law olaw) (hC : CoinResampleBelow law b.calls slaw)
    (hGp : ∀ d ∈ law.weights.map Prod.fst, RealizesLazyFor olaw (prog d))
    -- System/provider: honest statements obey `StmtOK` (notes item 17), parser agreement.
    (hStmtOK : HonestStatementsOK RPL.base law StmtOK)
    (hVsrc : V = Vsrc) (parser : ParserByBytes Vsrc)
    -- Provider owner (F1, F3, F4): guarded grammar, no patch on failure, coin-only labels, transcript predecessor.
    (hGram : DeliveredPatchGrammarOK RPL toIn StmtOK b.calls)
    (hNoFail : NoPatchOnFailure RPL StmtOK b.calls)
    (hCoin : PatchAnswersCoinOnly RPL b.calls P labels)
    (hPred : DeliveredTranscriptPred RPL toIn StmtOK b.calls labels extra)
    -- Provider / privacy lane: root-call invariant, earlier-patch bound, and parameterized K-cap inventory.
    (hProv : ProviderRootDataCleanD RPL E ctx D toIn law C pad b.submissions tgt call)
    (hEarlier : EarlierBelowRootPatchBoundD RPL E ctx law C call B4)
    (hInv : ProviderCallInventoryDK RPL E ctx law C b.calls K call invOf)
    -- Hidden-read plug.
    (hHidden : HiddenReadBoundW RPL E V ctx (extPub toIn D) law C B3),
    law.mass (fun d => RedirectDelivered RP.base V (visible (realLog RP E ctx C d))) ≤
      Klevel b.work N (b.work + S + I) b.submissions +
      (((b.calls * 3 : Nat) : ℚ) * ((Nr : ℚ) * kernelC K) + kappa Nr +
        ((Nr : ℚ) * M / Fintype.card State) + ((Nr : ℚ) * 16842752 / Fintype.card State)) +
      B4 + B3 + (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro Nr M prog tgt hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv hHidden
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
  have hTransport' := transport_swap_R RP RPL E ctx b.calls Nr (fun i => pairLaw olaw (slaw i))
    epsRead delta0 hEpsRead hDelta0 hSwap law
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
        (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) := by
    intro c
    exact core_for RPL E V ctx RelS law (extPub toIn D c) C (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0))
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

/-- Delivered generic final theorem (FixB) taking the shrunken `WithheldOnlyPointRead` bound
(only genuinely withheld `deliver = false`, publishing `some pub` calls; delivered failed calls
excluded via `NoPatchOnFailure`). -/
theorem rr_delivered_generic_final_fixB_of_withheld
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
    (hSwap : SimSwapCloseBelowR RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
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
      B4 + B3 + (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) :=
  fun hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads hAligned hLive hI hC hGp
    hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_delivered_generic_final_fixB_for RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4 b S I N P K
    StmtOK labels extra pad call invOf iv Vsrc hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads
    hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldOnly RPL E V ctx toIn StmtOK b.calls P labels extra (extPub toIn D) law C
      hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld)

/-- Product-law specialization of `rr_delivered_generic_final_fixB_of_withheld`. -/
theorem rr_delivered_generic_final_fixB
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
    (hSwap : SimSwapCloseBelowR RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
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
      B4 + B3 + (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) := by
  intro claw olaw law slaw Nr M tgt hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget hReads hAligned hLive
    hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv hWithheld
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
  exact rr_delivered_generic_final_fixB_of_withheld RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4
    b S I N P K StmtOK labels extra pad call invOf iv Vsrc hver hstmt hTransport hEpsRead hDelta0 hSwap hCalls hBudget
    hReads hAligned hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv hWithheld

/-! ### 3. Contract final theorems (FixB — `hFamilySwap` dropped and derived from `SimSwapCloseBelowR`) -/

/-- Contract generic final theorem (FixB): derives `FamilySimSwapFor` from `SimSwapCloseBelowR`,
dropping the redundant `hFamilySwap` premise (F4), with zero unused premises. -/
theorem rr_contract_generic_final_fixB_for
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
    (hSwap : SimSwapCloseBelowR RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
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
      B4 + B3 + (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro Nr M prog tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv hHidden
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
  have hTransport' := family_transport_swap_R RP RPL E ctx b.calls Nr (fun i => pairLaw olaw (slaw i))
    epsRead delta0 hEpsRead hDelta0 hSwap law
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
        (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) +
        witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c)) +
        witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
    intro c
    exact contract_real_bound_own_family RPL E V RelS ctx x0 law C (extPub toIn D c)
      (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) hOwnAligned hTransport' hRealAligned
  have hm := cmean_mono hc
  simp only [cmean_add, cmean_const] at hm
  have e : (fun d => RedirectContract RPL.base V (realLog RPL E ctx C d)) =
      (fun d => RedirectContract RP.base V (realLog RP E ctx C d)) := by
    funext d; unfold realLog; rw [hSwap.1]
  rw [e] at hm
  rw [← cmean_eq_mean]
  linarith

/-- Contract generic final theorem (FixB) taking the shrunken `WithheldOnlyPointRead` bound. -/
theorem rr_contract_generic_final_fixB_of_withheld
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
    (hSwap : SimSwapCloseBelowR RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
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
      B4 + B3 + (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) :=
  fun hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls hBudget hReads
    hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv hWithheld =>
  rr_contract_generic_final_fixB_for RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4 b S I N P K
    StmtOK labels extra pad call invOf iv Vsrc hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned
    hCalls hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv
    (hiddenReadBoundW_of_withheldOnly RPL E V ctx toIn StmtOK b.calls P labels extra (extPub toIn D) law C
      hCalls hStmtOK hGram hNoFail hCoin hPred B3 hWithheld)

/-- Product-law specialization of `rr_contract_generic_final_fixB_of_withheld`. -/
theorem rr_contract_generic_final_fixB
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
    (hSwap : SimSwapCloseBelowR RP RPL b.calls (fun i => pairLaw olaw (slaw i)) epsRead delta0)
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
      B4 + B3 + (eps0 + b.calls * ((Nr : ℚ) * epsRead + delta0)) +
      mean (fun c : Coins => witnessAdvantageAnyX RPL.base V RelS law (witnessAdversaryC RPL E V ctx x0 C (extPub toIn D c))) +
      witnessAdvantageAnyX RPL.base V RPL.base.relation law (ownWitnessAdversary RPL E ctx x0 C) := by
  intro claw olaw law slaw Nr M tgt hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap hRealAligned hCalls
    hBudget hReads hLive hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier hInv hWithheld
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
  exact rr_contract_generic_final_fixB_of_withheld RP RPL E V ctx D toIn x0 law olaw slaw C eps0 epsRead delta0 B3 B4
    b S I N P K StmtOK labels extra pad call invOf iv Vsrc hver hstmt hOwnAligned hTransport hEpsRead hDelta0 hSwap
    hRealAligned hCalls hBudget hReads hLive hI hC hGp hStmtOK hVsrc parser hGram hNoFail hCoin hPred hProv hEarlier
    hInv hWithheld

#check @ce_fixB_F1_shift1_satisfiable
#check @ce_fixB_F1_adaptive_rejected
#check @ce_fixB_F2_readHistory_repaired
#check @ce_fixB_F2_uncounted_patches_residual
#check @ce_fixB_F3_failed_patch_rejected
#check @ce_fixB_F4_coinResampleBelow_repaired
#check @rr_delivered_generic_final_fixB_of_withheld
#check @rr_delivered_generic_final_fixB
#check @rr_contract_generic_final_fixB_of_withheld
#check @rr_contract_generic_final_fixB
#print axioms ce_fixB_F1_shift1_satisfiable
#print axioms ce_fixB_F1_adaptive_rejected
#print axioms ce_fixB_F2_readHistory_repaired
#print axioms ce_fixB_F2_uncounted_patches_residual
#print axioms ce_fixB_F3_failed_patch_rejected
#print axioms ce_fixB_F4_coinResampleBelow_repaired
#print axioms rr_delivered_generic_final_fixB_of_withheld
#print axioms rr_delivered_generic_final_fixB
#print axioms rr_contract_generic_final_fixB_of_withheld
#print axioms rr_contract_generic_final_fixB
end AspisRR.FixB
end
