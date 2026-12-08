import R2LPAllAttempt
import V1RawConditioned
import AdaptiveWalletTransport
import AspisPrivacyCertificate62r1
import AspisPrivacyCertificate62s0
import AspisPrivacyCertificate63g19

/-! Single-call adaptive probability bound for `hasAllSlotsPoleTrace` on any `AspisData` family
`a : I → AspisData pivot F E` and any prefix observer `d : TwoPhase (AU a) State Bool R Q1 0`
with trivial continuation `d.after := fun o _ => .done o`:

  `mass (uniform × mu) (fun hc => hasAllSlotsPoleTrace ... (guarded33 ...) = true)`
    `≤ Q1/2^186 + 1256/2^159 + 1/2^108 + 1/2^200 + 56/2^190`.

Reuses `outputProgram62`, `ComposeFactor38P.occurrence_split_run38`,
`R2LRepairHelperModel.pole_mass45_allSlots`, `AdaptiveWeighted.privacy_final_good_distinct65A`,
`AdaptiveWallet.conditioned_numeric`, and `AdaptiveWallet.numeric_charged`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical
open scoped BigOperators

namespace ManySpend.Quick.AllSlots

open PTOP PTOP.R2L.Repair
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P
open PTOP.ComposeChallenge40P PTOP.ComposeStop45P PTOP.ComposeStop46P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate51P
open PTOP.AspisPrivacyCertificate55dP PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56bP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57eP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58bP PTOP.AspisPrivacyCertificate58cP PTOP.AspisPrivacyCertificate58eP
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.EarlyRows PTOP.CallLawPivot
open PrivacyGame PrivacyGame.Chain PrivacyGame.Chain.Adaptive PrivacyGame.Chain.Carrier
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

local infix:25 " ≃ₑ " => _root_.Equiv
attribute [local irreducible] guarded33 Finset.sum Finset.univ Fintype.card mass weightK51

/-! ## 1. Generic Boolean Output Tree on `guarded33` -/

def poleCode {C D : Type} (s : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) : Code33 Bool :=
  outputProgram62 (guarded33 s store) emit

def poleTree {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (c : PC50) :
    Tree ↥(AD57 s0 store) State Bool 28423216 :=
  observationTree29 (enc57 s0 store) id false 28423216
    (erase33 (poleCode (withCoins50 s0 c) store emit))

def poleCollision {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (c : PC50)
    (sigma : ↥(S57 s0 store) → State) (u : Fin 28423216 → State) : Prop :=
  AnswerCollision30 (S57 s0 store) (poleTree s0 store emit c) sigma
    (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
      (poleTree s0 store emit c) sigma) u

theorem poleTree_real {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (c : PC50) (x : ↥(AD57 s0 store) → State) :
    let s := withCoins50 s0 c
    let H : Hash := fun b => x (enc57 s0 store b)
    real (poleTree s0 store emit c) x = emit (eval (nativeLabelHash36s H) (guarded33 s store)) := by
  intro s H
  let p := poleCode s store emit
  have erase_ext := erase_eval36s H p
  have erase_base := erase_eval36s H (guarded33 s store)
  have base_len : (eval (nativeLabelHash36s H) (guarded33 s store)).1.length ≤ 28423216 := by
    rw [erase_honest38] at erase_base
    have lengths := congrArg (fun z => z.1.length) erase_base
    simp only [List.length_map] at lengths
    exact lengths ▸ honestCallGuarded_slots21 H s store
  have bound : (eval H (erase33 p)).1.length ≤ 28423216 := by
    rw [erase_ext]
    simp only [List.length_map]
    change (eval (nativeLabelHash36s H) (outputProgram62 (guarded33 s store) emit)).1.length ≤ _
    rw [eval_outputProgram63]
    exact base_len
  change real (ComposeP.toTree (enc57 s0 store) mode29 id false 28423216 (erase33 p)) x = _
  rw [ComposeP.toTree_real _ _ _ _ _ _ x bound]
  change (eval H (erase33 p)).2 = _
  rw [erase_ext]
  change (eval (nativeLabelHash36s H) (outputProgram62 (guarded33 s store) emit)).2 = _
  rw [eval_outputProgram63]

theorem poleTree_fresh_reads {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (c : PC50)
    (sigma : ↥(S57 s0 store) → State) (u : Fin 28423216 → State) :
    (fresh (S57 s0 store) (poleTree s0 store emit c) (fun _ => none) u sigma).reads =
      (fresh (S57 s0 store) (gameTree57 s0 store id c) (fun _ => none) u sigma).reads := by
  unfold poleTree poleCode gameTree57
  rw [toTree_fresh29, toTree_fresh29, ← erase_honest38 (withCoins50 s0 c) store]
  exact tape_outputProgram_reads62 (S57 s0 store) (enc57 s0 store) sigma (cut38 store) false
    28423216 (guarded33 (withCoins50 s0 c) store) emit (fun _ => none) u

theorem poleTree_preCover {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool)
    (guard : sourcePublicCheck s0.publicInput = true)
    (c2width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat), ((backbone21 s0).encodeC2 r hs i).length = 128)
    (x : Space ↥(AD57 s0 store) State PC50 28423216) :
    ∀ a ∈ (freshRun (S57 s0 store) (poleTree s0 store emit) x).reads,
      ∃ w ∈ windows56 s0.publicInput.pubBytes.length a.val,
        (∃ i : Fin 28423216, x.2.2 i = w) ∨ (∃ cn : CoinCoord50, x.2.1 cn = w) := by
  intro a ha
  change a ∈ (fresh (S57 s0 store) (poleTree s0 store emit x.2.1) (fun _ => none) x.2.2
    (sharedContext (S57 s0 store) x.1)).reads at ha
  rw [poleTree_fresh_reads] at ha
  exact preCover57 s0 store id guard c2width x a ha

theorem poleTree_noAlias {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (x : Space ↥(AD57 s0 store) State PC50 28423216) :
    ¬ PrivacyGame.Chain.Alias (S57 s0 store) (poleTree s0 store emit) x := by
  unfold poleTree
  exact off_Alias29 (O := Bool) (Z := Bool) (S57 s0 store) (enc57 s0 store) id false 28423216
    (fun c => erase33 (poleCode (withCoins50 s0 c) store emit)) x

theorem poleTree_collision_old {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (c : PC50)
    (sigma : ↥(S57 s0 store) → State) (u : Fin 28423216 → State) :
    poleCollision s0 store emit c sigma u ↔
      AnswerCollision30 (S57 s0 store) (gameTree57 s0 store id c) sigma
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree57 s0 store id c) sigma) u := by
  obtain ⟨r, hr⟩ := pos_guarded_total62 (S57 s0 store) (enc57 s0 store) sigma (withCoins50 s0 c) store u
  let kind : ↥(AD57 s0 store) → Option WholeKind30 :=
    fun a => wholeKind35 (kindOf35 s0.publicInput.pubBytes.length a.val)
  have old := coll_events38 (S57 s0 store) sigma (enc57 s0 store) id (cut38 store) kind
    28423216 (guarded33 (withCoins50 s0 c) store) u r hr
  have enlargedRun := pos_outputProgram62 (S57 s0 store) (enc57 s0 store) sigma 28423216
    (guarded33 (withCoins50 s0 c) store) (fun _ => none) u r emit hr
  let rExt : Res38 ↥(AD57 s0 store) Bool :=
    ⟨emit (r.evs.map (fun e => (e.ra, e.val)), r.out), r.cache, r.evs⟩
  have enlargedRunTyped : posRun38 (S57 s0 store) (enc57 s0 store) sigma 28423216
      (poleCode (withCoins50 s0 c) store emit) (fun _ => none) u = some rExt := enlargedRun
  have enlarged := coll_events38 (O := Bool) (Z := Bool) (S57 s0 store) sigma (enc57 s0 store)
    (fun o : Bool => o) false kind 28423216 (poleCode (withCoins50 s0 c) store emit) u rExt enlargedRunTyped
  have hleft : poleCollision s0 store emit c sigma u ↔ CollEv38 kind r.evs := by
    unfold poleCollision poleTree wholeClassifier35
    convert enlarged using 1 <;> rfl
  have hright : AnswerCollision30 (S57 s0 store) (gameTree57 s0 store id c) sigma
      (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
        (gameTree57 s0 store id c) sigma) u ↔ CollEv38 kind r.evs := by
    unfold gameTree57 wholeClassifier35
    rw [← erase_honest38 (withCoins50 s0 c) store]
    convert old using 1 <;> rfl
  exact hleft.trans hright.symm

theorem poleTree_collisionBound {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (pc : (↥(AD57 s0 store) → State) × PC50) :
    mass (uniform : (Fin 28423216 → State) → ℚ)
      (poleCollision s0 store emit pc.2 (sharedContext (S57 s0 store) pc.1)) ≤ Coll30 := by
  have eq := mass_event_congr62 (uniform : (Fin 28423216 → State) → ℚ) _ _
    (poleTree_collision_old s0 store emit pc.2 (sharedContext (S57 s0 store) pc.1))
  rw [eq]
  exact collisionBound57 s0 store id
    (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
      (gameTree57 s0 store id pc.2) (sharedContext (S57 s0 store) pc.1)) pc

private theorem poleTree_record {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (c : PC50) :
    poleTree s0 store emit c =
      observationTree29 (enc57 s0 store) emit false 28423216
        (erase33 (recordRoles62 (guarded33 (withCoins50 s0 c) store))) := by
  unfold poleTree poleCode outputProgram62
  rw [erase_bind33]
  exact tree_bind_pure62 _ id _ emit _ _

theorem poleTree_fresh_couple {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (c : PC50) (h : ↥(AD57 s0 store) → State)
    (u : Fin 28423216 → State) (r : Res38 (AdS38 (withCoins50 s0 c) store) CallResult21)
    (lane_run : posRun38 (sourceShared35 (withCoins50 s0 c) store) (enc38 (withCoins50 s0 c) store)
      (fun _ => h (anchor57 s0 store)) 28423216 (guarded33 (withCoins50 s0 c) store) (fun _ => none) u = some r) :
    (fresh (S57 s0 store) (poleTree s0 store emit c) (fun _ => none) u
      (sharedContext (S57 s0 store) h)).output =
      emit (r.evs.map (fun e => (e.ra, e.val)), r.out) := by
  have recorded := pos_recordRoles62 (sourceShared35 (withCoins50 s0 c) store) (enc38 (withCoins50 s0 c) store)
    (fun _ => h (anchor57 s0 store)) 28423216 (guarded33 (withCoins50 s0 c) store) (fun _ => none) u r lane_run
  have coupled := tapeEval_posRun_couple58 (S57 s0 store) (sourceShared35 (withCoins50 s0 c) store)
    (enc57 s0 store) (enc38 (withCoins50 s0 c) store) (sourceAddresses35 (withCoins50 s0 c) store)
    s0.publicInput.pubBytes emit false
    (inj1_58 s0 store c) (inj2_58 s0 store c) (mem1_58 s0 store c) (mem2_58 s0 store c)
    (sharedContext (S57 s0 store) h) (fun _ => h (anchor57 s0 store)) (sig_58 s0 store c h)
    28423216 (recordRoles62 (guarded33 (withCoins50 s0 c) store)) (fun _ => none) (fun _ => none) u
    ⟨(r.evs.map (fun e => (e.ra, e.val)), r.out), r.cache, r.evs⟩
    (by rw [addresses_recordRoles62, erase_honest38]; exact source_cover35 (withCoins50 s0 c) store)
    (fun _ _ => rfl) recorded
  simpa only [poleTree_record, toTree_fresh29] using coupled.1

def phiPole {C D : Type} (s : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) :
    Option (Res38 (AdS38 s store) CallResult21) → Option Bool
  | some r => if CollEv38 (kfn38 s store) r.evs then none else some (emit (r.evs.map (fun e => (e.ra, e.val)), r.out))
  | none => none

def gmPole {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool)
    (pc : (↥(AD57 s0 store) → State) × PC50) (y : Y58 s0 store) : Bool :=
  let s := withCoins50 s0 y.1
  let sigma : ↥(sourceShared35 s store) → State := fun _ => pc.1 (anchor57 s0 store)
  let g := Classical.choose (guarded_total38 s store (fun _ ra => rhoT38 s store y.2 ra) sigma)
  emit (g.evs.map (fun e => (e.ra, e.val)), g.out)

theorem poleTree_kill_eq {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (pc : (↥(AD57 s0 store) → State) × PC50)
    (u : Fin 28423216 → State) :
    kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (poleTree s0 store emit) (pc.1, pc.2, u) ∨
        poleCollision s0 store emit pc.2 (sharedContext (S57 s0 store) pc.1) u)
      (fun u => (fresh (S57 s0 store) (poleTree s0 store emit pc.2) (fun _ => none) u
        (sharedContext (S57 s0 store) pc.1)).output) u =
    phiPole (withCoins50 s0 pc.2) store emit
      (posRun38 (sourceShared35 (withCoins50 s0 pc.2) store) (enc38 (withCoins50 s0 pc.2) store)
        (fun _ => pc.1 (anchor57 s0 store)) 28423216 (guarded33 (withCoins50 s0 pc.2) store) (fun _ => none) u) := by
  obtain ⟨r, hr⟩ := pos_total38 (s := withCoins50 s0 pc.2) (store := store)
    (sigma := fun _ => pc.1 (anchor57 s0 store)) u
  rw [hr]
  have hna := poleTree_noAlias s0 store emit (pc.1, pc.2, u)
  have hc := coll_events38 (sourceShared35 (withCoins50 s0 pc.2) store) (fun _ => pc.1 (anchor57 s0 store))
    (enc38 (withCoins50 s0 pc.2) store) id (cut38 store) (kfn38 (withCoins50 s0 pc.2) store)
    28423216 (guarded33 (withCoins50 s0 pc.2) store) u r hr
  rw [erase_honest38] at hc
  have hbad : sourceBad35 (withCoins50 s0 pc.2) store (cut38 store) u (fun _ => pc.1 (anchor57 s0 store)) ↔
      CollEv38 (kfn38 (withCoins50 s0 pc.2) store) r.evs := by
    unfold sourceBad35
    simp only [enc38] at hc
    exact hc
  have hcp := poleTree_fresh_couple s0 store emit pc.2 pc.1 u r hr
  simp only [kill30, phiPole]
  rw [hcp]
  by_cases hk : CollEv38 (kfn38 (withCoins50 s0 pc.2) store) r.evs
  · have hb : poleCollision s0 store emit pc.2 (sharedContext (S57 s0 store) pc.1) u :=
      (poleTree_collision_old s0 store emit pc.2 (sharedContext (S57 s0 store) pc.1) u).mpr
        (game_collision_lane58 s0 store id pc.2 pc.1 u (hbad.mpr hk))
    simp [hk, hb]
  · have hb : ¬ poleCollision s0 store emit pc.2 (sharedContext (S57 s0 store) pc.1) u :=
      fun hh => hk (hbad.mp (lane_collision_game58 s0 store id pc.2 pc.1 u
        ((poleTree_collision_old s0 store emit pc.2 (sharedContext (S57 s0 store) pc.1) u).mp hh)))
    simp [hk, hb, hna]

theorem poleTree_law {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (emit : Trace62 × CallResult21 → Bool) (pc : (↥(AD57 s0 store) → State) × PC50) :
    SameLaw (uniform : (Fin 28423216 → State) → ℚ)
      (kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (poleTree s0 store emit) (pc.1, pc.2, u) ∨
          poleCollision s0 store emit pc.2 (sharedContext (S57 s0 store) pc.1) u)
        (fun u => (fresh (S57 s0 store) (poleTree s0 store emit pc.2) (fun _ => none) u
          (sharedContext (S57 s0 store) pc.1)).output))
      (v58 s0 store pc)
      (fun y => if badI58 s0 store pc y then none else some (gmPole s0 store emit pc y)) := by
  intro z
  dsimp only
  rw [mass_v58, mass_uniform_average]
  have hsplit := occurrence_split_run38
    (sourceShared35 (withCoins50 s0 pc.2) store)
    (enc38 (withCoins50 s0 pc.2) store)
    (fullEncode33 (guarded33 (withCoins50 s0 pc.2) store))
    (role_split33 (guarded33 (withCoins50 s0 pc.2) store))
    (fun _ => pc.1 (anchor57 s0 store)) 28423216
    (guarded33 (withCoins50 s0 pc.2) store) (fun _ => none)
    (guarded_range33 (withCoins50 s0 pc.2) store).2
    (full_separates33 _ (all_mono33 _ (guarded_range33 (withCoins50 s0 pc.2) store).1 (fun r h => h.2)))
    (fun o => if phiPole (withCoins50 s0 pc.2) store emit o = z then (1 : ℚ) else 0)
  refine Eq.trans ?_ (hsplit.trans ?_)
  · apply congrArg average
    funext u
    have hke := poleTree_kill_eq s0 store emit pc u
    by_cases h : phiPole (withCoins50 s0 pc.2) store emit
        (posRun38 (sourceShared35 (withCoins50 s0 pc.2) store) (enc38 (withCoins50 s0 pc.2) store)
          (fun _ => pc.1 (anchor57 s0 store)) 28423216
          (guarded33 (withCoins50 s0 pc.2) store) (fun _ => none) u) = z
    · rw [if_pos (hke.trans h), if_pos h]
    · rw [if_neg (fun he => h (hke.symm.trans he)), if_neg h]
  · apply congrArg average
    funext t
    have hspec := Classical.choose_spec
      (guarded_total38 (withCoins50 s0 pc.2) store (fun _ ra => rhoT38 (withCoins50 s0 pc.2) store t ra)
        (fun _ => pc.1 (anchor57 s0 store)))
    set g := Classical.choose
      (guarded_total38 (withCoins50 s0 pc.2) store (fun _ ra => rhoT38 (withCoins50 s0 pc.2) store t ra)
        (fun _ => pc.1 (anchor57 s0 store)))
    have hspec' : run38 (sourceShared35 (withCoins50 s0 pc.2) store) (enc38 (withCoins50 s0 pc.2) store)
        (fun _ ra => (role_split33 (guarded33 (withCoins50 s0 pc.2) store)).symm t
          (fullEncode33 (guarded33 (withCoins50 s0 pc.2) store) ra))
        (fun _ => pc.1 (anchor57 s0 store)) 28423216 0
        (guarded33 (withCoins50 s0 pc.2) store) (fun _ => none) = some g := hspec
    rw [hspec']
    simp only [phiPole, badI58, gmPole]
    by_cases hc : CollEv38 (kfn38 (withCoins50 s0 pc.2) store) g.evs
    · have hb : BadT38 (withCoins50 s0 pc.2) store (fun _ => pc.1 (anchor57 s0 store)) t := ⟨g, hspec, hc⟩
      simp only [hc, hb, ite_true]
    · have hnb : ¬ BadT38 (withCoins50 s0 pc.2) store (fun _ => pc.1 (anchor57 s0 store)) t := by
        rintro ⟨g', hg', hc'⟩
        rw [hspec] at hg'
        cases hg'
        exact hc hc'
      simp only [hc, hnb, ite_false]
      try congr

/-! ## 2. Upper Bound on `gmPole` Mass via `pole_mass45_allSlots` -/

theorem gmPole_allSlots_mass_le {F : Type} [Field F] [Fintype F] {C D : Type}
    (s0 : CallInputs21 C D) (store : Store)
    (rep : Q4 ≃ₑ F) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
    (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (pc : (↥(AD57 s0 store) → State) × PC50) :
    mass (v58 s0 store pc)
      (fun y => gmPole s0 store (hasAllSlotsPoleTrace pre index variant rep) pc y = true ∧
        ¬ badI58 s0 store pc y) ≤
      0 + CallLawPivot.K * (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + 0) := by
  let s := withCoins50 s0 pc.2
  let sigma : ↥(sourceShared35 s store) → State := fun _ => pc.1 (anchor57 s0 store)
  have guard' : sourcePublicCheck s.publicInput = true := guard
  have precheck : publicPrecheck21 s = true := by
    simp only [publicPrecheck21, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hvar, guard⟩
  rw [mass_v58, ← mass_uniform_average]
  have hw : ∀ t : Fin CallLawPivot.K → Slice38 s store, 0 ≤ (uniform : (Fin CallLawPivot.K → Slice38 s store) → ℚ) t :=
    fun _ => by unfold uniform; positivity
  by_cases hcov : (Block33.prefixTranscript, sqPrefix40 0) ∈ indexCover33 (guarded33 s store) ∧
      (Block33.prefixTranscript, sqPrefix40 1) ∈ indexCover33 (guarded33 s store)
  · have hsub : ∀ t : Fin CallLawPivot.K → Slice38 s store,
        (gmPole s0 store (hasAllSlotsPoleTrace pre index variant rep) pc ⟨pc.2, t⟩ = true ∧
          ¬ badI58 s0 store pc ⟨pc.2, t⟩) →
        ∃ k : Fin 8, poleTC45AllSlots s store rep pre index variant (t k).1 := by
      intro t ⟨hpole, hnb⟩
      have hspec := Classical.choose_spec (guarded_total38 s store (fun _ ra => rhoT38 s store t ra) sigma)
      set g := Classical.choose (guarded_total38 s store (fun _ ra => rhoT38 s store t ra) sigma)
      have hnc : ¬ CollEv38 (kfn38 s store) g.evs := fun hc => hnb ⟨g, hspec, hc⟩
      let G : Glob38 s store sigma (rhoT38 s store t) := ⟨g, hspec, guard', precheck, c2width pc.2, hnc⟩
      exact (poleTrace_glob38_imp_poleTC45 s store sigma rep pre index variant t G hpole).2.2
    have h1 : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => gmPole s0 store (hasAllSlotsPoleTrace pre index variant rep) pc ⟨pc.2, t⟩ = true ∧
            ¬ badI58 s0 store pc ⟨pc.2, t⟩) ≤
        mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ∃ k : Fin 8, poleTC45AllSlots s store rep pre index variant (t k).1) :=
      mass_mono _ hw hsub
    have h2 : mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => ∃ k : Fin 8, poleTC45AllSlots s store rep pre index variant (t k).1) ≤
        ∑ k : Fin 8, mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => poleTC45AllSlots s store rep pre index variant (t k).1) := by
      unfold mass
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro t _
      by_cases hex : ∃ k : Fin 8, poleTC45AllSlots s store rep pre index variant (t k).1
      · obtain ⟨k0, hk0⟩ := hex
        rw [if_pos ⟨k0, hk0⟩]
        calc uniform t
            = (if poleTC45AllSlots s store rep pre index variant (t k0).1 then uniform t else 0) := by
              rw [if_pos hk0]
          _ ≤ ∑ k : Fin 8, (if poleTC45AllSlots s store rep pre index variant (t k).1 then uniform t else 0) :=
              Finset.single_le_sum
                (f := fun k : Fin 8 => if poleTC45AllSlots s store rep pre index variant (t k).1 then uniform t else 0)
                (fun k _ => by split_ifs <;> [exact hw t; exact le_rfl]) (Finset.mem_univ k0)
      · rw [if_neg hex]
        exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hw t; exact le_rfl]
    have h3 : ∀ k : Fin 8, mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => poleTC45AllSlots s store rep pre index variant (t k).1) ≤
        ((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) := by
      intro k
      rw [mass_coord46 (S := Slice38 s store) k (fun x => poleTC45AllSlots s store rep pre index variant x.1)]
      exact pole_mass45_allSlots s store rep pre index variant hcov.1 hcov.2
    have h4 : ∑ k : Fin 8, mass (uniform : (Fin 8 → Slice38 s store) → ℚ)
          (fun t => poleTC45AllSlots s store rep pre index variant (t k).1) ≤
        ∑ _k : Fin 8, (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ)) :=
      Finset.sum_le_sum fun k _ => h3 k
    have hsum : (∑ _k : Fin 8, (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ))) =
        0 + CallLawPivot.K * (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + 0) := by
      simp [Finset.sum_const, CallLawPivot.K]
    exact (h1.trans h2).trans (h4.trans_eq hsum)
  · have hempty : ∀ t : Fin CallLawPivot.K → Slice38 s store,
        ¬ (gmPole s0 store (hasAllSlotsPoleTrace pre index variant rep) pc ⟨pc.2, t⟩ = true ∧
          ¬ badI58 s0 store pc ⟨pc.2, t⟩) := by
      rintro t ⟨hpole, hnb⟩
      have hspec := Classical.choose_spec (guarded_total38 s store (fun _ ra => rhoT38 s store t ra) sigma)
      set g := Classical.choose (guarded_total38 s store (fun _ ra => rhoT38 s store t ra) sigma)
      have hnc : ¬ CollEv38 (kfn38 s store) g.evs := fun hc => hnb ⟨g, hspec, hc⟩
      let G : Glob38 s store sigma (rhoT38 s store t) := ⟨g, hspec, guard', precheck, c2width pc.2, hnc⟩
      have hc := poleTrace_glob38_imp_poleTC45 s store sigma rep pre index variant t G hpole
      exact hcov ⟨hc.1, hc.2.1⟩
    have hzero : mass (uniform : (Fin CallLawPivot.K → Slice38 s store) → ℚ)
        (fun t => gmPole s0 store (hasAllSlotsPoleTrace pre index variant rep) pc ⟨pc.2, t⟩ = true ∧
          ¬ badI58 s0 store pc ⟨pc.2, t⟩) = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg (hempty t)]
    rw [hzero]
    positivity

/-! ## 3. Union-Carrier Adaptive One-Call All-Slots Pole Bound -/

section UnionPole

attribute [-instance] Subtype.instDecidableEq

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (a : I → AspisData pivot F E)

local instance (priority := 10000) : DecidableEq (AU a) := Classical.decEq _

def poleEmitOf (i : I) : Trace62 × CallResult21 → Bool :=
  hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
    (canonicalRep22 (a i).base (a i).words (a i).tower)

def poleGame (i : I) (c : PC50) : Tree (AU a) State Bool (callSlots a) :=
  Carrier.lift (addressIn a i) id (poleTree (a i).s (a i).store (poleEmitOf a i) c)

def poleCollisionU (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) : Prop :=
  poleCollision (a i).s (a i).store (poleEmitOf a i) c
    (sharedContext (S57 (a i).s (a i).store) (restrictTable a i h)) u

section PoleHelpers

private theorem poleGame_fresh (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) :
    fresh (shared a i) (poleGame a i c) (fun _ => none) u (sharedContext (shared a i) h) =
      Carrier.pushResult (addressIn a i) id
        (fresh (S57 (a i).s (a i).store) (poleTree (a i).s (a i).store (poleEmitOf a i) c)
          (fun _ => none) u (sharedContext (S57 (a i).s (a i).store) (restrictTable a i h))) := by
  have hsh : shared a i = (S57 (a i).s (a i).store).image (addressIn a i) := shared_image a i
  rw [hsh]
  exact Carrier.fresh_lift_table (addressIn a i) (address_injective a i) id
    (S57 (a i).s (a i).store) (poleTree (a i).s (a i).store (poleEmitOf a i) c) u h

private theorem poleGame_alias_local (i : I) (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) :
    PrivacyGame.Chain.Alias (shared a i) (poleGame a i) (h, c, u) ↔
      PrivacyGame.Chain.Alias (S57 (a i).s (a i).store) (poleTree (a i).s (a i).store (poleEmitOf a i))
        (restrictTable a i h, c, u) := by
  simp only [PrivacyGame.Chain.Alias, freshRun, poleGame_fresh, Carrier.pushResult]

private theorem poleGame_preCover (i : I)
    (guard : sourcePublicCheck (a i).s.publicInput = true)
    (width : ∀ (r : Ready) (hs : List Semantic.Q) (k : Nat),
      ((backbone21 (a i).s).encodeC2 r hs k).length = 128)
    (h : AU a → State) (c : PC50) (u : Fin (callSlots a) → State) :
    ∀ b ∈ (freshRun (shared a i) (poleGame a i) (h, c, u)).reads,
      ∃ w ∈ windows56 (a i).s.publicInput.pubBytes.length b.val,
        (∃ j : Fin (callSlots a), u j = w) ∨ (∃ cn : CoinCoord50, c cn = w) := by
  intro b hb
  change b ∈ (fresh (shared a i) (poleGame a i c) (fun _ => none) u
    (sharedContext (shared a i) h)).reads at hb
  rw [poleGame_fresh] at hb
  dsimp only [Carrier.pushResult] at hb
  obtain ⟨y, hy, rfl⟩ := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hb
  rw [address_val]
  exact poleTree_preCover (a i).s (a i).store (poleEmitOf a i) guard width (restrictTable a i h, c, u) y hy

private theorem poleGame_aliasBound (i : I) (h : AU a → State) (c : PC50) :
    mass (uniform : (Fin (callSlots a) → State) → ℚ)
      (fun u => PrivacyGame.Chain.Alias (shared a i) (poleGame a i) (h, c, u)) ≤ (0 : ℚ) / 1 := by
  have hno : ∀ u, ¬ PrivacyGame.Chain.Alias (shared a i) (poleGame a i) (h, c, u) := by
    intro u hA
    exact poleTree_noAlias (a i).s (a i).store (poleEmitOf a i) (restrictTable a i h, c, u)
      ((poleGame_alias_local a i h c u).mp hA)
  have hz : mass (uniform : (Fin (callSlots a) → State) → ℚ)
      (fun u => PrivacyGame.Chain.Alias (shared a i) (poleGame a i) (h, c, u)) = 0 := by
    unfold mass; simp [hno]
  rw [hz]; norm_num

private theorem poleGame_collisionBound (i : I) (h : AU a → State) (c : PC50) :
    mass (uniform : (Fin (callSlots a) → State) → ℚ)
      (poleCollisionU a i h c) ≤ Coll30 :=
  poleTree_collisionBound (a i).s (a i).store (poleEmitOf a i) (restrictTable a i h, c)

private theorem poleGame_law {R : Type} {Q1 : Nat}
    (sel : R → I) (d : TwoPhase (AU a) State Bool R Q1 0)
    (pc : (AU a → State) × PC50) :
    SameLaw (uniform : (Fin (callSlots a) → State) → ℚ)
      (kill30 (fun u => AliasA (shared a) sel (poleGame a) d (pc.1, pc.2, u) ∨
          poleCollisionU a (stmtOf sel d pc.1) pc.1 pc.2 u)
        (fun u => (fresh (shared a (stmtOf sel d pc.1)) (poleGame a (stmtOf sel d pc.1) pc.2)
          (fun _ => none) u (sharedContext (shared a (stmtOf sel d pc.1)) pc.1)).output))
      (v58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
        (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2))
      (fun y => if badI58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
          (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y then none
        else some (gmPole (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
          (poleEmitOf a (stmtOf sel d pc.1))
          (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y)) := by
  set i := stmtOf sel d pc.1
  have core := poleTree_law (a i).s (a i).store (poleEmitOf a i) (restrictTable a i pc.1, pc.2)
  have hkill : ∀ u,
      kill30 (fun u => AliasA (shared a) sel (poleGame a) d (pc.1, pc.2, u) ∨
          poleCollisionU a i pc.1 pc.2 u)
        (fun u => (fresh (shared a i) (poleGame a i pc.2) (fun _ => none) u
          (sharedContext (shared a i) pc.1)).output) u =
      kill30 (fun u => PrivacyGame.Chain.Alias (S57 (a i).s (a i).store)
          (poleTree (a i).s (a i).store (poleEmitOf a i)) (restrictTable a i pc.1, pc.2, u) ∨
          poleCollision (a i).s (a i).store (poleEmitOf a i) pc.2
            (sharedContext (S57 (a i).s (a i).store) (restrictTable a i pc.1)) u)
        (fun u => (fresh (S57 (a i).s (a i).store) (poleTree (a i).s (a i).store (poleEmitOf a i) pc.2)
          (fun _ => none) u (sharedContext (S57 (a i).s (a i).store) (restrictTable a i pc.1))).output) u := by
    intro u
    simp only [kill30, AliasA, poleGame_alias_local, poleCollisionU, poleGame_fresh,
      Carrier.pushResult, id_eq]
    split_ifs <;> rfl
  intro z
  convert core z using 1
  · apply mass_event_congr62
    intro u
    exact Iff.of_eq (congrArg (· = z) (hkill u))
  · exact mass_fintype_congr62 _ _ _ _

private theorem poleGame_hitBound {R : Type} {Q1 : Nat}
    (sel : R → I) (d : TwoPhase (AU a) State Bool R Q1 0)
    (hafter : ∀ o r, d.after o r = .done o) (mu : PC50 → ℚ) :
    mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
      (fun x => Dc67 x.2.1 ∧ HitA (shared a) sel (poleGame a) (fun _ _ _ => none) d x ∧
        ¬ poleCollisionU a (stmtOf sel d x.1) x.1 x.2.1 x.2.2) ≤
      ManyHit.hitCharge 0 190 CallLawPivot.K := by
  have hno : ∀ x : Space (AU a) State PC50 (callSlots a),
      ¬ HitA (shared a) sel (poleGame a) (fun _ _ _ => none) d x := by
    intro x
    unfold HitA PrivacyGame.Chain.Hit
    simp only [hafter, touchedTree]
    exact not_false
  have hz : mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
      (fun x => Dc67 x.2.1 ∧ HitA (shared a) sel (poleGame a) (fun _ _ _ => none) d x ∧
        ¬ poleCollisionU a (stmtOf sel d x.1) x.1 x.2.1 x.2.2) = 0 := by
    unfold mass
    simp [hno]
  rw [hz]
  unfold ManyHit.hitCharge
  positivity

private theorem poleGame_g4 {R : Type} {Q1 : Nat}
    (sel : R → I) (d : TwoPhase (AU a) State Bool R Q1 0)
    (hafter : ∀ o r, d.after o r = .done o) (h : AU a → State) (o : Bool) :
    G4A (fun _ _ _ => none) sel d (h, o) = o := by
  unfold G4A G4
  simp only [hafter, real]

private theorem poleGame_approx {R : Type} {Q1 : Nat}
    (sel : R → I) (d : TwoPhase (AU a) State Bool R Q1 0)
    (hafter : ∀ o r, d.after o r = .done o)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) 0)
    (pc : (AU a → State) × PC50) :
    let i := stmtOf sel d pc.1
    let w := v58 (a i).s (a i).store (restrictTable a i pc.1, pc.2)
    let g := gmPole (a i).s (a i).store (poleEmitOf a i) (restrictTable a i pc.1, pc.2)
    let b := badI58 (a i).s (a i).store (restrictTable a i pc.1, pc.2)
    mass w (fun y => G4A (fun _ _ _ => none) sel d (pc.1, g y) = true ∧ ¬ b y) ≤
      0 + CallLawPivot.K * (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + 0) ∧
    (0 : ℚ) ≤ mass w (fun y => G4A (fun _ _ _ => none) sel d (pc.1, g y) = true ∧ ¬ b y) +
      mass w b + CallLawPivot.K * (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + 0) := by
  dsimp only
  constructor
  · have hcongr : mass (v58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
        (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2))
        (fun y => G4A (fun _ _ _ => none) sel d (pc.1,
          gmPole (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
            (poleEmitOf a (stmtOf sel d pc.1)) (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y) = true ∧
          ¬ badI58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
            (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y) =
      mass (v58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
        (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2))
        (fun y => gmPole (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
            (poleEmitOf a (stmtOf sel d pc.1)) (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y = true ∧
          ¬ badI58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
            (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y) := by
      apply mass_event_congr62
      intro y
      rw [poleGame_g4 a sel d hafter]
    rw [hcongr]
    exact (mass_fintype_congr62 _ _ _ _).trans_le
      (gmPole_allSlots_mass_le (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
        (canonicalRep22 (a (stmtOf sel d pc.1)).base (a (stmtOf sel d pc.1)).words (a (stmtOf sel d pc.1)).tower)
        (a (stmtOf sel d pc.1)).pre (a (stmtOf sel d pc.1)).index (a (stmtOf sel d pc.1)).variant
        (hyp pc.1).guard_added (hyp pc.1).hvar (hyp pc.1).c2width
        (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2))
  · have h1 : 0 ≤ mass (v58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
        (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2))
        (fun y => G4A (fun _ _ _ => none) sel d (pc.1,
          gmPole (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
            (poleEmitOf a (stmtOf sel d pc.1)) (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y) = true ∧
          ¬ badI58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
            (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y) := by
      unfold mass
      exact Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact v58_nonneg _ _ _ y
        · exact le_rfl
    have h2 : 0 ≤ mass (v58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
        (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2))
        (fun y => badI58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
          (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y) := by
      unfold mass
      exact Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact v58_nonneg _ _ _ y
        · exact le_rfl
    have h3 : 0 ≤ (CallLawPivot.K : ℚ) * (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + 0) := by
      positivity
    linarith

end PoleHelpers

section Conditioned

set_option allowUnsafeReducibility true in
attribute [local irreducible] Finset.sum mass weightK51 Fintype.card Finset.univ
attribute [local irreducible] poleTree poleGame poleCollision poleCollisionU gmPole

theorem poleGame_conditioned {R : Type} {Q1 : Nat}
    (sel : R → I) (d : TwoPhase (AU a) State Bool R Q1 0)
    (hafter : ∀ o r, d.after o r = .done o)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) 0)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    |mass (weightK51 (A := AU a) (B := State) (N := callSlots a) (condLaw55 mu Dc67))
        (fun x => G0A sel (poleGame a) d x = true) -
      ∑ pc : (AU a → State) × PC50, (uniform pc.1 * condLaw55 mu Dc67 pc.2) * (0 : ℚ)| ≤
      (Q1 : ℚ) / 2^186 + (((0 : Nat) : ℚ) + 1256) / 2^159 + 1 / 2^108 + 1 / 2^200 + 8 * 0 := by
  let NK := (Finset.univ : Finset CoinCoord50).filter (fun cn => ¬ nonceKey63 cn)
  let NR := (Finset.univ : Finset CoinCoord50).filter nonceKey63
  have hNK : ∀ cn ∈ NK, ¬ nonceKey63 cn := fun cn hc => (Finset.mem_filter.mp hc).2
  have hNR : ∀ cn ∈ NR, nonceKey63 cn := fun cn hc => (Finset.mem_filter.mp hc).2
  have hall : ∀ cn : CoinCoord50, cn ∈ NK ∨ cn ∈ NR := by
    intro cn
    by_cases hk : nonceKey63 cn
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hpre : ∀ x : Space (AU a) State PC50 (callSlots a),
      ∀ b ∈ (freshRun (shared a (stmtOf sel d x.1)) (poleGame a (stmtOf sel d x.1)) x).reads,
      ∃ w ∈ windows56 (a (stmtOf sel d x.1)).s.publicInput.pubBytes.length b.val,
        (∃ j : Fin (callSlots a), x.2.2 j = w) ∨ (∃ cn ∈ NK, x.2.1 cn = w) ∨
          (∃ cn ∈ NR, x.2.1 cn = w) := by
    intro x b hb
    obtain ⟨w, hw, hc⟩ := poleGame_preCover a (stmtOf sel d x.1)
      (hyp x.1).guard_added (hyp x.1).c2width_added x.1 x.2.1 x.2.2 b hb
    refine ⟨w, hw, ?_⟩
    rcases hc with hj | ⟨cn, hcn⟩
    · exact Or.inl hj
    · rcases hall cn with hn | hr
      · exact Or.inr (Or.inl ⟨cn, hn, hcn⟩)
      · exact Or.inr (Or.inr ⟨cn, hr, hcn⟩)
  have hhit := poleGame_hitBound a sel d hafter mu
  have hkey := AdaptiveWeighted.privacy_final_good_distinct65A
    (Y := fun pc => Y58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store)
    (shared a) (poleGame a) (fun _ _ _ => False) (fun _ _ _ => none) (fun _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ hd => nomatch hd)
    sel d (_root_.Equiv.refl PC50) nonceKey63 mu 190
    (keysEntropy_of_product55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu walletKeys)
    Dc67 delta190_63 delta190_pos63 (nonce_mass19069 mu nu walletKeys) NK NR hNK hNR
    Subtype.val (fun i => (a i).s.publicInput.pubBytes.length) hpre
    (fun pc => v58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
      (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2))
    (fun pc y => v58_nonneg (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store _ y)
    (fun pc y => gmPole (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
      (poleEmitOf a (stmtOf sel d pc.1)) (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y)
    (fun pc y => badI58 (a (stmtOf sel d pc.1)).s (a (stmtOf sel d pc.1)).store
      (restrictTable a (stmtOf sel d pc.1) pc.1, pc.2) y)
    (fun pc u => poleCollisionU a (stmtOf sel d pc.1) pc.1 pc.2 u)
    (fun _ _ _ => True.intro)
    (fun pc => poleGame_law a sel d pc)
    0 1 (((4096 * fibre45 : ℕ) : ℚ) / (256^32 : ℕ) + 0)
    (fun _ => 0) (ManyHit.hitCharge 0 190 CallLawPivot.K)
    (fun pc => poleGame_aliasBound a (stmtOf sel d pc.1) pc.1 pc.2)
    (fun pc => poleGame_collisionBound a (stmtOf sel d pc.1) pc.1 pc.2)
    hhit
    (fun pc => (poleGame_approx a sel d hafter hyp pc).1)
    (fun pc => (poleGame_approx a sel d hafter hyp pc).2)
  have counts := nonce_partition_counts69 NK NR hNK hNR
  exact hkey.trans (AdaptiveWallet.conditioned_numeric Q1 0 NK.card NR.card 0 counts.1 counts.2)

end Conditioned

/-- Adaptive single-call probability bound for `hasAllSlotsPoleTrace` over `(AU a → State) × PC50`
under `uniform × mu` for any prefix-only `TwoPhase` observer `d` (`Q2 = 0`, `d.after = fun o _ => .done o`). -/
theorem oneCall_allSlots_pole_mass {R : Type} {Q1 : Nat}
    (sel : R → I) (d : TwoPhase (AU a) State Bool R Q1 0)
    (hafter : ∀ o r, d.after o r = .done o)
    (hyp : ∀ h : AU a → State, StatementHypotheses (a (stmtOf sel d h)) 0)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu) :
    mass (fun hc : (AU a → State) × PC50 => uniform hc.1 * mu hc.2)
      (fun hc =>
        let i := stmtOf sel d hc.1
        let s := withCoins50 (a i).s hc.2
        let H : Hash := fun b => hc.1 (addressIn a i (enc57 (a i).s (a i).store b))
        hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
          (canonicalRep22 (a i).base (a i).words (a i).tower)
          (eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true) ≤
      (Q1 : ℚ) / 2^186 + 1256 / 2^159 + 1 / 2^108 + 1 / 2^200 + 56 / 2^190 := by
  have hcond := poleGame_conditioned a sel d hafter hyp mu nu walletKeys
  have huncond := AdaptiveWallet.numeric_charged (A := AU a) (n := callSlots a)
    (fun x => G0A sel (poleGame a) d x = true) (fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) Q1 0 0 le_rfl mu nu walletKeys hcond
  have hg0_eq : ∀ x : Space (AU a) State PC50 (callSlots a),
      G0A sel (poleGame a) d x =
        hasAllSlotsPoleTrace (a (stmtOf sel d x.1)).pre (a (stmtOf sel d x.1)).index
          (a (stmtOf sel d x.1)).variant
          (canonicalRep22 (a (stmtOf sel d x.1)).base (a (stmtOf sel d x.1)).words
            (a (stmtOf sel d x.1)).tower)
          (eval (nativeLabelHash36s (fun b => x.1 (addressIn a (stmtOf sel d x.1)
              (enc57 (a (stmtOf sel d x.1)).s (a (stmtOf sel d x.1)).store b))))
            (guarded33 (withCoins50 (a (stmtOf sel d x.1)).s x.2.1) (a (stmtOf sel d x.1)).store)) := by
    intro x
    unfold G0A
    rw [hafter]
    simp only [real, poleGame]
    rw [Carrier.real_lift]
    exact poleTree_real (a (stmtOf sel d x.1)).s (a (stmtOf sel d x.1)).store
      (poleEmitOf a (stmtOf sel d x.1)) x.2.1 (restrictTable a (stmtOf sel d x.1) x.1)
  have hmass_eq :
      mass (fun hc : (AU a → State) × PC50 => uniform hc.1 * mu hc.2)
        (fun hc =>
          let i := stmtOf sel d hc.1
          let s := withCoins50 (a i).s hc.2
          let H : Hash := fun b => hc.1 (addressIn a i (enc57 (a i).s (a i).store b))
          hasAllSlotsPoleTrace (a i).pre (a i).index (a i).variant
            (canonicalRep22 (a i).base (a i).words (a i).tower)
            (eval (nativeLabelHash36s H) (guarded33 s (a i).store)) = true) =
      mass (weightK51 (A := AU a) (B := State) (N := callSlots a) mu)
        (fun x => G0A sel (poleGame a) d x = true) := by
    rw [mass_spaceK55 mu (fun x => G0A sel (poleGame a) d x = true)]
    unfold mass
    apply Finset.sum_congr rfl
    rintro ⟨h, c⟩ _
    dsimp only
    simp only [hg0_eq]
    split_ifs
    · have hunif : (∑ x : Fin (callSlots a) → State, (uniform : (Fin (callSlots a) → State) → ℚ) x) = 1 := by
        unfold uniform
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel]
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hunif, mul_one]
    · simp only [Finset.sum_const_zero, mul_zero]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero] at huncond
  have hle := (le_abs_self _).trans huncond
  rw [← hmass_eq] at hle
  linarith

end UnionPole

#print axioms poleTree_law
#print axioms gmPole_allSlots_mass_le
#print axioms oneCall_allSlots_pole_mass

end ManySpend.Quick.AllSlots
