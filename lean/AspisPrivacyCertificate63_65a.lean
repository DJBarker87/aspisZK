import AspisPrivacyCertificate55dP
import AspisPrivacyCertificate56aP
import AspisPrivacyCertificate62t22
import AspisPrivacyCertificate62t25
import AspisPrivacyCertificate62t4
import AspisPrivacyCertificate62v5
import AspisPrivacyCertificate62v6
import AspisPrivacyCertificate62w22
import AspisPrivacyCertificate62w23
import AspisPrivacyCertificate62x1
import AspisPrivacyCertificate63_64b
import AspisPrivacyCertificate63_64c
import AspisPrivacyCertificate63_64e
import AspisPrivacyCertificate63_64g
import AspisPrivacyCertificate63_64l
import AspisPrivacyCertificate63_64q
import AspisPrivacyCertificate63_64r
import AspisPrivacyCertificate63_64s9
import AspisPrivacyCertificate63_64v1
import AspisPrivacyCertificate63_64w13
import AspisPrivacyCertificate63_64x
import AspisPrivacyCertificate63_64x3
import AspisPrivacyCertificate63_64y3
import AspisPrivacyCertificate63f
import AspisPrivacyCertificate63g21
import AspisPrivacyCertificate63i
import AspisPrivacyCertificate63i1
import AspisPrivacyCertificate63l
import AspisPrivacyCertificate63p
import AspisPrivacyCertificate63q
import AspisPrivacyCertificate63s
import AspisPrivacyCertificate63t2
import AspisPrivacyCertificate63t6e
import AspisPrivacyCertificate63t6f
import AspisPrivacyCertificate63t9
import ComposeFactor38P
import ComposeReplayXc
import ComposeStop45P

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.ComposeCollision30P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP PTOP.AspisPrivacyCertificate55gP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate58bP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Exactly the already charged AnswerCollision30, on the common joint tape. -/
def ChargedCollision65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Prop :=
  collision62 s0 store publish0 (jointCoins62 u) (sharedContext (S57 s0 store) x)
    (fun t => u (.inl t))

/-- The unconditioned version takes Dc = fun _ => True. -/
def Good65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) : Prop :=
  ¬ChargedCollision65 s0 store publish0 x u ∧ Dc (jointCoins62 u)

def NonceDistinct65 (c : PC50) : Prop :=
  ∀ i j : Fin 8, i ≠ j → c (i,.nonce) ≠ c (j,.nonce)

def SelectedCoverGood65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57) : Prop :=
  ∀ x u, Good65 s0 store publish0 Dc x u → ∀ i, ¬(i = s0.publicInput.pubBytes) →
    AspisRR.Round139.freshCache (fun b => b = s0.publicInput.pubBytes)
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 i ≠ none →
    (match (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
      | none => True | some pi => ∀ e ∈ outputReads62 pi, e.1 ≠ i) →
    ∃ j ∈ actual x u, u j ∈ windows57 s0.publicInput.pubBytes.length j i

/-- Stability is global for the extension; attachment to the actual inventory
is required only on G. Full product cells are retained for the counting lemma. -/
def StableGood65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57) : Prop :=
  (∀ x l, AspisRR.Round150.StableSelection.Stable (ext x l)) ∧
  ∀ x u, Good65 s0 store publish0 Dc x u → ext x (classMap62 s0 store x u) u = actual x u

/-- Both compared runs are good; consumption is required on the good run. -/
def AddressOnlyGood65 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (Dc : PC50 → Prop)
    (coins : (↥(AD57 s0 store) → State) → (J57 → State) → Set CoinCoord50)
    (slots : (↥(AD57 s0 store) → State) → (J57 → State) → Set Nat) : Prop :=
  (∀ x u v, Good65 s0 store publish0 Dc x u → Good65 s0 store publish0 Dc x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    AspisRR.Round141.SameRest (coins x u) (slots x u)
      (jointCoins62 u) (jointCoins62 v) (tapeOf58 u) (tapeOf58 v) →
    let r := sim62 s0 store publish0 (sharedHash62 s0 store x) u
    let s := sim62 s0 store publish0 (sharedHash62 s0 store x) v
    r.2 = s.2 ∧
      AspisRR.Round150.pathShape (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
        (tapeOf58 u) (hitCode62 s0 store publish0 (jointCoins62 u)) =
      AspisRR.Round150.pathShape (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
        (tapeOf58 v) (hitCode62 s0 store publish0 (jointCoins62 v)) ∧
    r.1.map (fun a => decide (a.1 = s0.publicInput.pubBytes)) =
      s.1.map (fun a => decide (a.1 = s0.publicInput.pubBytes)) ∧
    (∀ j, j ∉ slots x u → r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd)) ∧
  (∀ x u, Good65 s0 store publish0 Dc x u → ∀ j, j ∈ slots x u →
    ((AspisRR.Round147.trace (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x)
      (tapeOf58 u) (hitCode62 s0 store publish0 (jointCoins62 u)) (fun _ => none) 0)[j]?).map Prod.snd = some true)

theorem consumedInventory_outside_Dc65 :
    ¬NonceDistinct65 (jointCoins62 (fun _ => witnessState64)) := by
  intro h
  exact h 0 1 (by decide) rfl

/-- Pure evaluation fact used to read the two equal seed answers. -/
theorem eval_value65 {O : Type} (H : Hash) (p : Program Bytes State O) :
    ∀ av ∈ (eval H p).1, H av.1 = av.2 := by
  induction p with
  | done o => simp [eval]
  | ask a k ih =>
    intro av member_added
    simp only [eval,List.mem_cons] at member_added
    rcases member_added with rfl | tail_added
    · rfl
    · exact ih _ _ tail_added

/-- The existing two-seed witness is in the existing charged event.
ADDED inputs are its original admission and availability conditions. -/
theorem collisionTape_charged65 {C D Pi : Type} (s0 : CallInputs21 C D)
    (publish0 : Publication → Pi)
    (precheck_added : publicPrecheck21 s0 = true)
    (available0_added : (s0.data 0).available 0 = true)
    (available1_added : (s0.data 1).available 0 = true) :
    ChargedCollision65 s0 [] publish0 (fun _ => word36s 7) collisionTape64 := by
  let s := withCoins50 s0 (jointCoins62 collisionTape64)
  let sg : ↥(sourceShared35 s []) → State := fun _ => word36s 7
  let H := sourceHash35 s [] (cut38 []) (fun t => collisionTape64 (.inl t)) sg
  have guard : sourcePublicCheck s.publicInput = true := (Bool.and_eq_true_iff.mp precheck_added).2
  have joined := source_eval_fits64 s0 [] (fun _ => word36s 7) collisionTape64
    (collisionHash64 s0.publicInput) (collision_native_fits64 s0 precheck_added available0_added available1_added)
  have log : (eval H (honestCallGuarded21 s [])).1 = collisionLog64 s0.publicInput s0.variant := by
    rw [joined]
    exact native_collision_explicit_log64 s0 precheck_added available0_added available1_added
  have member (i : Fin 7) (hi : i = 2 ∨ i = 6) :
      ((collisionFrame64 s0.publicInput s0.variant i).address,word36s 5) ∈
        (eval H (honestCallGuarded21 s [])).1 := by
    rw [log]
    rcases hi with rfl | rfl <;> simp [collisionLog64]
  have domain (i : Fin 7) (hi : i = 2 ∨ i = 6) :
      (collisionFrame64 s0.publicInput s0.variant i).address ∈ sourceWhole35 s [] (cut38 [])
        (fun t => collisionTape64 (.inl t)) sg := by
    apply source_read_whole35 s [] (cut38 []) _ sg _ (word36s 5) (member i hi) .maskSeed .seed
    · rcases hi with rfl | rfl <;> exact collisionFrame_shape64 _ _ guard _
    · rfl
  have bad : sourceBad35 s [] (cut38 []) (fun t => collisionTape64 (.inl t)) sg := by
    apply source_operand_collision35 s [] (cut38 []) _ sg guard _ _
      (domain 2 (Or.inl rfl)) (domain 6 (Or.inr rfl))
    · exact fun eq => (by decide : (2 : Fin 7) ≠ 6) (collisionFrame_injective64 _ _ guard eq)
    · exact (eval_value65 H _ _ (member 2 (Or.inl rfl))).trans
        (eval_value65 H _ _ (member 6 (Or.inr rfl))).symm
  exact (collision_extended_old62 s0 [] publish0 (jointCoins62 collisionTape64)
    (sharedContext (S57 s0 []) (fun _ => word36s 7)) _).mpr
    (game_collision_lane58 s0 [] id (jointCoins62 collisionTape64) (fun _ => word36s 7) _ bad)

#print axioms consumedInventory_outside_Dc65
#print axioms collisionTape_charged65
end PTOP.AspisPrivacyCertificate62
