import AspisPrivacyCertificate62h
import AspisPrivacyCertificate62r0
import AspisPrivacyCertificate62p4

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeMemo29P PTOP.ComposeWidths35P
open PTOP.ComposeCollision30P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate58bP PTOP.AspisPrivacyCertificate58cP
open PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33

section Collision
variable {C0 D0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)

theorem game_kill_eq62 {Pi0 : Type} (publish0 : PVSim.Causal.Publication → Pi0) (pc : (↥(AD57 s0 store) → State) × PC50)
    (u : Fin 28427056 → State) :
    kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0)
        (pc.1, pc.2, u) ∨
      AnswerCollision30 (S57 s0 store) (gameTree62 s0 store publish0 pc.2)
        (sharedContext (S57 s0 store) pc.1)
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree62 s0 store publish0 pc.2) (sharedContext (S57 s0 store) pc.1)) u)
      (fun u => (fresh (S57 s0 store) (gameTree62 s0 store publish0 pc.2) (fun _ => none) u
        (sharedContext (S57 s0 store) pc.1)).output) u =
    PhiExtended62 (withCoins50 s0 pc.2) store publish0
      (posRun38 (sourceShared35 (withCoins50 s0 pc.2) store) (enc38 (withCoins50 s0 pc.2) store)
        (fun _ => pc.1 (anchor57 s0 store)) 28427056 (guarded33 (withCoins50 s0 pc.2) store) (fun _ => none) u) := by
  obtain ⟨r, hr⟩ := pos_total38 (s := withCoins50 s0 pc.2) (store := store)
    (sigma := fun _ => pc.1 (anchor57 s0 store)) u
  rw [hr]
  have hna : ¬ PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0) (pc.1, pc.2, u) :=
    off_Alias29 (O := Observation31 (Pi0 × List (Bytes × State)))
      (Z := Observation31 (Pi0 × List (Bytes × State))) (S57 s0 store) (enc57 s0 store) id (.inr none) 28427056
      (fun c => erase33 (extendedCode62 (withCoins50 s0 c) store publish0)) (pc.1, pc.2, u)
  have hc := coll_events38 (sourceShared35 (withCoins50 s0 pc.2) store) (fun _ => pc.1 (anchor57 s0 store))
    (enc38 (withCoins50 s0 pc.2) store) id (cut38 store) (kfn38 (withCoins50 s0 pc.2) store)
    28427056 (guarded33 (withCoins50 s0 pc.2) store) u r hr
  rw [erase_honest38] at hc
  have hbad : sourceBad35 (withCoins50 s0 pc.2) store (cut38 store) u (fun _ => pc.1 (anchor57 s0 store)) ↔
      CollEv38 (kfn38 (withCoins50 s0 pc.2) store) r.evs := by
    unfold sourceBad35
    simp only [enc38] at hc
    exact hc
  have hcp := fresh_extended_couple62 s0 store publish0 pc.2 pc.1 u r hr
  simp only [kill30, PhiExtended62]
  rw [hcp.1]
  by_cases hk : CollEv38 (kfn38 (withCoins50 s0 pc.2) store) r.evs
  · have hb : AnswerCollision30 (S57 s0 store) (gameTree62 s0 store publish0 pc.2)
        (sharedContext (S57 s0 store) pc.1)
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree62 s0 store publish0 pc.2) (sharedContext (S57 s0 store) pc.1)) u :=
      (collision_extended_old62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u).mpr
        (game_collision_lane58 s0 store id pc.2 pc.1 u (hbad.mpr hk))
    simp [hk, hb]
  · have hb : ¬ AnswerCollision30 (S57 s0 store) (gameTree62 s0 store publish0 pc.2)
        (sharedContext (S57 s0 store) pc.1)
        (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
          (gameTree62 s0 store publish0 pc.2) (sharedContext (S57 s0 store) pc.1)) u :=
      fun hh => hk (hbad.mp (lane_collision_game58 s0 store id pc.2 pc.1 u
        ((collision_extended_old62 s0 store publish0 pc.2 (sharedContext (S57 s0 store) pc.1) u).mp hh)))
    simp [hk, hb, hna]

end Collision
section Law
variable {C0 D0 Pi0 : Type} (s0 : CallInputs21 C0 D0) (store : Store)
  (publish0 : Publication → Pi0)
attribute [local irreducible] average role_split33

theorem law62 (guard : sourcePublicCheck s0.publicInput = true) (hvar : s0.variant = 2)
    (c2width : ∀ (pc : PC50) (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (withCoins50 s0 pc)).encodeC2 r hs i).length = 128)
    (pc : (↥(AD57 s0 store) → State) × PC50) :
    SameLaw (uniform : (Fin 28427056 → State) → ℚ)
      (kill30 (fun u => PrivacyGame.Chain.Alias (S57 s0 store) (gameTree62 s0 store publish0)
          (pc.1, pc.2, u) ∨
        AnswerCollision30 (S57 s0 store) (gameTree62 s0 store publish0 pc.2)
          (sharedContext (S57 s0 store) pc.1)
          (wholeClassifier35 s0.publicInput.pubBytes.length Subtype.val (S57 s0 store)
            (gameTree62 s0 store publish0 pc.2) (sharedContext (S57 s0 store) pc.1)) u)
        (fun u => (fresh (S57 s0 store) (gameTree62 s0 store publish0 pc.2) (fun _ => none) u
          (sharedContext (S57 s0 store) pc.1)).output))
      (v58 s0 store pc)
      (fun y => if badI58 s0 store pc y then none else some (gm62 s0 store publish0 pc y)) := by
  intro z
  have guard' : sourcePublicCheck (withCoins50 s0 pc.2).publicInput = true := guard
  have precheck : publicPrecheck21 (withCoins50 s0 pc.2) = true := by
    simp only [publicPrecheck21, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hvar, guard⟩
  rw [mass_v58, mass_uniform_average]
  have hf := factor_core_extended62 (withCoins50 s0 pc.2) store (fun _ => pc.1 (anchor57 s0 store)) publish0 guard' precheck
    (c2width pc.2) z
  refine Eq.trans ?_ (hf.trans ?_)
  · congr 1
    funext u
    simp only [game_kill_eq62 s0 store publish0 pc u]
    try congr
  · apply congrArg average
    funext t
    simp only [badI58, gm62]
    try congr

end Law
#print axioms game_kill_eq62
#print axioms law62
end PTOP.AspisPrivacyCertificate62
