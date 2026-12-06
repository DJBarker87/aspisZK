import V1OpeningMaterial
import V1OpeningRoles
import V1OpeningPath

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

def ArithmeticReached {C D : Type} (s : CallInputs21 C D) (store : Store) : Prop :=
  let d := attemptData7 (backbone21 s).data 0 store
  ∃ H : Hash,
    let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
    (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)).2.cut = .success

theorem complete_arithmetic_coverage {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (reached : ArithmeticReached s store) :
    ∀ i, i < 36 → (.arithmetic,i) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨H,success⟩ := reached
  apply arithmetic_roles_of_length s store H hpre 36
  dsimp only
  let d := attemptData7 (backbone21 s).data 0 store
  let pad := paddingAt14m H (backbone21 s) (padding21 s) d
  have count := (afterPrefix4_count (backbone21 s).arith4 d s.publicInput H s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history s.helper pad
      (backbone21 s).encodeC2 (backbone21 s).maskSum))).1
  dsimp only at success
  rw [honestCode4_eval] at success
  rw [count,addedSlots4,success]

theorem complete_opening_coverage {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (entry : EntersMaterial44 s store)
    (reached : ArithmeticReached s store)
    (weights : ∀ m k, ∃ w, (backbone21 s).arith5.weights m k = some w)
    (evaluation : ∀ v, ∃ word, (backbone21 s).arith5.evaluate v = some word) :
    ∀ i, i < B40+32 → (.opening,i) ∈ indexCover33 (guarded33 s store) := by
  obtain ⟨H,success⟩ := reached
  let d := attemptData7 (backbone21 s).data 0 store
  let fixed := {backbone21 s with padding := paddingAt14m H (backbone21 s) (padding21 s) d}
  obtain ⟨sec,hsec,_⟩ := env_none44 _ _ _ entry
  obtain ⟨⟨m,ctx,seed,state⟩,hm⟩ := arithmetic_success_opening_material H fixed d sec hsec success
  have variant : d.variant = 2 := by
    have hv := hpre
    simp only [publicPrecheck21,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact hv.1
  apply opening_roles_of_path s store H hpre (B40+32)
  change ∃ out, PPath (afterPrefix6 fixed.arith5 d fixed.publicInput fixed.helper fixed.padding
    fixed.encodeC2 fixed.maskSum (eval H (honestCode4 (fun _ : Unit => d) () fixed.publicInput
      fixed.history fixed.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4))) (B40+32) out
  rw [afterPrefix6,hm,variant]
  obtain ⟨result,path,_⟩ := opening_success_path fixed.arith5 m fixed.publicInput state
    (nonceId d.coins.1) ctx seed weights evaluation
  let prior := (eval H (honestCode4 (fun _ : Unit => d) () fixed.publicInput fixed.history
    fixed.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)).2
  refine ⟨⟨prior,some result⟩,?_⟩
  simpa only [Nat.add_zero,prior] using PPath_bind44
    (f := fun o => .done (⟨prior,some o⟩ : Result6)) path (PPath.done (⟨prior,some result⟩ : Result6))

#print axioms complete_arithmetic_coverage
#print axioms complete_opening_coverage
end V1Close
