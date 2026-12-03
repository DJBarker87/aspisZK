import CoverCircleState
import CoverStatementTranscript
import V1OpeningMaterial
import V1OpeningRoles
import CausalSlots4

/-! Lift byte-address membership after a consistent arithmetic prefix to the
native all-coins carrier. Counts stay symbolic until the existing cap lemma. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] readSet ComposeP.addresses guarded33 treeCode preludeCode semanticCode

/-- First ask, with its continuation kept abstract during elaboration. -/
theorem byte_head_mem {O : Type} (n : Nat) (q : Bytes) (k : State → Program Bytes State O) :
    q ∈ ComposeP.addresses (n+1) (.ask q k) := by
  have h := readSet_head n ((0,.statement,0),q) (fun v => mark33 0 .statement (k v) 0)
  simpa only [readSet,erase33,erase_mark33] using h

/-- Byte analogue of opening_roles_of_path; no completed opening is needed. -/
theorem after_arithmetic_subset {C D : Type} (s : CallInputs21 C D) (store : Store)
    (H : Hash) (hpre : publicPrecheck21 s = true) (n : Nat) :
    let d := attemptData7 (backbone21 s).data 0 store
    let pad := paddingAt14m H (backbone21 s) (padding21 s) d
    let p4 := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum (backbone21 s).arith4)
    ComposeP.addresses n (afterPrefix6 (backbone21 s).arith5 d s.publicInput
      s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p4) ⊆
      readSet (p4.1.length+n) (guarded33 s store) := by
  intro d pad actual qbytes mem
  let r := eval H (preludeProgram14m d s.publicInput)
  let prefProg := afterPrelude314m d s.publicInput s.history s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum r
  let q := eval H prefProg
  let p3 := (r.1 ++ q.1,q.2)
  have p3_eq : p3 = eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum) := by
    change p3 = eval H (bind (record (preludeProgram14m d s.publicInput))
      (afterPrelude314m d s.publicInput s.history s.helper pad
        (backbone21 s).encodeC2 (backbone21 s).maskSum))
    simp only [eval_bind,record_eval]
    rfl
  let suffix := afterPrefix4 (backbone21 s).arith4 d s.publicInput s.helper pad
    (backbone21 s).encodeC2 (backbone21 s).maskSum p3
  let q4 := eval H suffix
  let p4 := (p3.1 ++ q4.1,q4.2)
  have p4_eq : p4 = actual := by
    dsimp only [actual]
    rw [honestCode4_eval,←p3_eq]
  rw [← p4_eq] at mem ⊢
  have hp := recorded_erasure_path H
    (prelude33 0 ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)
  rw [erase_prelude33] at hp
  have hq := recorded_erasure_path H (mark33 0 .prefixTranscript prefProg 0)
  rw [erase_mark33] at hq
  have h4 := recorded_erasure_path H (mark33 0 .arithmetic suffix 0)
  rw [erase_mark33] at h4
  have counts : p4.1.length+n = r.1.length+(q.1.length+(q4.1.length+n)) := by
    simp only [p4,p3,List.length_append]
    omega
  rw [counts]
  unfold guarded33
  rw [if_pos hpre]
  change qbytes ∈ readSet _ (bind (record33 (attempt33 s 0 store)) _)
  apply readSet_bind_left
  rw [readSet_record]
  unfold attempt33
  apply readSet_bind_cont hp _ (q.1.length+(q4.1.length+n))
  apply readSet_bind_left
  rw [readSet_record]
  unfold afterPrelude33
  apply readSet_bind_cont hq _ (q4.1.length+n)
  apply readSet_bind_cont h4 _ n
  unfold readSet
  rw [erase_mark33]
  exact mem

/-- Native read cap is discharged by the existing whole-arithmetic bound. -/
theorem opening_byte_AD {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (H : Hash) (hpre : publicPrecheck21 s = true) (n : Nat)
    (cap : N4+n ≤ 28423216) (q : Bytes) :
    let s' := withCoins50 s pc
    let d := attemptData7 (backbone21 s').data 0 store
    let pad := paddingAt14m H (backbone21 s') (padding21 s') d
    let p4 := eval H (honestCode4 (fun _ : Unit => d) () s'.publicInput s'.history
      s'.helper pad (backbone21 s').encodeC2 (backbone21 s').maskSum (backbone21 s').arith4)
    q ∈ ComposeP.addresses n (afterPrefix6 (backbone21 s').arith5 d s'.publicInput
      s'.helper pad (backbone21 s').encodeC2 (backbone21 s').maskSum p4) → q ∈ AD57 s store := by
  intro s' d pad p4 mem
  apply prefix_mem_AD s store pc q (p4.1.length+n)
  · have bound := honestCode4_slots (fun _ : Unit => d) () s'.publicInput s'.history H
      s'.helper pad (backbone21 s').encodeC2 (backbone21 s').maskSum (backbone21 s').arith4
    exact (Nat.add_le_add_right bound n).trans cap
  · exact after_arithmetic_subset s' store H hpre n mem

/-- Any successfully recovered opening uses its preceding circle's received
state. This is a projection fact about material recovery, not a new premise. -/
theorem opening_material_state (d : AttemptData) (x : AspisRR.Public)
    (rs : List (Bytes × State)) (helper : Semantic.Helper) (pad : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (o : Result4)
    (circ : CircleResult4) (hc : o.circle = some circ)
    (z : Material5 × Context × State × State)
    (hm : openingMaterial6 d x rs helper pad enc mask o = some z) :
    z.2.2.2 = circ.state := by
  unfold openingMaterial6 at hm
  rw [hc] at hm
  split at hm
  · simp_all only [Option.some.injEq]
    exact congrArg (fun t : Material5 × Context × State × State => t.2.2.2) hm.symm
  · cases hm

/-- Every opening-start byte address is native, given the original successful
helper/clear arithmetic conditions and one passing public early-guard input. -/
theorem opening_start_addresses_of_entry {C D : Type} (s : CallInputs21 C D)
    (store : Store) (hpre : publicPrecheck21 s = true)
    (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc)
    (helper : HelperReachable (withCoins50 s pc))
    (boundaries : ClearBoundaries (withCoins50 s pc))
    (terminal : ClearTerminal (withCoins50 s pc))
    (width : ∀ r hs i, ((backbone21 (withCoins50 s pc)).encodeC2 r hs i).length = 128)
    (alpha : List Q4) (length : alpha.length = 10)
    (pass : (withCoins50 s pc).arith4.extraMaskOk alpha = true) (next : State) :
    (OpeningFrame5.start 2 next).address ∈ AD57 s store := by
  let s' := withCoins50 s pc
  have ent : EntersMaterial44 s' store := (entry_public s store pc).mpr entry
  obtain ⟨H,success,circ,hcirc,hstate⟩ := entered_arithmetic_state s' store guard ent helper
    boundaries terminal width alpha length pass next
  let d := attemptData7 (backbone21 s').data 0 store
  let fixed := {backbone21 s' with padding := paddingAt14m H (backbone21 s') (padding21 s') d}
  let p4 := eval H (honestCode4 (fun _ : Unit => d) () s'.publicInput s'.history
    s'.helper fixed.padding fixed.encodeC2 fixed.maskSum fixed.arith4)
  obtain ⟨sec,hsec,_⟩ := env_none44 _ _ _ ent
  obtain ⟨z,hm⟩ := arithmetic_success_opening_material H fixed d sec hsec success
  change openingMaterial6 d s'.publicInput p4.1 s'.helper fixed.padding
    fixed.encodeC2 fixed.maskSum p4.2 = some z at hm
  have state : z.2.2.2 = next :=
    (opening_material_state d s'.publicInput p4.1 s'.helper fixed.padding fixed.encodeC2
      fixed.maskSum p4.2 circ hcirc z hm).trans hstate
  have variant : d.variant = 2 := by
    have hv := hpre
    simp only [publicPrecheck21,Bool.and_eq_true,decide_eq_true_eq] at hv
    exact hv.1
  apply opening_byte_AD s store pc H hpre 1 (by rw [N4_value]; omega)
  change _ ∈ ComposeP.addresses 1
    (afterPrefix6 fixed.arith5 d s'.publicInput s'.helper fixed.padding fixed.encodeC2 fixed.maskSum p4)
  rcases z with ⟨m,ctx,seed,st⟩
  change st = next at state
  rw [afterPrefix6,hm]
  apply byte_bind_left
  unfold openingCode
  rw [variant,if_neg (by simp),state]
  exact byte_head_mem 0 _ _

end ManySpend.Cover
end
#print axioms ManySpend.Cover.after_arithmetic_subset
#print axioms ManySpend.Cover.opening_byte_AD
#print axioms ManySpend.Cover.opening_material_state
#print axioms ManySpend.Cover.opening_start_addresses_of_entry

#print axioms ManySpend.Cover.byte_head_mem
