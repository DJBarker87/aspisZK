import V1EnteredArithmetic

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeObligations26P
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

/-- Both material recoveries agree because their recorded traces contain the
same actual prefix. No new read or independent replay oracle is introduced. -/
theorem material_at_both_boundaries {C D : Type} (H : Hash) (s : CallInputs7 C D) (d : AttemptData) :
    let p3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum)
    let p4 := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)
    prefixMaterial4 d s.publicInput p4.1 s.helper s.padding s.encodeC2 s.maskSum =
      prefixMaterial4 d s.publicInput p3.1 s.helper s.padding s.encodeC2 s.maskSum := by
  dsimp only
  let p3 := honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum
  let p4 := honestCode4 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum s.arith4
  have sub3 : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).1,
      av ∈ (eval H p3).1 := by
    rw [prefixExecution9_trace d s.publicInput s.history H s.helper s.padding s.encodeC2 s.maskSum]
    exact fun _ h => h
  have sub4 : ∀ av ∈ (eval H (prefixExecution9 d s.publicInput s.helper s.padding s.encodeC2 s.maskSum)).1,
      av ∈ (eval H p4).1 := by
    intro av hav
    rw [honestCode4_eval]
    exact List.mem_append_left _ (sub3 av hav)
  exact (prefix_recovery_in_trace10 d s.publicInput H p4 s.helper s.padding s.encodeC2 s.maskSum sub4).2.trans
    (prefix_recovery_in_trace10 d s.publicInput H p3 s.helper s.padding s.encodeC2 s.maskSum sub3).2.symm

/-- A successful actual arithmetic execution reaches an opening material.
Entropy success is supplied by the already established public-entry lemma. -/
theorem arithmetic_success_opening_material {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (d : AttemptData) (sec : Secrets) (secrets : getSecrets d.coins d.available = .ok sec)
    (success : (eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)).2.cut = .success) :
    let p := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
      s.helper s.padding s.encodeC2 s.maskSum s.arith4)
    ∃ z, openingMaterial6 d s.publicInput p.1 s.helper s.padding s.encodeC2 s.maskSum p.2 = some z := by
  let p3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum)
  let p4 := eval H (honestCode4 (fun _ : Unit => d) () s.publicInput s.history
    s.helper s.padding s.encodeC2 s.maskSum s.arith4)
  have same := material_at_both_boundaries H s d
  have he := honestCode4_eval (fun _ : Unit => d) () s.publicInput s.history
    H s.helper s.padding s.encodeC2 s.maskSum s.arith4
  cases hm : prefixMaterial4 d s.publicInput p3.1 s.helper s.padding s.encodeC2 s.maskSum with
  | none =>
    rw [he,afterPrefix4,hm] at success
    cases success
  | some m =>
    dsimp only [p3] at hm
    have success4 : p4.2.cut = .success := success
    have hm4 : prefixMaterial4 d s.publicInput p4.1 s.helper s.padding s.encodeC2 s.maskSum = some m :=
      same.trans hm
    have hs : (eval H (suffixCode4 s.arith4 (s.arith4.columns (restrictMaterial4 m)) m.semantic
        s.publicInput p3.2)).2.cut = .success := by
      simpa only [he,afterPrefix4,hm] using success
    obtain ⟨sc,circ,hsc,hcirc⟩ := suffix_success_shape10 _ _ _ _ _ _ hs
    change ∃ z, openingMaterial6 d s.publicInput p4.1 s.helper s.padding s.encodeC2 s.maskSum p4.2 = some z
    have sc4 : p4.2.sumcheck = some sc := by simpa only [p4,he,afterPrefix4,hm] using hsc
    have circ4 : p4.2.circle = some circ := by simpa only [p4,he,afterPrefix4,hm] using hcirc
    simp only [openingMaterial6,success4,sc4,circ4,hm4,secrets]
    exact ⟨_,rfl⟩

#print axioms material_at_both_boundaries
#print axioms arithmetic_success_opening_material
end V1Close
