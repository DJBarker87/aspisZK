import V1MaterialRecovery

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode semanticCode

/-- Exact recorded value along one consistent oracle, retaining byte answers
while the source program retains occurrence labels. -/
theorem recorded_erasure_path {O : Type} (H : Hash) (p : Code33 O) :
    PPath (record33 p) (eval H (erase33 p)).1.length (eval H (erase33 p)) := by
  have hp := ppath_eval44 (nativeLabelHash36s H) (record33 p)
  rw [eval_record33_36s] at hp
  rw [erase_eval36s]
  simpa only [List.length_map] using hp

/-- A lower bound on ONE consistent arithmetic suffix yields its occurrence
coverage in the guarded call. Later openings need not succeed. -/
theorem arithmetic_roles_of_length {C D : Type} (s : CallInputs21 C D)
    (store : Store) (H : Hash) (hpre : publicPrecheck21 s = true)
    (L : Nat)
    (hlength :
      let d := attemptData7 (backbone21 s).data 0 store
      let pad := paddingAt14m H (backbone21 s) (padding21 s) d
      let p3 := eval H (honestCode3 (fun _ : Unit => d) () s.publicInput s.history
        s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum)
      L ≤ (eval H (afterPrefix4 (backbone21 s).arith4 d s.publicInput
        s.helper pad (backbone21 s).encodeC2 (backbone21 s).maskSum p3)).1.length) :
    ∀ i, i < L → (.arithmetic,i) ∈ indexCover33 (guarded33 s store) := by
  let d := attemptData7 (backbone21 s).data 0 store
  let r := eval H (preludeProgram14m d s.publicInput)
  let pad := selectPadding14m s.fallbackPadding (padding21 s) r.2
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
  have hlen : L ≤ (eval H suffix).1.length := by
    dsimp only [suffix]
    rw [p3_eq]
    exact hlength
  have hp := recorded_erasure_path H
    (prelude33 0 ⟨s.publicInput,d.variant⟩ d.witness d.coins d.encoder d.available d.store)
  rw [erase_prelude33] at hp
  have hq := recorded_erasure_path H (mark33 0 .prefixTranscript prefProg 0)
  rw [erase_mark33] at hq
  intro i hi
  have hm := mark_roles44 0 .arithmetic (ppath_eval44 H suffix) 0 i (lt_of_lt_of_le hi hlen)
  simp only [Nat.zero_add] at hm
  have ha : (0,Block33.arithmetic,i) ∈ roleSet33
      (afterPrelude33 0 d s.publicInput s.history s.helper pad (backbone21 s).encodeC2
        (backbone21 s).maskSum (backbone21 s).arith4 (backbone21 s).arith5 r) := by
    unfold afterPrelude33
    apply roleSet_bind_cont44 hq
    exact roleSet_bind_left44 _ _ (roleSet_record44 _ hm)
  have ht : (0,Block33.arithmetic,i) ∈ roleSet33 (attempt33 s 0 store) := by
    unfold attempt33
    apply roleSet_bind_cont44 hp
    exact roleSet_bind_left44 _ _ (roleSet_record44 _ ha)
  apply index_mem33 _ (0,.arithmetic,i)
  rw [mem_roles33]
  unfold guarded33
  rw [if_pos hpre]
  change (0,Block33.arithmetic,i) ∈ roleSet33 (call33 s (7+1) 0 store)
  unfold call33
  exact roleSet_bind_left44 _ _ (roleSet_record44 _ ht)

#print axioms recorded_erasure_path
#print axioms arithmetic_roles_of_length
end V1Close
