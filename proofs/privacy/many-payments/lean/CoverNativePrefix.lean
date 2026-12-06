import CoverTreeStart
import CoverNativeHeads
import V1PublicJoint
import ComposeCheckZeroSafePrelude

/-! Reusable accepted-prelude paths and native transcript prefix coverage.
The first two semantic rows precede helper checks. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open AspisRR.Repaired
open V1Close PTOP PTOP.ComposeFactor33P PTOP.ComposeInstance44P
open PTOP.ComposeSeparation36sP PTOP.ComposeCheckZero PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] readSet ComposeP.addresses guarded33 treeCode
attribute [local irreducible] preludeCode semanticCode

/-- A successful public entry admits a bounded accepted native prelude. -/
theorem accepted_prelude_path {C D : Type} (s : CallInputs21 C D) (store : Store)
    (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc) :
    ∃ (L : Nat) (r : List (Bytes × State) × Prelude.Result) (ready : Ready),
      PPath (record33 (labelledPrelude36s (withCoins50 s pc) 0 store)) L r ∧
      r.2.outcome = .Accepted ready ∧ L ≤ 6+16*(21345+4096)+4*2^18 := by
  let s' := withCoins50 s pc
  let d := attemptData7 (backbone21 s').data 0 store
  have ent : EntersMaterial44 s' store := (entry_public s store pc).mpr entry
  obtain ⟨sec,hsec,hfresh⟩ := env_none44 _ _ _ ent
  have fresh : ∀ old ∈ d.store, old.2 ≠ sec.nonce := by
    intro old hold he
    exact hfresh ⟨old,hold,he⟩
  obtain ⟨H,_,_,ready,_,_,_,_,ha⟩ :=
    exists_safe_source_accepted_prelude s' store guard d sec hsec fresh
  let lp := record33 (labelledPrelude36s s' 0 store)
  let L := (eval (nativeLabelHash36s H) lp).1.length
  have path := ppath_eval44 (nativeLabelHash36s H) lp
  have output : (eval (nativeLabelHash36s H) lp).2 =
      eval H (preludeProgram14m d s'.publicInput) :=
    labelled_prelude_record_native36s H s' 0 store
  rw [output] at path
  have length : L = (eval H (preludeProgram14m d s'.publicInput)).1.length := by
    dsimp only [L,lp]
    rw [eval_record33_36s]
    have e := congrArg (fun r => r.1.length) (erase_eval36s H (labelledPrelude36s s' 0 store))
    simpa only [labelledPrelude36s,erase_prelude33,preludeProgram14m,List.length_map] using e.symm
  have bound : L ≤ 6+16*(21345+4096)+4*2^18 := by
    rw [length]
    unfold preludeProgram14m
    rw [preludeCode_eval]
    simpa only [reads,List.length_map] using
      prelude_trace_le3 ⟨s'.publicInput,d.variant⟩ d.witness d.coins H
        (eraseEncoder d.encoder) d.available d.store
  exact ⟨L,_,ready,path,ha,bound⟩

/-- Attach an arbitrary byte-address prefix of the first accepted continuation. -/
theorem after_prelude_subset {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (L n : Nat)
    (r : List (Bytes × State) × Prelude.Result)
    (path : PPath (record33 (labelledPrelude36s s 0 store)) L r) :
    let b := backbone21 s
    let d := attemptData7 b.data 0 store
    ComposeP.addresses n (afterPrelude314m d s.publicInput s.history s.helper
      (selectPadding14m s.fallbackPadding (padding21 s) r.2) b.encodeC2 b.maskSum r) ⊆
      readSet (L+n) (guarded33 s store) := by
  intro b d q hq
  unfold guarded33
  rw [if_pos hpre]
  change _ ∈ readSet _ (bind (record33 (attempt33 s 0 store)) _)
  apply readSet_bind_left
  rw [readSet_record]
  unfold attempt33
  apply readSet_bind_cont path
  apply readSet_bind_left
  rw [readSet_record]
  unfold afterPrelude33
  apply readSet_bind_left
  rw [readSet_record]
  unfold readSet
  rw [erase_mark33]
  exact hq

/-- Every root can label the native semantic start, before any helper gate. -/
theorem start_addresses_of_entry {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc) (root : State) :
    frameAddress s.publicInput (.start root) ∈ AD57 s store := by
  obtain ⟨L,r,ready,path,ha,bound⟩ := accepted_prelude_path s store guard pc entry
  apply prefix_mem_AD s store pc _ (L+(PModel.offset 18 19+1))
  · rw [height18_count36s]
    omega
  · apply after_prelude_subset (withCoins50 s pc) store hpre L _ r path
    unfold afterPrelude314m
    dsimp only
    rw [ha]
    apply byte_bind_left
    exact start_mem_tree s.publicInput _ 18 root

/-- The absorb answer is unconstrained by the received initial state. -/
theorem step_challenge_advance (x : AspisRR.Public) (s v : State)
    (row : Nat) (tag : Fin 256) (payload : Bytes) :
    frameAddress x (.challenge v) ∈ ComposeP.addresses 3 (stepCode3 x s row tag payload) ∧
    frameAddress x (.advance v) ∈ ComposeP.addresses 3 (stepCode3 x s row tag payload) := by
  unfold stepCode3
  constructor
  · rw [ComposeP.addresses]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨v,Finset.mem_univ _,?_⟩
    rw [ComposeP.addresses]
    exact Finset.mem_insert_self _ _
  · rw [ComposeP.addresses]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨v,Finset.mem_univ _,?_⟩
    rw [ComposeP.addresses]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨0,Finset.mem_univ _,?_⟩
    rw [ComposeP.addresses]
    exact Finset.mem_insert_self _ _

/-- Every challenge/advance frame is realized in the first native semantic row. -/
theorem challenge_advance_addresses_of_entry {C D : Type} (s : CallInputs21 C D)
    (store : Store) (hpre : publicPrecheck21 s = true)
    (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc) (v : State) :
    frameAddress s.publicInput (.challenge v) ∈ AD57 s store ∧
    frameAddress s.publicInput (.advance v) ∈ AD57 s store := by
  obtain ⟨L,r,ready,path,ha,bound⟩ := accepted_prelude_path s store guard pc entry
  have both : ∀ q, q ∈ ComposeP.addresses 3 (stepCode3 s.publicInput 0 0 0 []) →
      q ∈ AD57 s store := by
    intro q hq
    apply prefix_mem_AD s store pc q (L+((PModel.offset 18 19+1)+3))
    · rw [height18_count36s]
      omega
    · apply after_prelude_subset (withCoins50 s pc) store hpre L _ r path
      unfold afterPrelude314m
      dsimp only
      rw [ha]
      obtain ⟨tree,htree,hstate⟩ := tree_lastState_path s.publicInput _ 18 0
      apply byte_bind_cont htree
      apply byte_bind_left
      unfold semanticCode
      apply byte_bind_left
      rw [hstate]
      exact hq
  exact ⟨both _ (step_challenge_advance s.publicInput 0 v 0 0 []).1,
    both _ (step_challenge_advance s.publicInput 0 v 0 0 []).2⟩

end ManySpend.Cover
end
#print axioms ManySpend.Cover.accepted_prelude_path
#print axioms ManySpend.Cover.after_prelude_subset
#print axioms ManySpend.Cover.start_addresses_of_entry
#print axioms ManySpend.Cover.step_challenge_advance
#print axioms ManySpend.Cover.challenge_advance_addresses_of_entry
