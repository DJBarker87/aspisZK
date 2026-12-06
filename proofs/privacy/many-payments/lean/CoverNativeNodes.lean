import CoverTreeNodes
import CoverNativeHeads
import V1PublicJoint
import ComposeCheckZeroSafePrelude

/-! All parent-node frames belong to AD57 as soon as the public prelude can
enter. They are realized in the first C1 parent layer, irrespective of which
replay tree originally supplied the frame. -/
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

/-- Any accepted first prelude path exposes all node byte shapes before
semantic/helper/arithmetic checks are evaluated. -/
theorem node_after_prelude {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (L : Nat)
    (r : List (Bytes × State) × Prelude.Result) (ready : Ready)
    (path : PPath (record33 (labelledPrelude36s s 0 store)) L r)
    (accepted : r.2.outcome = .Accepted ready) (left right : State) :
    frameAddress s.publicInput (.node left right) ∈
      readSet (L + (PModel.width 18 0 + PModel.width 18 1)) (guarded33 s store) := by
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
  unfold afterPrelude314m
  dsimp only
  rw [accepted]
  apply byte_bind_left
  exact node_mem_tree s.publicInput _ 18 (by omega) left right

/-- Original native precheck and entry suffice. The byte-address carrier
allows different answers at repeated queries, so no fresh-oracle condition
is introduced to construct this answer path. -/
theorem node_addresses_of_entry {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc) (left right : State) :
    frameAddress s.publicInput (.node left right) ∈ AD57 s store := by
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
  apply prefix_mem_AD s store pc _ (L + (PModel.width 18 0 + PModel.width 18 1))
  · norm_num [PModel.width] at bound ⊢
    omega
  · exact node_after_prelude s' store hpre L _ ready path ha left right

/-- Every parent entry of every public replay path is covered, including
folded-tree and root-closing entries. No publication or field premise occurs. -/
theorem parent_addresses_of_entry {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (guard : sourcePublicCheck s.publicInput = true)
    (pc : PC50) (entry : publicEntry (pubView s store) pc)
    (tr : Block33 → Nat → State) (block : Block33) (base : Nat) :
    ∀ (siblings : List State) (level pos : Nat) (current : State) (z : Bytes × State),
      z ∈ parentReadsX s.publicInput tr block base level pos current siblings → z.1 ∈ AD57 s store := by
  intro siblings
  induction siblings with
  | nil => intro level pos current z hz; cases hz
  | cons sibling siblings ih =>
    intro level pos current z hz
    simp only [parentReadsX,List.mem_cons] at hz
    rcases hz with rfl | hz
    · dsimp only
      split <;> exact node_addresses_of_entry s store hpre guard pc entry _ _
    · exact ih _ _ _ z hz

end ManySpend.Cover
end
#print axioms ManySpend.Cover.node_after_prelude
#print axioms ManySpend.Cover.node_addresses_of_entry

#print axioms ManySpend.Cover.parent_addresses_of_entry
