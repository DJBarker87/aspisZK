import AspisHonestLinkedTraceG
import AspisHonestAppendTraceG

/-! W1 step 4: block placement and the public-digest family of a general withdrawal
(`HonestSpend.DataG`): the witness's path, pair and append index.

The placement is the F placement with the general linked trace (path, row 1017) and the general
append nodes. The digest family's frontier clause is now proved in both branches: for a zero
index bit, the right capacity of the append node holds the reduced frozen empty root; for a one
bit (`frontier_cellG`), the absorbed left input is the snapshot frontier cell. The carry clause
holds at the index's own carry level (`digestCarry`), not only at level 0. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestDigestPlacement
open R0P AspisR1 HonestBlockPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

def membershipSeedG (g : HonestSpend.DataG) : Trace K :=
  HonestScheduleTrace.seed (HonestSpend.statementG g)
    (HonestNodeTrace.seed
      (HonestPathTrace.fill (HonestLinkedTrace.innerG g)
        (HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path) g.path)
      (HonestMembershipTrace.left (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
      (HonestMembershipTrace.right (HonestSpend.inputCommitmentF g.d g.f g.v) g.path))

def appendSeedG (g : HonestSpend.DataG) : Trace K :=
  HonestScheduleTrace.seed (HonestSpend.statementG g)
    (HonestNodeTrace.seed (HonestLinkedTrace.traceG g) (HonestAppendTrace.leftG g) (HonestAppendTrace.rightG g))

def sourcesG (g : HonestSpend.DataG) (b : Fin 57) : Source K :=
  if b.val = 0 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0001 8) (fun _ => g.d.sk), 0⟩
  else if h : 1 ≤ b.val ∧ b.val < 4 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0003 18)
      (HonestHashChain.noteChunks (ownerKey g.d.sk) (g.v.input : K) g.d.asset g.d.salt), ⟨b.val-1, by omega⟩⟩
  else if h : 25 ≤ b.val ∧ b.val < 27 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0002 16) (fun n => if n = 0 then g.d.sk else g.d.salt),
      ⟨b.val-25, by omega⟩⟩
  else if h : 30 ≤ b.val ∧ b.val < 33 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0003 18)
      (HonestHashChain.noteChunks g.d.changeOwner (g.v.change : K) g.d.asset g.d.changeSalt), ⟨b.val-30, by omega⟩⟩
  else if 33 ≤ b.val ∧ b.val < 54 then ⟨appendSeedG g, b⟩
  else ⟨membershipSeedG g, b⟩

def traceG (g : HonestSpend.DataG) : Trace K :=
  HonestBlockPlacement.trace (sourcesG g) (HonestLinkedTrace.traceG g)

theorem poseidon_holdsG (g : HonestSpend.DataG) :
    Holds poseidonScalarFamily (HonestSpend.statementG g) (traceG g) :=
  HonestBlockPlacement.poseidon_holds _ _ _

theorem late_readG (g : HonestSpend.DataG) (c : Fin 29) (b : Fin 1024) (h : 57 ≤ b.val/16) :
    traceG g c b = HonestLinkedTrace.traceG g c b :=
  HonestBlockPlacement.preserves_late _ _ _ _ h

theorem owner_readG (g : HonestSpend.DataG) (r : Fin 16) :
    poseidonState (traceG g) 0 r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0001 8) (fun _ => g.d.sk)) 0 r := by
  rw [traceG, HonestBlockPlacement.state_read]
  rfl

theorem input_readG (g : HonestSpend.DataG) (b : Fin 3) (r : Fin 16) :
    poseidonState (traceG g) ⟨1+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18)
        (HonestHashChain.noteChunks (ownerKey g.d.sk) (g.v.input : K) g.d.asset g.d.salt)) (b.castLE (by omega)) r := by
  rw [traceG, HonestBlockPlacement.state_read]
  have hz : 1+b.val ≠ 0 := by omega
  simp only [sourcesG, hz, ite_eq_right, dite_eq_left (show 1 ≤ 1+b.val ∧ 1+b.val < 4 by omega)]
  have he : 1+b.val-1 = b.val := by omega
  simp only [he]
  rfl

theorem nullifier_readG (g : HonestSpend.DataG) (b : Fin 2) (r : Fin 16) :
    poseidonState (traceG g) ⟨25+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0002 16) (fun n => if n = 0 then g.d.sk else g.d.salt))
      (b.castLE (by omega)) r := by
  rw [traceG, HonestBlockPlacement.state_read]
  simp only [sourcesG, ite_eq_right (show 25+b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ 25+b.val ∧ 25+b.val < 4) by omega),
    dite_eq_left (show 25 ≤ 25+b.val ∧ 25+b.val < 27 by omega)]
  have he : 25+b.val-25 = b.val := by omega
  simp only [he]
  rfl

theorem change_readG (g : HonestSpend.DataG) (b : Fin 3) (r : Fin 16) :
    poseidonState (traceG g) ⟨30+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18)
        (HonestHashChain.noteChunks g.d.changeOwner (g.v.change : K) g.d.asset g.d.changeSalt)) (b.castLE (by omega)) r := by
  rw [traceG, HonestBlockPlacement.state_read]
  simp only [sourcesG, ite_eq_right (show 30+b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ 30+b.val ∧ 30+b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ 30+b.val ∧ 30+b.val < 27) by omega),
    dite_eq_left (show 30 ≤ 30+b.val ∧ 30+b.val < 33 by omega)]
  have he : 30+b.val-30 = b.val := by omega
  simp only [he]
  rfl

theorem append_readG (g : HonestSpend.DataG) (b : Fin 57) (hb : 33 ≤ b.val ∧ b.val < 54)
    (r : Fin 16) : poseidonState (traceG g) b r =
      poseidonState (HonestAppendTrace.traceG g (HonestLinkedTrace.traceG g)) b r := by
  rw [traceG, HonestBlockPlacement.state_read]
  simp only [sourcesG, ite_eq_right (show b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ b.val ∧ b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ b.val ∧ b.val < 27) by omega),
    dite_eq_right (show ¬ (30 ≤ b.val ∧ b.val < 33) by omega), ite_eq_left hb]
  rfl

theorem membership_readG (g : HonestSpend.DataG) (b : Fin 57)
    (hb : (4 ≤ b.val ∧ b.val < 25) ∨ 54 ≤ b.val) (r : Fin 16) :
    poseidonState (traceG g) b r = poseidonState (HonestLinkedTrace.traceG g) b r := by
  rw [traceG, HonestBlockPlacement.state_read]
  simp only [sourcesG, ite_eq_right (show b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ b.val ∧ b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ b.val ∧ b.val < 27) by omega),
    dite_eq_right (show ¬ (30 ≤ b.val ∧ b.val < 33) by omega),
    ite_eq_right (show ¬ (33 ≤ b.val ∧ b.val < 54) by omega)]
  rfl

/-- Every public hash-output call, at the model's actual addresses; the carry at the index's own
carry level. -/
theorem output_bindingsG (g : HonestSpend.DataG) :
    (∀ i : Fin 8, traceG g (i.castAdd 21) 907 = (HonestSpend.statementG g).anchor i) ∧
    (∀ i : Fin 8, traceG g (i.castAdd 21) 427 = (HonestSpend.statementG g).nullifier i) ∧
    (∀ i : Fin 8, traceG g (i.castAdd 21) 523 = (HonestSpend.statementG g).change i) ∧
    (∀ i : Fin 8, traceG g (i.castAdd 21) 859 = (HonestSpend.statementG g).nextRoot i) ∧
    (∀ hc : digestCarry g.index < 20, ∀ i : Fin 8,
      traceG g (i.castAdd 21) (g2Row ⟨33+digestCarry g.index, by omega⟩ 11) =
        (HonestSpend.statementG g).nextFrontier ⟨digestCarry g.index, hc⟩ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (congrFun (membership_readG g 56 (Or.inr (by decide)) 11) (i.castAdd 8)).trans
      (HonestLinkedTrace.anchor_bindingG g i)
  · have h := nullifier_readG g 1 11
    have ho := HonestHashChain.nullifier_output (HonestSpend.statementG g) g.d.sk g.d.salt
    exact fun i => congrFun ((congrArg digestOf h).trans ho) i
  · have h := change_readG g 2 11
    have ho := HonestHashChain.note_output (HonestSpend.statementG g) g.d.changeOwner
      (g.v.change : K) g.d.asset g.d.changeSalt
    exact fun i => congrFun ((congrArg digestOf h).trans ho) i
  · intro i
    exact (congrFun (append_readG g 53 (by decide) 11) (i.castAdd 8)).trans
      (HonestAppendTrace.next_rootG g _ i)
  · intro hc i
    exact (congrFun (append_readG g ⟨33+digestCarry g.index, by omega⟩
      (by change 33 ≤ 33+digestCarry g.index ∧ 33+digestCarry g.index < 54; omega) 11) (i.castAdd 8)).trans
      (congrFun (HonestAppendTrace.carry_outputG g _ hc) i)

end AspisRefine.HonestDigestPlacement

namespace AspisRefine.HonestDigestBindings
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

/-- Zero index bit: the reduced frozen empty root sits in the append node's right capacity. -/
theorem frontier_targetG (g : HonestSpend.DataG) (level : Fin 20)
    (hz : digestBitZero (HonestSpend.statementG g) level) (i : Fin 8) :
    traceG g ⟨8+i.val, by omega⟩ (g2Row ⟨34+level.val, by omega⟩ 0) =
      emptyRootRightTarget level i := by
  have hs := congrFun (append_readG g ⟨34+level.val, by omega⟩
    (by change 33 ≤ 34+level.val ∧ 34+level.val < 54; omega) 0) ⟨8+i.val, by omega⟩
  have hi := congrFun (HonestNodeTrace.initial_read (HonestSpend.statementG g)
    (HonestLinkedTrace.traceG g) (HonestAppendTrace.leftG g) (HonestAppendTrace.rightG g)
    ⟨34+level.val, by omega⟩ (HonestAppendTrace.node34 level)) ⟨8+i.val, by omega⟩
  have hr : HonestAppendTrace.rightG g ⟨34+level.val, by omega⟩ =
      AppendNode.frozenEmpty level.castSucc := by
    have hz' : digestBitZero (HonestSpend.seedG g) level := hz
    rw [HonestAppendTrace.rightG_level, if_pos hz']
  have he := hs.trans hi
  rw [hr] at he
  have hu := initial_untweak (AppendNode.frozenEmpty (K := K) level.castSucc) i
  have ht := AppendNode.empty_target_untweak (K := K) 2147483647 rfl level i
  apply add_right_cancel (b := if i.val = 7 then (1051521018 : K) else 0)
  exact ((congrArg (fun x => x + (if i.val = 7 then (1051521018 : K) else 0)) he).trans hu).trans ht.symm

/-- One index bit: the append node's absorbed left input is the snapshot frontier cell. -/
theorem frontier_cellG (g : HonestSpend.DataG) (level : Fin 20)
    (hz : ¬ digestBitZero (HonestSpend.statementG g) level) (i : Fin 8) :
    traceG g (i.castAdd 21) (g2Row ⟨34+level.val, by omega⟩ 12) =
      (HonestSpend.statementG g).snapshotFrontier level i := by
  have h1 := congrFun (append_readG g ⟨34+level.val, by omega⟩
    (by change 33 ≤ 34+level.val ∧ 34+level.val < 54; omega) 12) (i.castAdd 8)
  have h2 := congrFun (HonestAppendTrace.frontier_leftG g (HonestLinkedTrace.traceG g) level hz) i
  exact h1.trans h2

/-- The complete production public-digest family at any path, pair slot and append index. -/
theorem digest_holdsG (g : HonestSpend.DataG) :
    Holds digestFamily (HonestSpend.statementG g) (traceG g) := by
  rw [digest_holds_iff]
  obtain ⟨ha, hn, hc, hr, hf⟩ := output_bindingsG g
  refine ⟨ha, hn, ?_, hc, ?_, hr, ?_⟩
  · intro recipient he
    change none = some recipient at he
    cases he
  · intro level
    exact ⟨fun hz i => frontier_targetG g level hz i, fun hz i => frontier_cellG g level hz i⟩
  · intro h i
    exact hf h i

end AspisRefine.HonestDigestBindings

#print axioms AspisRefine.HonestDigestPlacement.poseidon_holdsG
#print axioms AspisRefine.HonestDigestPlacement.append_readG
#print axioms AspisRefine.HonestDigestPlacement.membership_readG
#print axioms AspisRefine.HonestDigestPlacement.output_bindingsG
#print axioms AspisRefine.HonestDigestBindings.frontier_targetG
#print axioms AspisRefine.HonestDigestBindings.frontier_cellG
#print axioms AspisRefine.HonestDigestBindings.digest_holdsG
