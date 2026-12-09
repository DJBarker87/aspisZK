import AspisHonestLinkedTraceT
import AspisHonestAppendTraceT

/-! W1 for private transfers, step 4: block placement and the public-digest family of a general
transfer (`HonestSpend.DataT`).

The placement is the G placement with three changes, each as the compiler writes a transfer:
- blocks 27..29 hold the recipient note chain: initial `spongeInit 0x4153_0003 18` (the schedule's
  transfer target at h = 27, `Schedule.lean` `scheduleTarget`), chunks
  `noteChunks recipientOwner v.output asset recipientSalt` (the same three-block note sponge as
  the input at 1..3 and the change at 30..32);
- the linked rows are `HonestLinkedTrace.traceT g` (row 1018 written by `out_rec` for a transfer);
- the append blocks are `HonestAppendTrace.traceT`'s nodes: block 33 hashes (recipient, change).

`digest_holdsT` proves every clause of the digest family, including the recipient digest at row
29*16+11 = 475 (block 29's output), which the withdrawal dismissed by `recipient = none`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestDigestPlacement
open R0P AspisR1 HonestBlockPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

def membershipSeedT (g : HonestSpend.DataT) : Trace K :=
  HonestScheduleTrace.seed (HonestSpend.statementT g)
    (HonestNodeTrace.seed
      (HonestPathTrace.fill (HonestLinkedTrace.innerT g)
        (HonestMembershipTrace.current (HonestSpend.inputCommitmentF g.d g.f g.v) g.path) g.path)
      (HonestMembershipTrace.left (HonestSpend.inputCommitmentF g.d g.f g.v) g.path)
      (HonestMembershipTrace.right (HonestSpend.inputCommitmentF g.d g.f g.v) g.path))

def appendSeedT (g : HonestSpend.DataT) : Trace K :=
  HonestScheduleTrace.seed (HonestSpend.statementT g)
    (HonestNodeTrace.seed (HonestLinkedTrace.traceT g) (HonestAppendTrace.leftT g)
      (HonestAppendTrace.rightT g))

/-- The recipient note chain's chunks (owner, then value/asset/salt head, then salt tail). -/
def recipientChunksT (g : HonestSpend.DataT) : Nat → Digest K :=
  HonestHashChain.noteChunks g.recipientOwner (g.v.output : K) g.d.asset g.recipientSalt

def sourcesT (g : HonestSpend.DataT) (b : Fin 57) : Source K :=
  if b.val = 0 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0001 8) (fun _ => g.d.sk), 0⟩
  else if h : 1 ≤ b.val ∧ b.val < 4 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0003 18)
      (HonestHashChain.noteChunks (ownerKey g.d.sk) (g.v.input : K) g.d.asset g.d.salt), ⟨b.val-1, by omega⟩⟩
  else if h : 25 ≤ b.val ∧ b.val < 27 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0002 16) (fun n => if n = 0 then g.d.sk else g.d.salt),
      ⟨b.val-25, by omega⟩⟩
  else if h : 27 ≤ b.val ∧ b.val < 30 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0003 18) (recipientChunksT g), ⟨b.val-27, by omega⟩⟩
  else if h : 30 ≤ b.val ∧ b.val < 33 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0003 18)
      (HonestHashChain.noteChunks g.d.changeOwner (g.v.change : K) g.d.asset g.d.changeSalt), ⟨b.val-30, by omega⟩⟩
  else if 33 ≤ b.val ∧ b.val < 54 then ⟨appendSeedT g, b⟩
  else ⟨membershipSeedT g, b⟩

def traceT (g : HonestSpend.DataT) : Trace K :=
  HonestBlockPlacement.trace (sourcesT g) (HonestLinkedTrace.traceT g)

theorem poseidon_holdsT (g : HonestSpend.DataT) :
    Holds poseidonScalarFamily (HonestSpend.statementT g) (traceT g) :=
  HonestBlockPlacement.poseidon_holds _ _ _

theorem late_readT (g : HonestSpend.DataT) (c : Fin 29) (b : Fin 1024) (h : 57 ≤ b.val/16) :
    traceT g c b = HonestLinkedTrace.traceT g c b :=
  HonestBlockPlacement.preserves_late _ _ _ _ h

theorem owner_readT (g : HonestSpend.DataT) (r : Fin 16) :
    poseidonState (traceT g) 0 r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0001 8) (fun _ => g.d.sk)) 0 r := by
  rw [traceT, HonestBlockPlacement.state_read]
  rfl

theorem input_readT (g : HonestSpend.DataT) (b : Fin 3) (r : Fin 16) :
    poseidonState (traceT g) ⟨1+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18)
        (HonestHashChain.noteChunks (ownerKey g.d.sk) (g.v.input : K) g.d.asset g.d.salt)) (b.castLE (by omega)) r := by
  rw [traceT, HonestBlockPlacement.state_read]
  have hz : 1+b.val ≠ 0 := by omega
  simp only [sourcesT, hz, ite_eq_right, dite_eq_left (show 1 ≤ 1+b.val ∧ 1+b.val < 4 by omega)]
  have he : 1+b.val-1 = b.val := by omega
  simp only [he]
  rfl

theorem nullifier_readT (g : HonestSpend.DataT) (b : Fin 2) (r : Fin 16) :
    poseidonState (traceT g) ⟨25+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0002 16) (fun n => if n = 0 then g.d.sk else g.d.salt))
      (b.castLE (by omega)) r := by
  rw [traceT, HonestBlockPlacement.state_read]
  simp only [sourcesT, ite_eq_right (show 25+b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ 25+b.val ∧ 25+b.val < 4) by omega),
    dite_eq_left (show 25 ≤ 25+b.val ∧ 25+b.val < 27 by omega)]
  have he : 25+b.val-25 = b.val := by omega
  simp only [he]
  rfl

theorem recipient_readT (g : HonestSpend.DataT) (b : Fin 3) (r : Fin 16) :
    poseidonState (traceT g) ⟨27+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18) (recipientChunksT g))
      (b.castLE (by omega)) r := by
  rw [traceT, HonestBlockPlacement.state_read]
  simp only [sourcesT, ite_eq_right (show 27+b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ 27+b.val ∧ 27+b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ 27+b.val ∧ 27+b.val < 27) by omega),
    dite_eq_left (show 27 ≤ 27+b.val ∧ 27+b.val < 30 by omega)]
  have he : 27+b.val-27 = b.val := by omega
  simp only [he]
  rfl

theorem change_readT (g : HonestSpend.DataT) (b : Fin 3) (r : Fin 16) :
    poseidonState (traceT g) ⟨30+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18)
        (HonestHashChain.noteChunks g.d.changeOwner (g.v.change : K) g.d.asset g.d.changeSalt)) (b.castLE (by omega)) r := by
  rw [traceT, HonestBlockPlacement.state_read]
  simp only [sourcesT, ite_eq_right (show 30+b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ 30+b.val ∧ 30+b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ 30+b.val ∧ 30+b.val < 27) by omega),
    dite_eq_right (show ¬ (27 ≤ 30+b.val ∧ 30+b.val < 30) by omega),
    dite_eq_left (show 30 ≤ 30+b.val ∧ 30+b.val < 33 by omega)]
  have he : 30+b.val-30 = b.val := by omega
  simp only [he]
  rfl

theorem append_readT (g : HonestSpend.DataT) (b : Fin 57) (hb : 33 ≤ b.val ∧ b.val < 54)
    (r : Fin 16) : poseidonState (traceT g) b r =
      poseidonState (HonestAppendTrace.traceT g (HonestLinkedTrace.traceT g)) b r := by
  rw [traceT, HonestBlockPlacement.state_read]
  simp only [sourcesT, ite_eq_right (show b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ b.val ∧ b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ b.val ∧ b.val < 27) by omega),
    dite_eq_right (show ¬ (27 ≤ b.val ∧ b.val < 30) by omega),
    dite_eq_right (show ¬ (30 ≤ b.val ∧ b.val < 33) by omega), ite_eq_left hb]
  rfl

theorem membership_readT (g : HonestSpend.DataT) (b : Fin 57)
    (hb : (4 ≤ b.val ∧ b.val < 25) ∨ 54 ≤ b.val) (r : Fin 16) :
    poseidonState (traceT g) b r = poseidonState (HonestLinkedTrace.traceT g) b r := by
  rw [traceT, HonestBlockPlacement.state_read]
  simp only [sourcesT, ite_eq_right (show b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ b.val ∧ b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ b.val ∧ b.val < 27) by omega),
    dite_eq_right (show ¬ (27 ≤ b.val ∧ b.val < 30) by omega),
    dite_eq_right (show ¬ (30 ≤ b.val ∧ b.val < 33) by omega),
    ite_eq_right (show ¬ (33 ≤ b.val ∧ b.val < 54) by omega)]
  rfl

/-- The recipient chain's block-29 output is the recipient commitment, without hash evaluation. -/
theorem recipient_outputT (g : HonestSpend.DataT) :
    digestOf (poseidonState (traceT g) 29 11) = HonestSpend.recipientT g := by
  have h := recipient_readT g 2 11
  exact (congrArg digestOf h).trans
    (HonestHashChain.note_output (HonestSpend.statementT g) _ _ _ _)

/-- Every public hash-output call, at the model's actual addresses, including the recipient. -/
theorem output_bindingsT (g : HonestSpend.DataT) :
    (∀ i : Fin 8, traceT g (i.castAdd 21) 907 = (HonestSpend.statementT g).anchor i) ∧
    (∀ i : Fin 8, traceT g (i.castAdd 21) 427 = (HonestSpend.statementT g).nullifier i) ∧
    (∀ i : Fin 8, traceT g (i.castAdd 21) 475 = HonestSpend.recipientT g i) ∧
    (∀ i : Fin 8, traceT g (i.castAdd 21) 523 = (HonestSpend.statementT g).change i) ∧
    (∀ i : Fin 8, traceT g (i.castAdd 21) 859 = (HonestSpend.statementT g).nextRoot i) ∧
    (∀ hc : digestCarry g.index < 20, ∀ i : Fin 8,
      traceT g (i.castAdd 21) (g2Row ⟨33+digestCarry g.index, by omega⟩ 11) =
        (HonestSpend.statementT g).nextFrontier ⟨digestCarry g.index, hc⟩ i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (congrFun (membership_readT g 56 (Or.inr (by decide)) 11) (i.castAdd 8)).trans
      (HonestLinkedTrace.anchor_bindingT g i)
  · have h := nullifier_readT g 1 11
    have ho := HonestHashChain.nullifier_output (HonestSpend.statementT g) g.d.sk g.d.salt
    exact fun i => congrFun ((congrArg digestOf h).trans ho) i
  · exact fun i => congrFun (recipient_outputT g) i
  · have h := change_readT g 2 11
    have ho := HonestHashChain.note_output (HonestSpend.statementT g) g.d.changeOwner
      (g.v.change : K) g.d.asset g.d.changeSalt
    exact fun i => congrFun ((congrArg digestOf h).trans ho) i
  · intro i
    exact (congrFun (append_readT g 53 (by decide) 11) (i.castAdd 8)).trans
      (HonestAppendTrace.next_rootT g _ i)
  · intro hc i
    exact (congrFun (append_readT g ⟨33+digestCarry g.index, by omega⟩
      (by change 33 ≤ 33+digestCarry g.index ∧ 33+digestCarry g.index < 54; omega) 11) (i.castAdd 8)).trans
      (congrFun (HonestAppendTrace.carry_outputT g _ hc) i)

end AspisRefine.HonestDigestPlacement

namespace AspisRefine.HonestDigestBindings
open R0P AspisR1 HonestDigestPlacement
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

/-- Zero index bit: the reduced frozen empty root sits in the append node's right capacity. -/
theorem frontier_targetT (g : HonestSpend.DataT) (level : Fin 20)
    (hz : digestBitZero (HonestSpend.statementT g) level) (i : Fin 8) :
    traceT g ⟨8+i.val, by omega⟩ (g2Row ⟨34+level.val, by omega⟩ 0) =
      emptyRootRightTarget level i := by
  have hs := congrFun (append_readT g ⟨34+level.val, by omega⟩
    (by change 33 ≤ 34+level.val ∧ 34+level.val < 54; omega) 0) ⟨8+i.val, by omega⟩
  have hi := congrFun (HonestNodeTrace.initial_read (HonestSpend.statementT g)
    (HonestLinkedTrace.traceT g) (HonestAppendTrace.leftT g) (HonestAppendTrace.rightT g)
    ⟨34+level.val, by omega⟩ (HonestAppendTrace.node34T level)) ⟨8+i.val, by omega⟩
  have hr : HonestAppendTrace.rightT g ⟨34+level.val, by omega⟩ =
      AppendNode.frozenEmpty level.castSucc := by
    have hz' : digestBitZero (HonestSpend.seedT g) level := hz
    rw [HonestAppendTrace.rightT_level, if_pos hz']
  have he := hs.trans hi
  rw [hr] at he
  have hu := initial_untweak (AppendNode.frozenEmpty (K := K) level.castSucc) i
  have ht := AppendNode.empty_target_untweak (K := K) 2147483647 rfl level i
  apply add_right_cancel (b := if i.val = 7 then (1051521018 : K) else 0)
  exact ((congrArg (fun x => x + (if i.val = 7 then (1051521018 : K) else 0)) he).trans hu).trans ht.symm

/-- One index bit: the append node's absorbed left input is the snapshot frontier cell. -/
theorem frontier_cellT (g : HonestSpend.DataT) (level : Fin 20)
    (hz : ¬ digestBitZero (HonestSpend.statementT g) level) (i : Fin 8) :
    traceT g (i.castAdd 21) (g2Row ⟨34+level.val, by omega⟩ 12) =
      (HonestSpend.statementT g).snapshotFrontier level i := by
  have h1 := congrFun (append_readT g ⟨34+level.val, by omega⟩
    (by change 33 ≤ 34+level.val ∧ 34+level.val < 54; omega) 12) (i.castAdd 8)
  have h2 := congrFun (HonestAppendTrace.frontier_leftT g (HonestLinkedTrace.traceT g) level hz) i
  exact h1.trans h2

/-- The complete production public-digest family of a general transfer: every clause, the
recipient digest at row 475 included. -/
theorem digest_holdsT (g : HonestSpend.DataT) :
    Holds digestFamily (HonestSpend.statementT g) (traceT g) := by
  rw [digest_holds_iff]
  obtain ⟨ha, hn, hrec, hc, hr, hf⟩ := output_bindingsT g
  refine ⟨ha, hn, ?_, hc, ?_, hr, ?_⟩
  · intro recipient he
    change some (HonestSpend.recipientT g) = some recipient at he
    have hre : HonestSpend.recipientT g = recipient := Option.some.inj he
    subst hre
    exact hrec
  · intro level
    exact ⟨fun hz i => frontier_targetT g level hz i, fun hz i => frontier_cellT g level hz i⟩
  · intro h i
    exact hf h i

end AspisRefine.HonestDigestBindings

#print axioms AspisRefine.HonestDigestPlacement.poseidon_holdsT
#print axioms AspisRefine.HonestDigestPlacement.recipient_readT
#print axioms AspisRefine.HonestDigestPlacement.append_readT
#print axioms AspisRefine.HonestDigestPlacement.membership_readT
#print axioms AspisRefine.HonestDigestPlacement.recipient_outputT
#print axioms AspisRefine.HonestDigestPlacement.output_bindingsT
#print axioms AspisRefine.HonestDigestBindings.frontier_targetT
#print axioms AspisRefine.HonestDigestBindings.frontier_cellT
#print axioms AspisRefine.HonestDigestBindings.digest_holdsT
