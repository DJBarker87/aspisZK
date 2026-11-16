import AspisRRProgrammedReadback
import BinCombinedMerkleCollision
import BinRawByteCutRecovery

/-! L2 with an explicit charge in the ordinary uniform lazy experiment.
Applying this to A+S still requires the programmed execution's law transport. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.ProgrammedReadback
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisR1 BinMerkle32Leaf BinMerkleLeafRecovery BinMerkleRecordedLog

variable {O : Type}

theorem eval_consistent (H : Bytes → State) (P : Program Bytes State O) :
    ∀ av ∈ (eval H P).1, av.2 = H av.1 := by
  induction P with
  | done o => simp [eval]
  | ask a next ih =>
    intro av hav
    rcases List.mem_cons.mp hav with rfl | hm
    · rfl
    · exact ih (H a) av hm

/-- Off the existing five-reader collision event, every leaf pair in the log
reads back exactly. The event's mass is explicitly 6 Q^2 / 256^32. This is an
ordinary-ROM result and does not silently assert uniform S programming. -/
theorem ordinary_readback_and_charge (iv : State) (Q : Nat) (P : Program Bytes State O)
    (hq : ∀ H : Bytes → State, firstReads emptyTable (eval H P).1 ≤ Q) :
    (∀ H : Bytes → State, ¬ BinCombinedMerkleCollision.Coll iv Q (eval H P) →
      ∀ (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes) (label : State),
        packed.length = width → salt.length = 32 →
        (leafInput tag packed salt,label) ∈ (eval H P).1 →
        lookupLeaf (leaves tag width (eval H P).1) label = some (packed,salt)) ∧
    lazyMean P emptyTable (fun v => indicator (BinCombinedMerkleCollision.Coll iv Q v)) ≤
      6 * (Q : ℚ)^2 / (256 : ℚ)^32 := by
  refine ⟨?_,BinCombinedMerkleCollision.mass iv Q P hq⟩
  intro H good tag width packed salt label hw hs hm
  rcases leaf_readback_or_collision (eval H P).1 tag width packed salt label hw hs hm with
    ok | bad
  · exact ok
  · obtain ⟨a,b,v,ha,hb,ne⟩ := bad
    have inj := AllAddressCollisionTrace.outputs_injective iv BinRawByteCollisionTargets.pred
      H (eval H P).1 Q (eval_consistent H P) (hq H) good a b
      (List.mem_map.mpr ⟨(a,v),ha,rfl⟩) (List.mem_map.mpr ⟨(b,v),hb,rfl⟩) ne
    exact False.elim (inj ((eval_consistent H P (a,v) ha).symm.trans
      (eval_consistent H P (b,v) hb)))

/-- Membership in the COMPLETE log is insufficient for the KS word reader:
that reader cuts strictly before the first commitment-frame read. This tiny
chronology diagnostic makes no accepted-opening or source-simulator claim. -/
theorem late_leaf_missing_at_cut (frame : Bytes) (answer label : State)
    (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes) :
    (leafInput tag packed salt,label) ∈ [(frame,answer),(leafInput tag packed salt,label)] ∧
    lookupLeaf (leaves tag width (BinRawByteCutRecovery.cut
      [(frame,answer),(leafInput tag packed salt,label)] frame)) label = none := by
  constructor
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · simp [BinRawByteCutRecovery.cut,firstIdx,leaves,lookupLeaf]

#check @late_leaf_missing_at_cut
#print axioms late_leaf_missing_at_cut
#check @eval_consistent
#print axioms eval_consistent
#check @ordinary_readback_and_charge
#print axioms ordinary_readback_and_charge
end AspisRR.ProgrammedReadback
end
