import AspisRRTightScope
import BinMerkleRecordedLog

/-! Deterministic L2 at the actual recorded-leaf reader. This does not prove
that the combined programmed execution has the ordinary uniform oracle law. -/
set_option autoImplicit false
namespace AspisRR.ProgrammedReadback
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 BinMerkle32Leaf BinMerkleLeafRecovery BinMerkleRecordedLog

/-- A digest shared by two different byte addresses in the retained log.
This event includes programmed/ordinary and programmed/programmed aliases. -/
def LabelCollision (log : Log) : Prop :=
  ∃ a b v, (a,v) ∈ log ∧ (b,v) ∈ log ∧ a ≠ b

/-- The same reader used for honest recorded commitments reads a programmed
leaf back, or exposes a collision of labels at distinct byte addresses.
No hash function, fresh-label assertion or log consistency is assumed. -/
theorem leaf_readback_or_collision (log : Log) (tag : BinMerkle32Path.Byte)
    (width : Nat) (packed salt : List BinMerkle32Path.Byte)
    (label : BinMerkle32Path.Digest) (hw : packed.length = width)
    (hs : salt.length = 32) (hm : (leafInput tag packed salt,label) ∈ log) :
    lookupLeaf (leaves tag width log) label = some (packed,salt) ∨ LabelCollision log := by
  obtain ⟨found,hfound⟩ := leaf_present hw hs hm
  obtain ⟨input,hin,hparse⟩ := mem_leaves.mp (lookupLeaf_mem hfound)
  have sound := BinMerkleLeafCodec.parse_sound tag width input found hparse
  by_cases he : input = leafInput tag packed salt
  · have same := leafInput_fixedWidth_injective tag found.1 found.2 packed salt
      (sound.1.trans hw.symm) (sound.2.2.trans he)
    have eqdata : found = (packed,salt) := Prod.ext same.1 same.2
    exact Or.inl (hfound.trans (congrArg some eqdata))
  · exact Or.inr ⟨input,leafInput tag packed salt,label,hin,hm,he⟩

/-- S2 places the programmed leaf in the call log. The combined log is the
prior log followed by that call and the entire subsequent suffix. -/
theorem S2_combined_readback (S : Simulator)
    (spec : Public → History → Law (List (Bytes × State))) (hs2 : S2 S spec)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (hm : ow ∈ S x h) (hp : 0 < ow.2)
    (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes) (label : State)
    (hw : packed.length = width) (hs : salt.length = 32)
    (programmed : (leafInput tag packed salt,label) ∈ ow.1.programmed)
    (suffix : Log) :
    lookupLeaf (leaves tag width (h.log ++ ow.1.log ++ suffix)) label = some (packed,salt) ∨
      LabelCollision (h.log ++ ow.1.log ++ suffix) := by
  apply leaf_readback_or_collision _ tag width packed salt label hw hs
  exact List.mem_append_left suffix
    (List.mem_append_right h.log (((hs2 x h).2 ow hm hp).2 _ programmed).1)

/-- This singleton simulator preserves every incoming table answer but does
not install its saved label. It meets the CURRENT S2 definition. Thus S2's
name alone cannot justify immutable completion or a uniform programming law. -/
noncomputable def uninstalled (a : Bytes) (label : State) : Simulator := fun _ h =>
  let ps := if h.table a = none then [(a,label)] else []
  [(⟨none,h.table,ps,ps,false⟩,1)]

noncomputable def uninstalledSpec (a : Bytes) (label : State)
    (x : Public) (h : History) : Law (List (Bytes × State)) :=
  (uninstalled a label x h).map (fun ow => (ow.1.programmed,ow.2))

theorem S2_does_not_install (a : Bytes) (label : State) :
    S2 (uninstalled a label) (uninstalledSpec a label) ∧
    ∀ x, ∃ ow ∈ uninstalled a label x ⟨fun _ => none,[],[]⟩,
      0 < ow.2 ∧ (a,label) ∈ ow.1.programmed ∧
      ow.1.conflict = false ∧ ow.1.table a = none := by
  classical
  constructor
  · intro x h
    refine ⟨rfl,?_⟩
    intro ow hm hp
    simp only [uninstalled,List.mem_singleton] at hm
    subst ow
    refine ⟨fun _ _ hv => hv,?_⟩
    intro av hav
    by_cases fresh : h.table a = none
    · simp only [if_pos fresh,List.mem_singleton] at hav
      subst av
      exact ⟨by simp [fresh],Or.inl fresh⟩
    · simp [fresh] at hav
  · intro x
    refine ⟨(⟨none,(fun _ => none),[(a,label)],[(a,label)],false⟩,1),
      by simp [uninstalled],by norm_num,?_,rfl,rfl⟩
    simp [uninstalled]

#check @leaf_readback_or_collision
#print axioms leaf_readback_or_collision
#check @S2_combined_readback
#print axioms S2_combined_readback
#check @S2_does_not_install
#print axioms S2_does_not_install
end AspisRR.ProgrammedReadback
