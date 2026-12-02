import AspisPrivacyCertificate63_68aj

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeFactor38P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Late scanner blocks carry eight distinct candidate words. The last
word has a byte marker separating this data from the earlier index words. -/
def wideIndex68 (n : Nat) : State := fun i =>
  let j := i.val / 4
  let w := 8*n+j+(if j = 7 then 2^24 else 0)
  ⟨w / 256^(i.val%4) % 256,Nat.mod_lt _ (by decide)⟩

def switchedTape68 (i : Fin 28423216) : State :=
  if i.val < 2200000 then indexState66 i.val else wideIndex68 i.val

theorem wideIndex_candidate68 (n j : Nat) (range_added : n < 28423216) (word_added : j < 8) :
    candidate (wideIndex68 n) j = 8*n+j+(if j = 7 then 2^24 else 0) := by
  interval_cases j <;> norm_num [candidate,littleWord,byteAt,wideIndex68] <;> omega

theorem wideIndex_safe68 (i : Fin 28423216) : SafeBlock67 (wideIndex68 i.val) := by
  intro j word_added
  rw [wideIndex_candidate68 i.val j i.isLt word_added]
  unfold modulus
  split <;> have bound_added := i.isLt <;> omega

theorem wideIndex_injective68 : Function.Injective (fun i : Fin 28423216 => wideIndex68 i.val) := by
  intro i j equal_added
  have candidate_added := congrArg (fun b => candidate b 0) equal_added
  rw [wideIndex_candidate68 _ _ i.isLt (by decide),
    wideIndex_candidate68 _ _ j.isLt (by decide)] at candidate_added
  apply Fin.ext
  omega

theorem index_wide_disjoint68 (i j : Fin 28423216) : indexState66 i.val ≠ wideIndex68 j.val := by
  intro equal_added
  have byte_added := congrArg Fin.val (congrFun equal_added 31)
  have bound_added := j.isLt
  norm_num [indexState66,wideIndex68] at byte_added
  omega

theorem switchedTape_injective68 : Function.Injective switchedTape68 := by
  intro i j equal_added
  unfold switchedTape68 at equal_added
  split_ifs at equal_added
  · exact indexState_injective66 equal_added
  · exact False.elim (index_wide_disjoint68 i j equal_added)
  · exact False.elim (index_wide_disjoint68 j i equal_added.symm)
  · exact wideIndex_injective68 equal_added

theorem switchedTape_safe68 (i : Fin 28423216) : SafeBlock67 (switchedTape68 i) := by
  unfold switchedTape68
  split
  · exact safe_indexState67 i
  · exact wideIndex_safe68 i

#print axioms wideIndex_candidate68
#print axioms wideIndex_safe68
#print axioms wideIndex_injective68
#print axioms index_wide_disjoint68
#print axioms switchedTape_injective68
#print axioms switchedTape_safe68
end PTOP.AspisPrivacyCertificate62
