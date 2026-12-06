import AspisPrivacyCertificate63_69jy
import AspisPrivacyCertificate63_69jt
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Every reached arithmetic before-state is the answer of its ORIGINAL
semantic-row-14 or previous-arithmetic advance point. Domain, graph and
source labels are attached without answer equality across runs. -/
theorem arithmetic_before_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (precheck_added : publicPrecheck21 s = true)
    (p : ArithPoint36s (sourceHash35 s store cut tape sigma) s store) :
    ∃ b, b ∈ sourceWhole35 s store cut tape sigma ∧ p.z.before = sourceHash35 s store cut tape sigma b ∧
      ((∃ q : PrefixPoint36s (sourceHash35 s store cut tape sigma) s store (sourceWhole35 s store cut tape sigma),
        prefixPointAddress36s q = b ∧ prefixPointSite36s q = (p.attempt,.semantic (14+p.row) 2)) ∨
       (∃ q : ArithPoint36s (sourceHash35 s store cut tape sigma) s store,
        arithPointAddress36s q = b ∧ arithPointSite36s q = (p.attempt,.semantic (14+p.row) 2))) := by
  let H := sourceHash35 s store cut tape sigma
  have chain_added := arithmetic_rows_chain35 H s p.attempt p.target p.pre
  have domain_added := source_arithmetic_rows_domain35 s store cut tape sigma precheck_added
    p.attempt p.target p.reached p.pre
  cases row_added : p.row with
  | zero =>
    obtain ⟨r,attempt_added,cap_added,state_added⟩ := arithmetic_prefix_rail69 s store cut tape sigma
      precheck_added p.attempt p.target p.reached p.pre
    have bound_added : 14 < r.cap := by omega
    let b := advanceInput (H (semanticAbsorb36s r 14))
    have before_added := row_chain_head_before69 s.publicInput H 15 _ _ chain_added p.z
      (by simpa only [row_added] using p.seen)
    refine ⟨b,(r.reads.2 14 bound_added).2,before_added.trans (state_added.trans (by rfl)),Or.inl ?_⟩
    refine ⟨.row r 14 bound_added ⟨2,by omega⟩,rfl,?_⟩
    simp only [prefixPointSite36s,attempt_added,row_added,Nat.add_zero]
  | succ n =>
    obtain ⟨w,read_added,before_added⟩ := row_chain_next_before69 s.publicInput H 15 _ _ chain_added n p.z
      (by simpa only [row_added] using p.seen)
    have member_added := List.mem_of_getElem? read_added
    have answers_added := row_chain_answers35 s.publicInput H 15 _ _ chain_added w member_added
    let q : ArithPoint36s H s store := ⟨p.attempt,p.target,p.reached,p.pre,n,w,read_added,⟨2,by omega⟩⟩
    refine ⟨advanceInput w.absorbed,(domain_added w member_added).2,
      before_added.trans answers_added.2.2,Or.inr ⟨q,rfl,?_⟩⟩
    simp only [arithPointSite36s,q,row_added]
    congr 2 <;> omega

#print axioms arithmetic_before_point69
end PTOP.AspisPrivacyCertificate62
