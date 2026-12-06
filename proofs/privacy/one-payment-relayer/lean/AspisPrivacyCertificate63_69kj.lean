import AspisPrivacyCertificate63_69jz
import AspisPrivacyCertificate63_69kd
import AspisPrivacyCertificate63_69kb
import AspisPrivacyCertificate63_69jj
import AspisPrivacyCertificate63_69jt
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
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
/-- Pure designated predecessor label of an ORIGINAL arithmetic phase. -/
def arithmeticOperandSite69 (attempt row : Nat) (phase : Fin 3) : Nat × Site33 :=
  (attempt, if phase.val = 0 then .semantic (14+row) 2 else .semantic (15+row) 0)

/-- Matched original arithmetic consumers have matched predecessor labels. -/
theorem arithmetic_operand_site_pair69 (a b r t : Nat) (p q : Fin 3)
    (site_added : (a,Site33.semantic (15+r) p.val) = (b,Site33.semantic (15+t) q.val)) :
    arithmeticOperandSite69 a r p = arithmeticOperandSite69 b t q := by
  have attempts_added : a = b := congrArg Prod.fst site_added
  have parts_added := Site33.semantic.inj (congrArg Prod.snd site_added)
  have rows_added : r = t := by omega
  have phases_added : p = q := Fin.ext parts_added.2
  rw [attempts_added,rows_added,phases_added]

/-- Complete ORIGINAL arithmetic operand domain, singleton window and native
source label. All source graph and within-run label facts are discharged. -/
theorem arithmetic_operand_read_site69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (safe_added : ¬sourceBad35 s store cut tape sigma)
    (p : ArithPoint36s (sourceHash35 s store cut tape sigma) s store) :
    ∃ b, b ∈ sourceWhole35 s store cut tape sigma ∧
      windows56 s.publicInput.pubBytes.length (arithPointAddress36s p) = [sourceHash35 s store cut tape sigma b] ∧
      ∀ e : (Occurrence33 × Bytes) × State,
      e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1 →
      e.1.2 = b → callSite36s e.1.1 = arithmeticOperandSite69 p.attempt p.row p.phase := by
  let H := sourceHash35 s store cut tape sigma
  have chain_added := arithmetic_rows_chain35 H s p.attempt p.target p.pre
  have domain_added := source_arithmetic_rows_domain35 s store cut tape sigma precheck_added
    p.attempt p.target p.reached p.pre
  have windows_added := arithmetic_window_value69 guard_added p
  by_cases zero_added : p.phase.val = 0
  · rw [if_pos zero_added] at windows_added
    cases row_added : p.row with
    | zero =>
      obtain ⟨b,whole_added,before_added,points_added⟩ := arithmetic_before_point69 s store cut tape sigma precheck_added p
      refine ⟨b,whole_added,windows_added.trans (congrArg (fun st : State => [st]) before_added),?_⟩
      intro e read_added address_added
      rcases points_added with ⟨q,qa,qs⟩ | ⟨q,qa,qs⟩
      · cases q with
        | forest q =>
          have impossible_added := congrArg Prod.snd qs
          simp only [prefixPointSite36s,forestPointSite36s,treeSite33,row_added,Nat.add_zero] at impossible_added
          split_ifs at impossible_added <;> exact Site33.noConfusion impossible_added
        | start q => exact Site33.noConfusion (congrArg Prod.snd qs)
        | row q n bound phase =>
          have parts_added := Site33.semantic.inj (congrArg Prod.snd qs)
          have prefix_added : n < 15 := by have := parts_added.1; omega
          have label_added := native_semantic_row_read_site69 s store cut tape sigma guard_added precheck_added
            c2width_added safe_added q n bound prefix_added phase e read_added (address_added.trans qa.symm)
          exact label_added.trans (qs.trans (by simp only [arithmeticOperandSite69,zero_added,ite_true,row_added]))
      · have parts_added := Site33.semantic.inj (congrArg Prod.snd qs)
        have rows_added : 15+q.row = 14+p.row := parts_added.1
        omega
    | succ n =>
      obtain ⟨w,seen_added,before_added⟩ := row_chain_next_before69 s.publicInput H 15 _ _ chain_added n p.z
        (by simpa only [row_added] using p.seen)
      have member_added := List.mem_of_getElem? seen_added
      have answers_added := row_chain_answers35 s.publicInput H 15 _ _ chain_added w member_added
      let q : ArithPoint36s H s store := ⟨p.attempt,p.target,p.reached,p.pre,n,w,seen_added,⟨2,by omega⟩⟩
      refine ⟨advanceInput w.absorbed,(domain_added w member_added).2,
        windows_added.trans (congrArg (fun st : State => [st]) (before_added.trans answers_added.2.2)),?_⟩
      intro e read_added address_added
      have label_added := native_arithmetic_read_site69 s store cut tape sigma guard_added precheck_added
        c2width_added safe_added q e read_added address_added
      exact label_added.trans (by
        simp only [arithPointSite36s,q,arithmeticOperandSite69,zero_added,ite_true,row_added]
        congr 2 <;> omega)
  · rw [if_neg zero_added] at windows_added
    have member_added := List.mem_of_getElem? p.seen
    have absorbed_added := (row_chain_answers35 s.publicInput H 15 _ _ chain_added p.z member_added).1
    let q : ArithPoint36s H s store := {p with phase := ⟨0,by omega⟩}
    refine ⟨semanticAbsorbAddress p.z.before p.z.row p.z.tag p.z.payload,(domain_added p.z member_added).1,
      windows_added.trans (congrArg (fun st : State => [st]) absorbed_added),?_⟩
    intro e read_added address_added
    have label_added := native_arithmetic_read_site69 s store cut tape sigma guard_added precheck_added
      c2width_added safe_added q e read_added address_added
    exact label_added.trans (by simp only [arithPointSite36s,q,arithmeticOperandSite69,zero_added,ite_false])

#print axioms arithmetic_operand_site_pair69
#print axioms arithmetic_operand_read_site69
end PTOP.AspisPrivacyCertificate62
