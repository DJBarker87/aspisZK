import AspisHonestStoredRoots

/-! All three authentication calls and successful full parsing on one typed
stored wire. Roots and slots are constructed from the same total oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.HonestAuthenticationAssembly
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

def fixed {n : Nat} (b : Bytes) (h : b.length = n) : Fin n → Fin 256 :=
  fun i => b[i.val]'(by rw [h]; exact i.isLt)

theorem fixed_bytes {n : Nat} (b : Bytes) (h : b.length = n) : List.ofFn (fixed b h) = b := by
  apply List.ext_getElem (by simpa using h.symm)
  intro i h1 h2
  simp only [List.getElem_ofFn, fixed]

theorem root_vector (root : Nat → State) (kind : Fin 3) :
    ![root 0,root 1,root 2] kind = root kind.val := by
  fin_cases kind <;> rfl

theorem leaf_wire (p p' : Parsed) (kind pos : Nat) (h : p.wire = p'.wire) :
    leaf p kind pos = leaf p' kind pos := by
  simp only [leaf,opening,h]

theorem three (H : Bytes → State) (p : Parsed) (q : Fin 22 → Fin 262144)
    (h0 : (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q 0)).2 = true)
    (h1 : (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q 1)).2 = true)
    (h2 : (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMerged p q 2)).2 = true) :
    (AspisV8R19.MemoizedProgramLaw.eval H (AspisOneTx.verifyMergedAll p q)).2 = true := by
  simp only [AspisOneTx.verifyMergedAll, AspisOneTx.mergedPrograms, List.map_cons,
    List.map_nil, OraclePortShortCircuit.short, eval_bind,
    h0,h1,h2,AspisV8R19.MemoizedProgramLaw.eval,ite_true]

#print axioms three
#print axioms fixed_bytes
#print axioms root_vector
#print axioms leaf_wire
end AspisRefine.HonestAuthenticationAssembly
