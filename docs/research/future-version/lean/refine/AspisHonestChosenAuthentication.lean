import AspisHonestMergedWire
import AspisHonestOpeningConstruction

/-! Specialize authentication to the already constructed C1/C2 words and V.
Full stored-parser, causal transcript and oracle joins remain separate. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestChosenAuthentication
open AspisR1 AspisWideTower
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.MemoizedProgramLaw
open HonestPackedOpenings HonestMergedWire

def wordIndex (i : Nat) (j : Fin 4) : Fin 1048576 :=
  ⟨4*(i%262144)+j.val, by have := Nat.mod_lt i (by omega : 0<262144); omega⟩

def foldedIndex (i : Nat) (j : Fin 4) : Fin 262144 :=
  ⟨4*(i%65536)+j.val, by have := Nat.mod_lt i (by omega : 0<65536); omega⟩

def c1 (d : HonestSpend.Data) (i : Nat) : MixedLeafEncoding.C1 :=
  fun j => HonestCommittedWords.c1 d rowEquiv (wordIndex i j)

def c2 (d : HonestSpend.Data) (i : Nat) : MixedLeafEncoding.C2 :=
  fun j => HonestCommittedWords.c2 d rowEquiv (wordIndex i j)

def folded (d : HonestSpend.Data) (gamma alpha0 : WideExact) (i : Nat) : FoldedLeafCodec.Folded :=
  fun j => HonestOpeningFolds.V (HonestOpeningConstruction.coeffs d) gamma alpha0 (foldedIndex i j)

theorem wordIndex_read (i : Fin 262144) (j : Fin 4) :
    (wordIndex i.val j).val = 4*i.val+j.val := by
  simp only [wordIndex, Nat.mod_eq_of_lt i.isLt]

theorem foldedIndex_read (i : Fin 65536) (j : Fin 4) :
    (foldedIndex i.val j).val = 4*i.val+j.val := by
  simp only [foldedIndex, Nat.mod_eq_of_lt i.isLt]

/-- Authentication of the actual constructed words, all three unchanged
verifyMerged calls and their short-circuit composition, with no premises. -/
theorem chosen_authentication (H : Bytes → State) (d : HonestSpend.Data)
    (gamma alpha0 : WideExact) (s : Nat → Nat → State)
    (header : Fin 16 → Fin 256) (gap : Fin 7703 → Fin 256) (polys : Fin 2272 → Fin 256)
    (before : Fin 2 → Bytes) (frame : Fin 5 → Fin 256) (after : List Bytes)
    (certificate : Bytes) :
    let roots := fun kind => HonestSparseTree.layer H
      (fun i => H (preimage (c1 d) (c2 d) (folded d gamma alpha0) s kind i)) 18 0
    ∃ n0 n1 n2 : Bytes,
      n0.length = 32*296 ∧ n1.length = 32*296 ∧ n2.length = 32*254 ∧
      let p : OraclePortCompactDraft.Parsed :=
        ⟨wire (front (roots 0) (roots 2) header gap polys)
          (region (c1 d) (c2 d) (folded d gamma alpha0) s) n0 n1 n2 certificate,
          semantic (roots 1) before frame after⟩
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged p HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll p HonestMergedOrder.queries)).2 = true :=
  authenticated H (c1 d) (c2 d) (folded d gamma alpha0) s header gap polys before frame after certificate

#print axioms wordIndex_read
#print axioms foldedIndex_read
#print axioms chosen_authentication
end AspisRefine.HonestChosenAuthentication
