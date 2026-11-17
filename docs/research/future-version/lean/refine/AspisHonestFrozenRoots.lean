import AspisHonestStoredAuthentication

/-! A named transparent root computation. Consumers keep this definition
locally opaque while composing already-proved root and authentication facts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestFrozenRoots
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisR1
open MixedLeafEncoding FoldedLeafCodec HonestPackedOpenings

def roots (H : Bytes → State) (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State) : Nat → State :=
  fun kind => HonestSparseTree.layer H (fun i => H (preimage c1 c2 v s kind i)) 18 0

theorem authenticated (H : Bytes → State) (p : SemanticPrefixCodec.Full)
    (o : SelectedOpeningData.Payloads) (c1 : Nat → C1) (c2 : Nat → C2)
    (v : Nat → Folded) (s : Nat → Nat → State) (pairs : Fin 6 → HonestCertificate.Pair) :
    let root := roots H c1 c2 v s
    ∃ (n0 n1 : Fin (32*296) → Fin 256) (n2 : Fin (32*254) → Fin 256),
      let result := HonestStoredRoots.result (root 0) (root 1) (root 2) p o c1 c2 v s n0 n1 n2 pairs
      AspisOneTx.parseSummed result.wire = some result ∧
      (∀ kind : Fin 3, (eval H (AspisOneTx.verifyMerged result HonestMergedOrder.queries kind.val)).2 = true) ∧
      (eval H (AspisOneTx.verifyMergedAll result HonestMergedOrder.queries)).2 = true := by
  exact HonestStoredAuthentication.authenticated H p o c1 c2 v s pairs

#print axioms authenticated
end AspisRefine.HonestFrozenRoots
