import AspisRR77ChainBinding

/-! Round 219, item 1 (address level): an honest frame determines the call's first root.

Round 77's `chain_binding` compares two equally phased chains whose states at phase `n` are equal
and concludes equal public bytes (and equal tag from row 55) unless the all-address collision
`Coll` holds.  The first root of the chain is a field of the init frame
(`Fixed.semanticStartAddress x c1`) and was not part of its conclusion.  `chain_binding_root` adds
it: equal states at one phase force equal first roots, unless `Coll`.

This is the binding half of the faithful-decode statement.  It is a statement about two chains of
the same trace (`ChainAt`); it does not decode anything and does not mention `decFinal`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round219
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 AspisRR.Round77

/-- The init frame determines the first root. -/
theorem start_root (x y : Public) (a b : State)
    (eq : Fixed.semanticStartAddress x a = Fixed.semanticStartAddress y b) : a = b := by
  have hp := start_public x y a b eq
  simp only [Fixed.semanticStartAddress, RawTranscriptFrameBytes.publicInit] at eq
  rw [hp] at eq
  have e := List.append_cancel_left eq
  exact List.ofFn_injective e

/-- `chain_binding` with the first roots in the conclusion. -/
theorem chain_binding_root {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : Public) (L R : List (Bytes × State))
    (leftMem : ∀ a ∈ L, a ∈ v.1) (rightMem : ∀ a ∈ R, a ∈ v.1)
    (c1 c2 : State) (p q : Nat → Bytes) (n j k : Nat) (s t : State)
    (hn : n ≤ 64) (leftChain : ChainAt x L c1 p n j s)
    (rightChain : ChainAt y R c2 q n k t) (same : s = t) :
    (x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n → x.tag = y.tag)) ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases coll : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr coll
  left
  have inject (a b : Bytes) (u w : State)
      (ha : (a,u) ∈ L) (hb : (b,w) ∈ R) (eq : u = w) : a = b := by
    have va : u = H a := consistent (a,u) (leftMem _ ha)
    have vb : w = H b := consistent (b,w) (rightMem _ hb)
    have ea : (a,H a) ∈ v.1 := by simpa [va] using leftMem _ ha
    have eb : (b,H b) ∈ v.1 := by simpa [vb] using rightMem _ hb
    exact (Round50.recorded_equal_or_collision iv Q H v consistent budget
      a b ea eb (va.symm.trans (eq.trans vb))).resolve_right coll
  induction leftChain generalizing k t with
  | start j s read =>
    cases rightChain with
    | start k t other =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? other) same
      exact ⟨start_public x y c1 c2 eq, start_root x y c1 c2 eq, by omega⟩
  | step n j a s u prior earlier bound read ih =>
    cases rightChain with
    | step n k b t w other earlierR boundR readR =>
      have eq := inject _ _ _ _ (List.mem_of_getElem? read) (List.mem_of_getElem? readR) same
      have prev := producing_predecessor x y c1 c2 s t p q (n+1) (by omega) eq
      have past := ih k t (by omega) other prev
      refine ⟨past.1, past.2.1, ?_⟩
      intro hn
      by_cases atTag : n+1 = 55
      · rw [atTag] at eq
        exact reseed_tag x y c1 c2 s t p q eq
      · exact past.2.2 (by omega)
    | resume32 n k b t w other selectedR earlierR readR => omega
  | resume32 n j k s t prior selected earlier read ih => omega

#print axioms start_root
#print axioms chain_binding_root
end AspisRR.Round219
end
