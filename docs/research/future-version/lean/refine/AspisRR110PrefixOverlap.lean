import AspisRR103ChainInjection

/-! Off the existing Coll, a squeeze coordinate belongs to only one framed
non-advance chain and one offset. This is a logged-chain lemma. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round110
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open Round102

private theorem advance_injective (s t : State)
    (eq : Fixed.advanceInput s = Fixed.advanceInput t) : s = t := by
  have h := congrArg (fun xs : Bytes => xs.take 32) eq
  have byteEq : bytes s = bytes t := by simpa [Fixed.advanceInput,bytes_length] using h
  exact List.ofFn_injective byteEq

/-- No two distinct framed chains can share a squeeze input in a clean
containing log. The receipt premises are deterministic logged branches. -/
theorem chain_overlap_prefix {O : Type} (H : Bytes → State)
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (consistent : ∀ av ∈ v.1, av.2 = H av.1)
    (budget : firstReads emptyTable v.1 ≤ Q)
    (noColl : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    (x y : AspisRR.Public) (a b : Bytes) (ka kb : Round84.Kind)
    (fa : Round84.Frame x ka a) (fb : Round84.Frame y kb b)
    (na : ka ≠ .advance) (nb : kb ≠ .advance)
    (ra : Read v.1 a) (rb : Read v.1 b)
    (i j : Nat) (hi : i < 8) (hj : j < 8)
    (sa : ∀ n, n < i → Read v.1 (Fixed.advanceInput (chainState H a n)))
    (sb : ∀ n, n < j → Read v.1 (Fixed.advanceInput (chainState H b n)))
    (same : Fixed.challengeInput (chainState H a i) =
      Fixed.challengeInput (chainState H b j)) : a = b ∧ i = j := by
  have inj := AllAddressCollisionTrace.outputs_injective iv
    BinRawByteCollisionTargets.pred H v.1 Q consistent budget noColl
  have equalInput : ∀ u w, Read v.1 u → Read v.1 w → H u = H w → u = w := by
    intro u w ru rw eq
    by_contra ne
    exact inj u w ru rw ne eq
  have advanceFrame (s : State) : Round84.Frame y .advance (Fixed.advanceInput s) :=
    Round84.Frame.advance s
  have descend : ∀ m n, m ≤ i → n ≤ j →
      chainState H a m = chainState H b n → a = b ∧ m = n := by
    intro m
    induction m with
    | zero =>
      intro n hm hn eq
      cases n with
      | zero => exact ⟨equalInput a b ra rb eq,rfl⟩
      | succ n =>
        have input := equalInput a _ ra (sb n (by omega)) eq
        exact False.elim ((Round84.frames_separate fa
          (Round84.Frame.advance (chainState H b n)) na) input)
    | succ m ih =>
      intro n hm hn eq
      cases n with
      | zero =>
        have input := equalInput b _ rb (sa m (by omega)) eq.symm
        exact False.elim ((Round84.frames_separate fb
          (Round84.Frame.advance (chainState H a m)) nb) input)
      | succ n =>
        have input := equalInput _ _ (sa m (by omega)) (sb n (by omega)) eq
        obtain ⟨ab,mn⟩ := ih n (by omega) (by omega) (advance_injective _ _ input)
        exact ⟨ab,congrArg Nat.succ mn⟩
  exact descend i j (le_refl _) (le_refl _) ((squeeze_eq_iff _ _).mp same)

#print axioms chain_overlap_prefix
end AspisRR.Round110
end
