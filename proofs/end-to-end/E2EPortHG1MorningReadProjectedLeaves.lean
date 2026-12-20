import E2EPortHG1MorningZeroRecovery

/-! Compute lane and pair-leaf values on the supplied ordered ledger. -/

set_option autoImplicit false

namespace AspisE2E.PortH.G1.ReadProjectedLeaves

open AspisE2E.UtxoConservation AspisE2E.PortH.G1.ZeroRecovery
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

abbrev Leaf := Fin 8 × DigestM31
abbrev Compress := DigestM31 × DigestM31 → QueryProgram DigestM31

/-- Read the lane of an insertion and its official pair leaf. -/
def projectedLeaf : LedgerEvent → Option Leaf
  | e@(.deposit lane ..) => e.pairLeaf.map fun leaf => (lane, leaf)
  | e@(.terminal lane _) => e.pairLeaf.map fun leaf => (lane, leaf)
  | .checkpoint _ => none

/-- Exact charge for the output conversion. A terminal with no output
pair and a checkpoint make no permutation calls. -/
def leafCharge : LedgerEvent → Nat
  | .deposit .. => 4
  | .checkpoint _ => 0
  | .terminal _ pub =>
      match pub.variant, pub.recipient with
      | .privateTransfer, none => 0
      | _, _ => 1

private def readPair (compress : Compress) (lane : Fin 8)
    (left right : DigestM31) : QueryProgram (Option Leaf) :=
  bind (compress (left, right)) fun leaf => .done (some (lane, leaf))

def readEvent (compress : Compress) : LedgerEvent → QueryProgram (Option Leaf)
  | .deposit lane owner value asset salt =>
      bind (hashNote ⟨owner, value, asset, salt⟩) fun digest =>
        readPair compress lane digest zeroDigest
  | .checkpoint _ => .done none
  | .terminal lane pub =>
      match pub.variant with
      | .privateTransfer =>
          match pub.recipient with
          | none => .done none
          | some recipient => readPair compress lane recipient pub.change
      | .withdrawal => readPair compress lane pub.change zeroDigest

theorem readEvent_spec (compress : Compress)
    (cost : ∀ p, (eval R0P.poseidonPermutation (compress p)).1.length = 1)
    (value : ∀ p, (eval R0P.poseidonPermutation (compress p)).2 = nodeCompress p.1 p.2)
    (e : LedgerEvent) :
    (eval R0P.poseidonPermutation (readEvent compress e)).2 = projectedLeaf e ∧
    (eval R0P.poseidonPermutation (readEvent compress e)).1.length = leafCharge e := by
  cases e with
  | deposit lane owner amount asset salt =>
      simp only [readEvent, readPair, projectedLeaf, LedgerEvent.pairLeaf, leafCharge,
        eval_bind, eval, List.append_nil, List.length_append, hashNote_count, hashNote_value,
        NotePreimage.commit, value, cost, Option.map_some, and_self]
  | checkpoint _ => exact ⟨rfl, rfl⟩
  | terminal lane pub =>
      cases variant : pub.variant
      · cases recipient : pub.recipient <;>
          simp only [readEvent, readPair, projectedLeaf, LedgerEvent.pairLeaf, terminalPairLeaf,
            leafCharge, variant, recipient, eval_bind, eval, value, cost, Option.map_some,
            Option.map_none, List.append_nil, List.length_nil, and_self]
      · cases recipient : pub.recipient <;>
          simp only [readEvent, readPair, projectedLeaf, LedgerEvent.pairLeaf, terminalPairLeaf,
            leafCharge, variant, recipient, eval_bind, eval, value, cost, Option.map_some,
            List.append_nil, and_self]

theorem leafCharge_le (e : LedgerEvent) :
    leafCharge e ≤ 4 * (projectedLeaf e).toList.length := by
  cases e with
  | deposit => exact Nat.le_refl 4
  | checkpoint => exact Nat.zero_le _
  | terminal lane pub =>
      cases variant : pub.variant <;> cases recipient : pub.recipient <;>
        simp only [leafCharge, projectedLeaf, LedgerEvent.pairLeaf, terminalPairLeaf,
          variant, recipient, Option.map_none, Option.map_some, Option.toList_none,
          Option.toList_some, List.length_nil, List.length_singleton] <;> omega

/-- Read the given order directly. This uses the already supplied ledger
entries and introduces no second insertion-selection pass. -/
def readList (compress : Compress) : List LedgerEvent → QueryProgram (List Leaf)
  | [] => .done []
  | e :: tail =>
      bind (readEvent compress e) fun head =>
        bind (readList compress tail) fun later =>
          .done (head.toList ++ later)

theorem readList_spec (compress : Compress)
    (cost : ∀ p, (eval R0P.poseidonPermutation (compress p)).1.length = 1)
    (value : ∀ p, (eval R0P.poseidonPermutation (compress p)).2 = nodeCompress p.1 p.2)
    (events : List LedgerEvent) :
    let run := eval R0P.poseidonPermutation (readList compress events)
    run.2 = events.filterMap projectedLeaf ∧
      run.1.length = (events.map leafCharge).sum ∧
      run.1.length ≤ 4 * (events.filterMap projectedLeaf).length := by
  induction events with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
  | cons event tail ih =>
      obtain ⟨headValue, headCost⟩ := readEvent_spec compress cost value event
      have headBound := leafCharge_le event
      obtain ⟨tailValue, tailCost, tailBound⟩ := ih
      simp only [readList, eval_bind, eval, List.append_nil, List.length_append, headValue,
        tailValue, headCost, tailCost, List.map_cons, List.sum_cons, List.filterMap_cons]
      cases h : projectedLeaf event <;>
        simp only [h, Option.toList_none, Option.toList_some, List.length_nil, List.length_singleton,
          List.nil_append, List.singleton_append, List.length_cons, Nat.zero_mul, true_and] at headBound ⊢ <;>
        omega

#print axioms readEvent_spec
#print axioms readList_spec

end AspisE2E.PortH.G1.ReadProjectedLeaves
