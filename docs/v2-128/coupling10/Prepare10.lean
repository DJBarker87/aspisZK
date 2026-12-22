import Bits10

noncomputable section
namespace V2.Coupling.R3.Prepare
open Sound Sound.IOP Payment ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

-- carry_set on entry to iteration j in IncrementalMerkleTree24::append_one.
def setBefore (n : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => setBefore n j || !(n.testBit j)

theorem loop (n j : ℕ) (h : j ≤ 20) :
    setBefore n j = true ↔ carryOf n < j := by
  obtain ⟨_,lo,atC⟩ := carryOf_spec n
  induction j with
  | zero => simp [setBefore]
  | succ j ih =>
    rw [setBefore,Bool.or_eq_true,ih (by omega),Bool.not_eq_true']
    rcases lt_trichotomy j (carryOf n) with lt|eq|gt
    · simp [lo j lt]; omega
    · subst j; simp [atC (by omega)]
    · exact iff_of_true (.inl gt) (by omega)

def entry (n : ℕ) (old path : ℕ → Payment.Digest) (j : ℕ) :=
  if setBefore n j then old j else if n.testBit j then emptyAt j else path j

theorem prepared (u : Payment.Public)
    (pool : u.pool ≠ 0) (domain : u.domain ≠ 0)
    (fee : u.fee.val < 2^30) (pay : u.fee = 0 ↔ u.payout = 0)
    (withdraw : u.transfer = false → 0 < u.amount.val ∧ u.amount.val < 2^30 ∧ u.destination ≠ 0)
    (lp : u.livePool = u.pool) (ld : u.liveDomain = u.domain)
    (seq : u.sequenceNumber = u.appendIndex)
    (lt : u.appendIndex < 2^20) (next : u.next = u.appendIndex + 1)
    (old : canonicalTree u.appendIndex u.current u.frontier)
    (path : ℕ → Payment.Digest) (out : ∀ j < 20,
      u.after j = entry u.appendIndex u.frontier path j) :
    validPublic u := by
  obtain ⟨_,lo,atC⟩ := carryOf_spec u.appendIndex
  refine ⟨⟨pool,domain,fee,pay,withdraw⟩,⟨lp,ld,seq,lt,next,?_⟩,old,?_,?_,?_⟩
  · intro j hj ne
    change j ≠ carryOf u.appendIndex at ne
    change u.after j = if j < carryOf u.appendIndex ∨ u.appendIndex.testBit j = false then emptyAt j else u.frontier j
    rw [out j hj,entry]
    rcases lt_or_gt_of_ne ne with l|g
    · rw [ite_eq_right (mt (loop _ _ hj.le).mp (by omega)),ite_eq_left (lo j l)]
      exact (ite_eq_left (Or.inl l)).symm
    · rw [ite_eq_left ((loop _ _ hj.le).mpr g)]
      split
      next h => exact old.2.2 j hj (h.resolve_left (not_lt.mpr g.le))
      · rfl
  · omega
  · omega
  · intro j hj absent
    rw [next] at absent
    rw [out j hj,entry]
    rcases lt_trichotomy j (carryOf u.appendIndex) with l|eq|g
    · rw [ite_eq_right (mt (loop _ _ hj.le).mp (by omega)),ite_eq_left (lo j l)]
    · subst j
      rw [succ_testBit_eq_carry lo (atC hj)] at absent
      contradiction
    · rw [ite_eq_left ((loop _ _ hj.le).mpr g)]
      rw [succ_testBit_gt_carry lo (atC (by omega)) g] at absent
      exact old.2.2 j hj absent

theorem amounts (s : Statement) (input paid change : ℕ)
    (sum : paid + change + s.fee.val = input) (lt : input < 2^30) :
    let rest := input - paid
    let z : State := fun i => if i = 0 then input else if i = 1 then paid else rest
    let y : State := fun i => if i = 0 then rest else change
    rest < 2^30 ∧ conservation s z y 33 = 0 ∧ conservation s z y 34 = 0 := by
  have h : (input : F) = (paid : F) + ((input - paid : ℕ) : F) := by
    rw [← Nat.cast_add]; exact congrArg (Nat.cast : ℕ → F) (show input = paid + (input - paid) by omega)
  have g : ((input - paid : ℕ) : F) = (change : F) + algebraMap M F s.fee := by
    rw [show input - paid = change + s.fee.val by omega,Nat.cast_add]
    congr 1
    rw [← map_natCast (algebraMap M F),ZMod.natCast_zmod_val]
  exact ⟨by omega,show (input : F) - paid - ((input-paid : ℕ) : F) = 0 by linear_combination h,
    show ((input-paid : ℕ) : F) - change - algebraMap M F s.fee = 0 by linear_combination g⟩

#print axioms loop
#print axioms prepared
#print axioms amounts
end V2.Coupling.R3.Prepare
