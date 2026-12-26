import b3model.Spend

noncomputable section
namespace V2Model.B3
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def PairLeafB3.hash (p : PairLeafB3) :=
  pairHash p.secondOccupied p.firstCommitment p.secondCommitment

def output (s : Statement) : PairLeafB3 :=
  if s.transfer then ⟨s.recipient,s.change,true⟩ else ⟨s.change,zeroDigest24,false⟩

theorem outputHash {D : Geometry M F G} {s : Statement} {a : Witness M}
    (h : Valid (baseB3 s D) a) : rowDigest a 539 0 = (output s).hash := by
  have block := node_block_spec D a h 33 (by decide) (by unfold node; decide)
  change rowDigest a 539 0 = compress 33 (occ s a 33) (rowDigest a 540 0) (rowDigest a 528 10) at block
  rw [block]
  cases ht : s.transfer with
  | true =>
    have l : rowDigest a 540 0 = rowDigest a 459 0 := funext fun i =>
      (connectedM D a h 17 ht i.val i.isLt i.isLt).symm
    have r : rowDigest a 528 10 = rowDigest a 507 0 := funext fun i =>
      (connectedM D a h 19 ht i.val i.isLt i.isLt).symm
    rw [l,r,pin_recipient D a h ht,pin_change D a h]
    simp only [output,occ,outputBit,ht,↓reduceIte]
    rfl
  | false =>
    have l : rowDigest a 540 0 = rowDigest a 507 0 := funext fun i =>
      (connectedM D a h 18 (by change (!s.transfer) = true; rw [ht]; rfl) i.val i.isLt i.isLt).symm
    have r : rowDigest a 528 10 = zeroDigest24 := by
      funext i
      have init := initial_zero_eq D a h 33 (by decide) (10+i.val) (by omega)
      simp [initialB3,node,ht,suffixB3,cell_ordered_eq_lift,
        show 10+i.val ≠ 22 by omega, show 10+i.val ≠ 23 by omega] at init
      exact liftM24_injective (init.trans (map_zero liftM24Hom).symm)
    rw [l,r,pin_change D a h]
    simp only [output,occ,outputBit,ht]
    rfl

/-- The reduction supplies the note opening alongside each pair. -/
structure Child where
  pair : PairLeafB3
  slot : Bool
  owner : Digest24
  value : Fin (2^30)
  asset : M24
  salt : Digest24
  enabled : slot = true → pair.secondOccupied = true
  computed : pair.selectedCommitment slot =
    modelPoseidon24Ops.noteCommitment owner value.val asset salt

def PairLeafCR (p : Child × Child) : Prop :=
  p.1.pair ≠ p.2.pair ∧ p.1.pair.hash = p.2.pair.hash

def PairLeafZeroPreimage (p : Child) : Prop := p.pair.hash = zeroDigest24

def extracted {p : PublicPayment24} {w : SpendWitnessB3} (h : Spend p w) : Child :=
  ⟨w.pair,(w.path 0).1,modelPoseidon24Ops.ownerKey w.sk,w.inputValue,p.assetId,w.salt,
    h.1.slotSpendable,h.1.pairSelectedEq⟩

def historical : Option Child → Digest24
  | none => zeroDigest24
  | some c => c.pair.hash

theorem pairLevel {p : PublicPayment24} {w : SpendWitnessB3} (h : Spend p w) :
    fold w.pair.secondOccupied (inputCommitmentB3 modelPoseidon24Ops p w) 1
      (fun _ => w.path 0) = (extracted h).pair.hash := by
  rw [← h.1.pairSelectedEq]
  change merkleStep (pairHash w.pair.secondOccupied) _ (w.path 0).1 (w.path 0).2 = w.pair.hash
  rw [h.1.pairSiblingEq]
  cases e : (w.path 0).1 <;> rfl

theorem identify {p : PublicPayment24} {w : SpendWitnessB3} (h : Spend p w)
    (past : Option Child) (same : (extracted h).pair.hash = historical past) :
    PairLeafZeroPreimage (extracted h) ∨
    ∃ c, past = some c ∧ (PairLeafCR (extracted h,c) ∨
      (w.pair = c.pair ∧ ((w.path 0).1 = true → c.pair.secondOccupied = true) ∧
       c.pair.selectedCommitment (w.path 0).1 = inputCommitmentB3 modelPoseidon24Ops p w)) := by
  cases past with
  | none => exact .inl same
  | some c =>
    refine .inr ⟨c,rfl,?_⟩
    by_cases e : w.pair = c.pair
    · exact .inr ⟨e,e ▸ h.1.slotSpendable,by rw [← e]; exact h.1.pairSelectedEq⟩
    · exact .inl ⟨e,same⟩

#print axioms outputHash
#print axioms pairLevel
#print axioms identify
end V2Model.B3
