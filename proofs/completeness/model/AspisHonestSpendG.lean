import AspisHonestSpend
import AspisHonestSpendFeeW16

/-! W1 step 1: an honest withdrawal with the witness's own membership path, input pair, append
index and snapshot frontier.

`DataG` extends the fee data (`Data`, `Fee`, `Values`) with every remaining free part of a
withdrawal: the 24-level path, the input pair leaf (either slot selected, second slot occupied or
empty), the public `nextPairIndex`, the snapshot frontier, the non-carry cells of the next
frontier, the delivery digest, the anchor sequence and the (unused for a withdrawal) recipient
owner and salt. Its four proof fields are exactly the pair clauses of
`InputWitnessCore.Relation` (`valid`, `spendable`, `commitment`, `sibling`); the compiler checks the
same facts before it writes the trace (pair leaf validity and the selected-slot gate in
`pair_trace.rs`/`pair_forest_trace.rs`).

`finishG` places the append outputs: the next root and the carry cell of the next frontier are the
append recurrence; the other next-frontier cells are free (`nextOther`), as in the relation.

`ofSpend` shows the structure covers every withdrawal of the relation: for every `x w` with
`Rspend x w` and `x.variant = .withdrawal`, `statementG (ofSpend x w h hv) = x` and
`witnessG (ofSpend x w h hv) = w`. -/
set_option autoImplicit false
namespace AspisRefine.HonestSpend
open R0P AspisR1 AspisPool.V7PairLeafOccupancy

/-- A withdrawal at any fee, path, pair slot and append index. -/
structure DataG where
  d : Data
  f : Fee
  v : Values f
  path : Fin 24 → Bool × R0P.Digest M31
  pair : PairLeaf M31
  index : Nat
  frontier : Fin 20 → R0P.Digest M31
  nextOther : Fin 20 → R0P.Digest M31
  delivery : Fin 32 → Fin 256
  anchorSeq : Fin (2^64)
  recipientOwner : R0P.Digest M31
  recipientSalt : R0P.Digest M31
  valid : pair.Valid
  spendable : pair.SelectedSlotIsSpendable (path 0).1
  selected : pair.selectedCommitment (path 0).1 = inputCommitmentF d f v
  sibling : (path 0).2 = if (path 0).1 then pair.firstCommitment else pair.secondCommitment

/-- The append outputs; non-carry next-frontier cells are kept from `p`. -/
def finishG (p : Public M31) (pair : R0P.Digest M31) : Public M31 :=
  { p with nextRoot := AppendPath.pathPrefix p pair 20
           nextFrontier := fun level =>
             if level.val = digestCarry p.nextPairIndex then
               AppendPath.pathPrefix p pair level.val
             else p.nextFrontier level }

theorem finishG_binding (p : Public M31) (pair : R0P.Digest M31)
    (hp : SpendRelation.outputPair p = some pair) :
    SpendRelation.AppendBinding (finishG p pair) := by
  refine ⟨pair, ?_, ?_, ?_⟩
  · simpa only [SpendRelation.outputPair, finishG] using hp
  · exact HonestAppend.pathPrefix_congr p (finishG p pair) rfl rfl pair 20
  · intro hc
    change (if digestCarry p.nextPairIndex = digestCarry p.nextPairIndex then _ else _) = _
    rw [if_pos rfl]
    exact HonestAppend.pathPrefix_congr p (finishG p pair) rfl rfl pair _

section general
variable (g : DataG)

def DataG.input : R0P.Digest M31 := inputCommitmentF g.d g.f g.v

def seedG : Public M31 where
  variant := .withdrawal
  anchor := merkleRoot (inputCommitmentF g.d g.f g.v) g.path
  nullifier := nullifierHash g.d.sk g.d.salt
  assetId := g.d.asset
  recipient := none
  change := changeF g.d g.f g.v
  withdrawalAmount := some (g.v.output : M31)
  nextPairIndex := g.index
  snapshotFrontier := g.frontier
  nextRoot := fun _ => 0
  nextFrontier := g.nextOther
  pool := g.d.pool.val
  deploymentDomain := g.d.domain.val
  destination := some g.d.destination.val
  fee_amount := ⟨g.f.amount, by have := g.f.lt; omega⟩
  fee_payout_token_account := g.f.payout
  delivery_digest := g.delivery
  anchor_sequence := g.anchorSeq

def statementG : Public M31 := finishG (seedG g) (outputPairF g.d g.f g.v)

def witnessG : SpendRelation.Wspend where
  inputValue := ⟨g.v.input, g.v.input_lt⟩
  outputValue := ⟨g.v.output, g.v.output_lt⟩
  changeValue := ⟨g.v.change, g.v.change_lt⟩
  sk := g.d.sk
  salt := g.d.salt
  path := g.path
  pair := g.pair
  recipientOwner := g.recipientOwner
  recipientSalt := g.recipientSalt
  changeOwner := g.d.changeOwner
  changeSalt := g.d.changeSalt

theorem statementG_variant : (statementG g).variant = .withdrawal := rfl
theorem statementG_index : (statementG g).nextPairIndex = g.index := rfl
theorem statementG_frontier : (statementG g).snapshotFrontier = g.frontier := rfl
theorem statementG_fee : (statementG g).fee_amount.val = g.f.amount := rfl

theorem public_canonicalG : PublicOptionShape.canonical (statementG g) := by
  have hne := natCast_ne_zero g.v.output g.v.output_pos g.v.output_lt
  unfold PublicOptionShape.canonical
  dsimp only [statementG, finishG, seedG, PublicOptionShape.bindingLengths,
    PublicOptionShape.feeCanonical]
  refine ⟨rfl, rfl, ?_, rfl, ⟨g.d.pool.property, g.d.domain.property, ?_⟩, g.f.lt, g.f.canon⟩
  · intro h
    exact hne (Option.some.inj h)
  · intro x hx
    cases hx
    exact g.d.destination.property

theorem input_relationG :
    InputWitnessCore.Relation (statementG g) ((witnessG g).inputValue.val : M31)
      (witnessG g).sk (witnessG g).salt (witnessG g).path (witnessG g).pair :=
  ⟨g.valid, g.spendable, g.selected, g.sibling, rfl, rfl⟩

theorem public_appendG : SpendRelation.AppendBinding (statementG g) :=
  finishG_binding (seedG g) (outputPairF g.d g.f g.v) rfl

/-- The unchanged spend predicate for every general honest withdrawal. -/
theorem honest_public_spendG : SpendRelation.Rspend (statementG g) (witnessG g) :=
  ⟨public_canonicalG g, input_relationG g, g.v.cons, rfl, rfl, public_appendG g⟩

end general

/-! ### Every withdrawal of the relation is a `DataG` -/

theorem canonical_withdrawal (x : Public M31) (hc : PublicOptionShape.canonical x)
    (hv : x.variant = .withdrawal) :
    x.recipient.isNone = true ∧ x.withdrawalAmount.isSome = true ∧ x.withdrawalAmount ≠ some 0 ∧
      x.destination.isSome = true ∧ PublicOptionShape.bindingLengths x ∧
      PublicOptionShape.feeCanonical x := by
  unfold PublicOptionShape.canonical at hc
  rw [hv] at hc
  exact hc

theorem amount_withdrawal (x : Public M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .withdrawal) :
    x.withdrawalAmount = some (w.outputValue.val : M31) := by
  have ho := h.2.2.2.2.1
  unfold SpendRelation.variantOutput at ho
  rw [hv] at ho
  exact ho

theorem output_pos_of (x : Public M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .withdrawal) : 0 < w.outputValue.val := by
  have hc := canonical_withdrawal x h.1 hv
  have ha := amount_withdrawal x w h hv
  apply Nat.pos_of_ne_zero
  intro h0
  apply hc.2.2.1
  rw [ha, h0, Nat.cast_zero]

/-- The general data of a relation withdrawal. -/
def ofSpend (x : Public M31) (w : SpendRelation.Wspend) (h : SpendRelation.Rspend x w)
    (hv : x.variant = .withdrawal) : DataG :=
  have hc := canonical_withdrawal x h.1 hv
  { d := { asset := x.assetId, sk := w.sk, salt := w.salt,
           changeOwner := w.changeOwner, changeSalt := w.changeSalt,
           pool := ⟨x.pool, hc.2.2.2.2.1.1⟩,
           domain := ⟨x.deploymentDomain, hc.2.2.2.2.1.2.1⟩,
           destination := ⟨x.destination.get hc.2.2.2.1,
             hc.2.2.2.2.1.2.2 _ (Option.some_get hc.2.2.2.1).symm⟩ }
    f := ⟨x.fee_amount.val, x.fee_payout_token_account, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
    v := ⟨w.inputValue.val, w.outputValue.val, w.changeValue.val, w.inputValue.isLt,
      output_pos_of x w h hv, h.2.2.1⟩
    path := w.path
    pair := w.pair
    index := x.nextPairIndex
    frontier := x.snapshotFrontier
    nextOther := x.nextFrontier
    delivery := x.delivery_digest
    anchorSeq := x.anchor_sequence
    recipientOwner := w.recipientOwner
    recipientSalt := w.recipientSalt
    valid := h.2.1.valid
    spendable := h.2.1.spendable
    selected := h.2.1.commitment
    sibling := h.2.1.sibling }

theorem witnessG_ofSpend (x : Public M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .withdrawal) :
    witnessG (ofSpend x w h hv) = w := rfl

/-- Field-wise equality of publics (no field is reduced). -/
theorem public_ext (p q : Public M31) (h1 : p.variant = q.variant) (h2 : p.anchor = q.anchor)
    (h3 : p.nullifier = q.nullifier) (h4 : p.assetId = q.assetId) (h5 : p.recipient = q.recipient)
    (h6 : p.change = q.change) (h7 : p.withdrawalAmount = q.withdrawalAmount)
    (h8 : p.nextPairIndex = q.nextPairIndex) (h9 : p.snapshotFrontier = q.snapshotFrontier)
    (h10 : p.nextRoot = q.nextRoot) (h11 : p.nextFrontier = q.nextFrontier) (h12 : p.pool = q.pool)
    (h13 : p.deploymentDomain = q.deploymentDomain) (h14 : p.destination = q.destination)
    (h15 : p.fee_amount = q.fee_amount)
    (h16 : p.fee_payout_token_account = q.fee_payout_token_account)
    (h17 : p.delivery_digest = q.delivery_digest) (h18 : p.anchor_sequence = q.anchor_sequence) :
    p = q := by
  cases p
  cases q
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  rfl

theorem statementG_ofSpend (x : Public M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .withdrawal) :
    statementG (ofSpend x w h hv) = x := by
  have hc := canonical_withdrawal x h.1 hv
  have ha := amount_withdrawal x w h hv
  have hrel := h.2.1
  have hch : x.change = SpendRelation.changeCommitment x w := h.2.2.2.1
  obtain ⟨pair, hpair, hroot, hcarry⟩ := h.2.2.2.2.2
  have hop : SpendRelation.outputPair x = some (nodeCompress x.change (fun _ => 0)) := by
    unfold SpendRelation.outputPair
    rw [hv]
  rw [hop] at hpair
  cases Option.some.inj hpair
  have hrec : x.recipient = none := Option.isNone_iff_eq_none.mp hc.1
  have hdest : some (x.destination.get hc.2.2.2.1) = x.destination := Option.some_get _
  have hout : outputPairF (ofSpend x w h hv).d (ofSpend x w h hv).f (ofSpend x w h hv).v =
      nodeCompress x.change (fun _ => 0) := by
    unfold outputPairF
    rw [hch]
    rfl
  have hpp : ∀ n, AppendPath.pathPrefix (seedG (ofSpend x w h hv))
      (outputPairF (ofSpend x w h hv).d (ofSpend x w h hv).f (ofSpend x w h hv).v) n =
      AppendPath.pathPrefix x (nodeCompress x.change (fun _ => 0)) n := by
    intro n
    rw [hout]
    exact HonestAppend.pathPrefix_congr (seedG (ofSpend x w h hv)) x rfl rfl _ n
  apply public_ext
  · exact hv.symm
  · exact hrel.membership.symm
  · exact hrel.nullifier.symm
  · rfl
  · exact hrec.symm
  · exact hch.symm
  · exact ha.symm
  · rfl
  · rfl
  · exact (hpp 20).trans hroot.symm
  · funext level
    change (if level.val = digestCarry x.nextPairIndex then
        AppendPath.pathPrefix (seedG (ofSpend x w h hv))
          (outputPairF (ofSpend x w h hv).d (ofSpend x w h hv).f (ofSpend x w h hv).v) level.val
      else x.nextFrontier level) = x.nextFrontier level
    split_ifs with hl
    · rw [hpp]
      cases level with
      | mk lv hlv =>
        simp only at hl ⊢
        subst hl
        exact (hcarry hlv).symm
    · rfl
  · rfl
  · rfl
  · exact hdest
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms finishG_binding
#print axioms public_canonicalG
#print axioms input_relationG
#print axioms honest_public_spendG
#print axioms ofSpend
#print axioms witnessG_ofSpend
#print axioms statementG_ofSpend
end AspisRefine.HonestSpend
