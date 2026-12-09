import AspisHonestWalletHonest

/-! W1 for private transfers, step 1: the transfer analogue of `DataG`/`ofSpend`.

`DataT` is `DataG` with the recipient note in use: the recipient owner and salt are the
recipient's (the user's choice of recipient and amount `v.output`); the recipient commitment is
`noteCommitment recipientOwner v.output asset recipientSalt` (`SpendRelation.recipientCommitment`)
and the output pair is `nodeCompress recipient change` (`SpendRelation.outputPair`, the
`two_outputs(recipient, change)` leaf of `pair_forest_trace.rs:331-333`). `d.destination` is not
read for a transfer (the public carries none).

`ofSpendT x w h hv` takes the wallet premise `HonestWallet.WalletHonest x w`, not bare `Rspend`:
`Values` needs a positive output, which `Rspend` does not give for a transfer (canonical transfers
carry no amount); the wallet refuses a zero recipient value (`spend.rs:36`,
`pair_forest_trace.rs:661`). `statementT_ofSpend`/`witnessT_ofSpend` show that `DataT` covers
every wallet-honest transfer.

`wallet_honestT`/`wallet_honestG`: the wallet-built statement is `WalletHonest` once the two
output salts have a nonzero limb 7 and the deployment constants are nonzero. `wallet_saltsT`:
for every user choice, `SentinelSalt` for the recipient and the change gives salts making the
statement wallet-honest (the only gap is `SentinelSalt` itself, see AspisHonestWalletHonest). -/
set_option autoImplicit false
namespace AspisRefine.HonestSpend
open R0P AspisR1 AspisPool.V7PairLeafOccupancy

/-- A private transfer at any fee, path, pair slot and append index. -/
structure DataT where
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

section transfer
variable (g : DataT)

def recipientT : R0P.Digest M31 :=
  noteCommitment g.recipientOwner (g.v.output : M31) g.d.asset g.recipientSalt

def outputPairT : R0P.Digest M31 := nodeCompress (recipientT g) (changeF g.d g.f g.v)

def seedT : Public M31 where
  variant := .privateTransfer
  anchor := merkleRoot (inputCommitmentF g.d g.f g.v) g.path
  nullifier := nullifierHash g.d.sk g.d.salt
  assetId := g.d.asset
  recipient := some (recipientT g)
  change := changeF g.d g.f g.v
  withdrawalAmount := none
  nextPairIndex := g.index
  snapshotFrontier := g.frontier
  nextRoot := fun _ => 0
  nextFrontier := g.nextOther
  pool := g.d.pool.val
  deploymentDomain := g.d.domain.val
  destination := none
  fee_amount := ⟨g.f.amount, by have := g.f.lt; omega⟩
  fee_payout_token_account := g.f.payout
  delivery_digest := g.delivery
  anchor_sequence := g.anchorSeq

def statementT : Public M31 := finishG (seedT g) (outputPairT g)

def witnessT : SpendRelation.Wspend where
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

theorem statementT_variant : (statementT g).variant = .privateTransfer := rfl
theorem statementT_index : (statementT g).nextPairIndex = g.index := rfl
theorem statementT_frontier : (statementT g).snapshotFrontier = g.frontier := rfl
theorem statementT_fee : (statementT g).fee_amount.val = g.f.amount := rfl
theorem statementT_recipient : (statementT g).recipient = some (recipientT g) := rfl
theorem statementT_change : (statementT g).change = changeF g.d g.f g.v := rfl

theorem public_canonicalT : PublicOptionShape.canonical (statementT g) := by
  unfold PublicOptionShape.canonical
  dsimp only [statementT, finishG, seedT, PublicOptionShape.bindingLengths,
    PublicOptionShape.feeCanonical]
  refine ⟨rfl, rfl, rfl, ⟨g.d.pool.property, g.d.domain.property, ?_⟩, g.f.lt, g.f.canon⟩
  intro x hx
  cases hx

theorem input_relationT :
    InputWitnessCore.Relation (statementT g) ((witnessT g).inputValue.val : M31)
      (witnessT g).sk (witnessT g).salt (witnessT g).path (witnessT g).pair :=
  ⟨g.valid, g.spendable, g.selected, g.sibling, rfl, rfl⟩

theorem public_appendT : SpendRelation.AppendBinding (statementT g) :=
  finishG_binding (seedT g) (outputPairT g) rfl

theorem outputPairT_eq : SpendRelation.outputPair (statementT g) = some (outputPairT g) := rfl

/-- The unchanged spend predicate for every general honest transfer. -/
theorem honest_public_spendT : SpendRelation.Rspend (statementT g) (witnessT g) :=
  ⟨public_canonicalT g, input_relationT g, g.v.cons, rfl, rfl, public_appendT g⟩

/-- The wallet-built transfer is wallet-honest once both output commitments pass
`accepted_commitment` and the deployment constants are nonzero. -/
theorem wallet_honestT (hr : recipientT g 7 ≠ 0) (hc : changeF g.d g.f g.v 7 ≠ 0)
    (hpool : g.d.pool.val ≠ HonestWallet.zero32) (hdom : g.d.domain.val ≠ HonestWallet.zero32) :
    HonestWallet.WalletHonest (statementT g) (witnessT g) := by
  have hin : 0 < g.v.input := by have := g.v.cons; have := g.v.output_pos; omega
  refine ⟨honest_public_spendT g, hin, fun _ => g.v.output_pos, ?_, hc, hpool, hdom, ?_⟩
  · intro r hr'
    cases Option.some.inj hr'
    exact hr
  · intro x hx
    cases hx

end transfer

/-- The same for a withdrawal (`DataG`). -/
theorem wallet_honestG (g : DataG) (hc : changeF g.d g.f g.v 7 ≠ 0)
    (hpool : g.d.pool.val ≠ HonestWallet.zero32) (hdom : g.d.domain.val ≠ HonestWallet.zero32)
    (hdest : g.d.destination.val ≠ HonestWallet.zero32) :
    HonestWallet.WalletHonest (statementG g) (witnessG g) := by
  have hin : 0 < g.v.input := by have := g.v.cons; have := g.v.output_pos; omega
  refine ⟨honest_public_spendG g, hin, ?_, ?_, hc, hpool, hdom, ?_⟩
  · intro h
    cases h
  · intro r hr
    cases hr
  · intro x hx
    cases Option.some.inj hx
    exact hdest

/-- Replace the two output salts (recipient, change); the input-pair proofs do not read them. -/
def DataT.withSalts (g : DataT) (rs cs : R0P.Digest M31) : DataT :=
  { g with d := { g.d with changeSalt := cs }, recipientSalt := rs,
           selected := g.selected }

/-- For every user choice (recipient owner, amount, fee) and wallet input, salts with a nonzero
limb 7 for the recipient and the change make the wallet-built transfer wallet-honest. The only
gap to an unconditional statement is `SentinelSalt` (AspisHonestWalletHonest). -/
theorem wallet_saltsT (g : DataT)
    (hpool : g.d.pool.val ≠ HonestWallet.zero32) (hdom : g.d.domain.val ≠ HonestWallet.zero32)
    (hrs : HonestWallet.SentinelSalt g.recipientOwner (g.v.output : M31) g.d.asset)
    (hcs : HonestWallet.SentinelSalt g.d.changeOwner (g.v.change : M31) g.d.asset) :
    ∃ rs cs : R0P.Digest M31, HonestWallet.WalletHonest (statementT (g.withSalts rs cs))
      (witnessT (g.withSalts rs cs)) := by
  obtain ⟨rs, hr⟩ := hrs
  obtain ⟨cs, hc⟩ := hcs
  exact ⟨rs, cs, wallet_honestT (g.withSalts rs cs) hr hc hpool hdom⟩

/-! ### Every wallet-honest transfer is a `DataT` -/

theorem canonical_transfer (x : Public M31) (hc : PublicOptionShape.canonical x)
    (hv : x.variant = .privateTransfer) :
    x.recipient.isSome = true ∧ x.withdrawalAmount = none ∧ x.destination = none ∧
      PublicOptionShape.bindingLengths x ∧ PublicOptionShape.feeCanonical x := by
  unfold PublicOptionShape.canonical at hc
  rw [hv] at hc
  exact hc

theorem recipient_transfer (x : Public M31) (w : SpendRelation.Wspend)
    (h : SpendRelation.Rspend x w) (hv : x.variant = .privateTransfer) :
    x.recipient = some (SpendRelation.recipientCommitment x w) := by
  have ho := h.2.2.2.2.1
  unfold SpendRelation.variantOutput at ho
  rw [hv] at ho
  exact ho

/-- The general data of a wallet-honest transfer. -/
def ofSpendT (x : Public M31) (w : SpendRelation.Wspend) (h : HonestWallet.WalletHonest x w)
    (hv : x.variant = .privateTransfer) : DataT :=
  have hc := canonical_transfer x h.1.1 hv
  { d := { asset := x.assetId, sk := w.sk, salt := w.salt,
           changeOwner := w.changeOwner, changeSalt := w.changeSalt,
           pool := ⟨x.pool, hc.2.2.2.1.1⟩,
           domain := ⟨x.deploymentDomain, hc.2.2.2.1.2.1⟩,
           destination := zeroBytes }
    f := ⟨x.fee_amount.val, x.fee_payout_token_account, hc.2.2.2.2.1, hc.2.2.2.2.2⟩
    v := ⟨w.inputValue.val, w.outputValue.val, w.changeValue.val, w.inputValue.isLt,
      h.2.2.1 hv, h.1.2.2.1⟩
    path := w.path
    pair := w.pair
    index := x.nextPairIndex
    frontier := x.snapshotFrontier
    nextOther := x.nextFrontier
    delivery := x.delivery_digest
    anchorSeq := x.anchor_sequence
    recipientOwner := w.recipientOwner
    recipientSalt := w.recipientSalt
    valid := h.1.2.1.valid
    spendable := h.1.2.1.spendable
    selected := h.1.2.1.commitment
    sibling := h.1.2.1.sibling }

theorem witnessT_ofSpend (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer) :
    witnessT (ofSpendT x w h hv) = w := rfl

theorem statementT_ofSpend (x : Public M31) (w : SpendRelation.Wspend)
    (h : HonestWallet.WalletHonest x w) (hv : x.variant = .privateTransfer) :
    statementT (ofSpendT x w h hv) = x := by
  have hc := canonical_transfer x h.1.1 hv
  have hrel := h.1.2.1
  have hch : x.change = SpendRelation.changeCommitment x w := h.1.2.2.2.1
  have hrec : x.recipient = some (SpendRelation.recipientCommitment x w) :=
    recipient_transfer x w h.1 hv
  obtain ⟨pair, hpair, hroot, hcarry⟩ := h.1.2.2.2.2.2
  have hop : SpendRelation.outputPair x =
      some (nodeCompress (SpendRelation.recipientCommitment x w) x.change) := by
    unfold SpendRelation.outputPair
    rw [hv, hrec]
    rfl
  rw [hop] at hpair
  cases Option.some.inj hpair
  have hout : outputPairT (ofSpendT x w h hv) =
      nodeCompress (SpendRelation.recipientCommitment x w) x.change := by
    unfold outputPairT
    rw [hch]
    rfl
  have hpp : ∀ n, AppendPath.pathPrefix (seedT (ofSpendT x w h hv))
      (outputPairT (ofSpendT x w h hv)) n =
      AppendPath.pathPrefix x (nodeCompress (SpendRelation.recipientCommitment x w) x.change) n := by
    intro n
    rw [hout]
    exact HonestAppend.pathPrefix_congr (seedT (ofSpendT x w h hv)) x rfl rfl _ n
  apply public_ext
  · exact hv.symm
  · exact hrel.membership.symm
  · exact hrel.nullifier.symm
  · rfl
  · exact hrec.symm
  · exact hch.symm
  · exact hc.2.1.symm
  · rfl
  · rfl
  · exact (hpp 20).trans hroot.symm
  · funext level
    change (if level.val = digestCarry x.nextPairIndex then
        AppendPath.pathPrefix (seedT (ofSpendT x w h hv))
          (outputPairT (ofSpendT x w h hv)) level.val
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
  · exact hc.2.2.1.symm
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms public_canonicalT
#print axioms input_relationT
#print axioms honest_public_spendT
#print axioms wallet_honestT
#print axioms wallet_honestG
#print axioms wallet_saltsT
#print axioms ofSpendT
#print axioms witnessT_ofSpend
#print axioms statementT_ofSpend
end AspisRefine.HonestSpend
