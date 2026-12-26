import model4.Source

/-!
# PIN-3 Public On-Chain Data and Owner Game (`V2Model.Model5`)

Extends `V2.Redirect2.Schedule` and `V2.Redirect2.Public` to `Pin3Schedule` and
`PublicPin3`, publishing the actual on-chain PIN-3 commitments derived from each
scheduled spend's key and salt (`owner(x)`, `nf(x, salt)`, `inCommitment`,
`anchor`, `change`, `recipient`, `nextRoot`, `after`) alongside the non-secret
spend parameters (`SpendParams`).

This closes the `Public h m` omission identified in `REFEREE-MODEL4.md` §6:
under `V2-PIN-3`, `change_salt` and `recipient_salt` are derived from the hidden
capacity lanes of the nullifier permutation, so a bounded-work `build` cannot
construct valid PIN-3 statements from `(owner(x), nf(x, salt))` alone without
breaking Poseidon2 capacity hiding. Providing `PublicPin3` exposes the actual
on-chain public statements to the attacker and pairs it with the strengthened
assumption `OwnerNfPrePin3` while retaining uniform `Keys h` averaging.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

noncomputable section
namespace V2Model.Model5

open V2.Redirect V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.IOP.Payment
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.SimSound3 V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Key-independent public parameters for one scheduled PIN-3 spend. -/
structure SpendParams where
  transfer : Bool
  inputAmount : M
  outputAmount : M
  fee : M
  changeAmount : M
  asset : M
  changeOwner : Payment.Digest
  recipientOwner : Payment.Digest
  inputPathBits : Fin 24 → Bool
  inputSiblings : Fin 24 → Payment.Digest
  appendIndex : ℕ
  frontier : ℕ → Payment.Digest

/-- A PIN-3 campaign schedule fixes key indices, note salts, and non-secret
spend parameters independently of the sampled wallet keys `x : Keys h`. -/
structure Pin3Schedule (h m : ℕ) where
  base : Schedule h m
  params : Fin m → SpendParams

/-- Exact 24-level Merkle inclusion root under `modelPoseidon24Ops.nodeCompress`
(level 0 pair-leaf, levels 1..20 lane tree, levels 21..23 pool lane-root tree). -/
def merkleRootAux (bits : Fin 24 → Bool) (sibs : Fin 24 → Payment.Digest)
    (leaf : Payment.Digest) : ℕ → Payment.Digest
  | 0 => leaf
  | l + 1 =>
    let cur := merkleRootAux bits sibs leaf l
    if h : l < 24 then
      let s := sibs ⟨l, h⟩
      if bits ⟨l, h⟩ then modelPoseidon24Ops.nodeCompress s cur
      else modelPoseidon24Ops.nodeCompress cur s
    else cur

def merkleRoot24 (bits : Fin 24 → Bool) (sibs : Fin 24 → Payment.Digest)
    (leaf : Payment.Digest) : Payment.Digest :=
  merkleRootAux bits sibs leaf 24

/-- First carry index (`appendIndex` lowest zero bit), matching `Payment.carry`. -/
def carryOf (appendIndex : ℕ) : ℕ :=
  ((List.range 20).find? (fun j => !appendIndex.testBit j)).getD 20

/-- Pair-leaf commitment appended into the lane tree: for a withdrawal,
`nodeCompress change 0`; for a transfer, `nodeCompress recipient change`. -/
def appendLeaf (transfer : Bool) (recipient change : Payment.Digest) : Payment.Digest :=
  if transfer then modelPoseidon24Ops.nodeCompress recipient change
  else modelPoseidon24Ops.nodeCompress change (fun _ => 0)

/-- Exact 20-level incremental Merkle append path for a leaf at `appendIndex`
against `frontier`, returning the digest at level `l` (so level `0` is the
pair-leaf digest and level `20` is `nextRoot`). -/
def appendLevel (appendIndex : ℕ) (frontier : ℕ → Payment.Digest)
    (leaf : Payment.Digest) : ℕ → Payment.Digest
  | 0 => leaf
  | l + 1 =>
    let cur := appendLevel appendIndex frontier leaf l
    if appendIndex.testBit l then modelPoseidon24Ops.nodeCompress (frontier l) cur
    else modelPoseidon24Ops.nodeCompress cur (Payment.emptyAt l)

/-- Updated lane frontier after appending `leaf` at `appendIndex`. -/
def appendAfter (appendIndex : ℕ) (frontier : ℕ → Payment.Digest)
    (leaf : Payment.Digest) (j : ℕ) : Payment.Digest :=
  let c := carryOf appendIndex
  if j = c ∧ c < 20 then appendLevel appendIndex frontier leaf c
  else if j < c ∨ appendIndex.testBit j = false then Payment.emptyAt j
  else frontier j

/-- Derived input note commitment for scheduled spend `l` under wallet keys `x`. -/
def schedInCommitment {h m : ℕ} (d : Pin3Schedule h m) (x : Keys h) (l : Fin m) :
    Payment.Digest :=
  let sp := d.params l
  modelPoseidon24Ops.noteCommitment (owner (x (d.base.idx l)))
    sp.inputAmount sp.asset (d.base.salt l)

/-- Derived change note commitment for scheduled spend `l` under wallet keys `x`,
using the PIN-3 nullifier-capacity `changeSalt`. -/
def schedChangeCommitment {h m : ℕ} (d : Pin3Schedule h m) (x : Keys h) (l : Fin m) :
    Payment.Digest :=
  let sp := d.params l
  let sk := x (d.base.idx l)
  let cs := v2FaerieSaltSpec.changeSalt sk (d.base.salt l)
  modelPoseidon24Ops.noteCommitment sp.changeOwner sp.changeAmount sp.asset cs

/-- Derived recipient note commitment for scheduled spend `l` under wallet keys `x`
(zero digest for withdrawals; PIN-3 offset-derived `recipientSalt` for transfers). -/
def schedRecipientCommitment {h m : ℕ} (d : Pin3Schedule h m) (x : Keys h) (l : Fin m) :
    Payment.Digest :=
  let sp := d.params l
  if sp.transfer then
    let sk := x (d.base.idx l)
    let rs := v2FaerieSaltSpec.recipientSalt sk (d.base.salt l)
    modelPoseidon24Ops.noteCommitment sp.recipientOwner sp.outputAmount sp.asset rs
  else fun _ => 0

/-- Public on-chain PIN-3 challenge data published for `h` wallet keys and `m`
scheduled spends: owner keys, nullifiers, and the derived-salt commitments and
Merkle roots/frontiers actually published on-chain. -/
structure PublicPin3 (h m : ℕ) where
  pk : Fin h → Key
  serial : Fin m → Payment.Digest
  inCommitment : Fin m → Payment.Digest
  anchor : Fin m → Payment.Digest
  change : Fin m → Payment.Digest
  recipient : Fin m → Payment.Digest
  nextRoot : Fin m → Payment.Digest
  after : Fin m → ℕ → Payment.Digest

/-- Projection to the legacy PIN-2 `Public h m` view (owner digests and nullifiers only). -/
def PublicPin3.toPublic {h m : ℕ} (p : PublicPin3 h m) : Public h m :=
  ⟨p.pk, p.serial⟩

/-- Publish the exact PIN-3 on-chain public data for `(d, x)`. -/
def publishPin3 {h m : ℕ} (d : Pin3Schedule h m) (x : Keys h) : PublicPin3 h m where
  pk i := owner (x i)
  serial l := nf (input d.base x l)
  inCommitment l := schedInCommitment d x l
  anchor l := merkleRoot24 (d.params l).inputPathBits (d.params l).inputSiblings
    (schedInCommitment d x l)
  change l := schedChangeCommitment d x l
  recipient l := schedRecipientCommitment d x l
  nextRoot l :=
    let sp := d.params l
    appendLevel sp.appendIndex sp.frontier
      (appendLeaf sp.transfer (schedRecipientCommitment d x l) (schedChangeCommitment d x l)) 20
  after l :=
    let sp := d.params l
    appendAfter sp.appendIndex sp.frontier
      (appendLeaf sp.transfer (schedRecipientCommitment d x l) (schedChangeCommitment d x l))

theorem publishPin3_toPublic {h m : ℕ} (d : Pin3Schedule h m) (x : Keys h) :
    (publishPin3 d x).toPublic = publish d.base x :=
  rfl

/-- Genuine PIN-3 row-1019 / empty-slot sentinel predicate on wallet keys `x`:
every scheduled spend has non-zero lane 9 on its input commitment, its change
commitment, and (for transfers) its recipient commitment. Notice this predicate
depends only on the public on-chain commitments in `publishPin3 d x`. -/
def sentinelGoodPublic {h m : ℕ} (d : Pin3Schedule h m) (p : PublicPin3 h m) : Prop :=
  ∀ l : Fin m,
    p.inCommitment l 9 ≠ 0 ∧
    p.change l 9 ≠ 0 ∧
    ((d.params l).transfer = true → p.recipient l 9 ≠ 0)

def sentinelGood {h m : ℕ} (d : Pin3Schedule h m) (x : Keys h) : Prop :=
  sentinelGoodPublic d (publishPin3 d x)

/-! ## PIN-3 Owner Game, Work Meters, and Reductions -/

/-- Classical work meter for an adversary receiving `PublicPin3 h m`. -/
abbrev MeterPin3 (h m k : ℕ) (Ω : Type) :=
  Pin3Schedule h m → PMF Ω → (PublicPin3 h m → Ω → Answers k) → (PublicPin3 h m → Ω → ℕ) → Prop

def withinPin3 {h m k : ℕ} {Ω : Type} (meter : MeterPin3 h m k Ω) (d : Pin3Schedule h m)
    (μ : PMF Ω) (a : PublicPin3 h m → Ω → Answers k) (t : ℕ) : Prop :=
  ∃ cost, meter d μ a cost ∧ ∀ p ω, cost p ω ≤ t

/-- Strengthened multi-target key-recovery assumption (`OwnerNfPrePin3`) for
Plonky3 0.6.1 width-24 Poseidon2 under `V2-PIN-3`. The adversary receives the
complete `PublicPin3 h m` transcript published on-chain (`owner(x)`,
`nf(x, salt)`, `inCommitment`, `anchor`, `change`, `recipient`, `nextRoot`,
`after`) together with `d`, and wins by recovering any sampled secret key `x r`.
Averaging remains uniform over all `Keys h` (no conditioning on `goodKey`). -/
def OwnerNfPrePin3 {h m k : ℕ} {Ω : Type} (meter : MeterPin3 h m k Ω) : Prop :=
  ∀ d μ a t, withinPin3 meter d μ a t →
    avg (fun x : Keys h => mass μ (fun ω => guessed x (a (publishPin3 d x) ω))) ≤
      (ownerBound t h m : ℝ)

variable {I V : Type} {h m n Q k : ℕ}
  (d : Pin3Schedule h m)
  (build : PublicPin3 h m → Live.Plan I V n Q k)

/-- Candidate-opening extraction algorithm running on `PublicPin3 h m`. -/
def algorithm5 (p : PublicPin3 h m) (sw : Live.Tape n Q) : Answers k :=
  Live.candidates (build p).family (build p).client (build p).submit sw

def batchSteps5 (p : PublicPin3 h m) (sw : Live.Tape n Q) : ℕ :=
  let b := build p
  (V2.Campaign.runBatch (Live.sim b.family b.client sw).tr_pure_final
    (b.submit (Live.seen b.family b.client sw))).cost.total

theorem allSlots5 (p : PublicPin3 h m) (sw : Live.Tape n Q) :
    batchSteps5 build p sw ≤ 5912 * (Q + 1124 * n) + 99014419355 * k := by
  let b := build p
  have len : (Live.sim b.family b.client sw).tr_pure_final.length = Q + 1124 * n :=
    (execSim_invariants v2EquivF_comp b.family b.client sw.1 sw.2).final_len
  exact (V2.Campaign.runCost _ _).trans_eq (by rw [len])

def accounted5 (meter : MeterPin3 h m k (Live.Tape n Q)) (U : ℕ) : Prop :=
  meter d (simWorldLaw v2EquivF_comp n Q) (algorithm5 build)
    (fun p sw => U + batchSteps5 build p sw)

theorem chargedAll5 {meter : MeterPin3 h m k (Live.Tape n Q)} {U : ℕ}
    (paid : accounted5 d build meter U) :
    withinPin3 meter d (simWorldLaw v2EquivF_comp n Q) (algorithm5 build) (work n Q k U) := by
  refine ⟨_, paid, fun p sw => ?_⟩
  unfold work
  rw [add_assoc]
  exact Nat.add_le_add_left (allSlots5 build p sw) U

/-- Per-key coverage of honest family nullifiers by `d.base` at a fixed key `x`. -/
def coversAt (x : Keys h) : Prop :=
  ∀ j : I, ∃ l, ((build (publishPin3 d x)).family j).data.nullifier = nf (input d.base x l)

theorem coversAt_of_openings {x : Keys h}
    (w : Live.HonestData (build (publishPin3 d x)).family)
    (link : ∀ j, ∃ l, opening (w j).2.1.val = input d.base x l) :
    coversAt d build x := by
  intro j
  obtain ⟨l, eq⟩ := link j
  have honest : nf (opening (w j).2.1.val) = ((build (publishPin3 d x)).family j).data.nullifier :=
    opened (s := ((build (publishPin3 d x)).family j).data.toStatement)
      (D := (w j).1) (Payment.Pin3.extractTrace (w j).2.1.property).1
  exact ⟨l, honest.symm.trans (congrArg nf eq)⟩

theorem hit_game5_at {x : Keys h} (links : coversAt d build x) (sw : Live.Tape n Q)
    (found : Live.hit (build (publishPin3 d x)).family (build (publishPin3 d x)).client
      (build (publishPin3 d x)).submit sw) :
    guessed x (algorithm5 build (publishPin3 d x) sw) ∨
    clash d.base x (algorithm5 build (publishPin3 d x) sw) := by
  obtain ⟨j, _, i, y, out, same⟩ := found
  obtain ⟨l, tag⟩ := links j
  by_cases eq : y = input d.base x l
  · exact .inl ⟨i, y, out, d.base.idx l, (congrArg keyPart eq).trans (keyPart_input d.base x l)⟩
  · exact .inr ⟨i, y, out, l, eq, same.trans tag⟩

/-- Constructive nullifier-collision finder over `(Keys h × Live.Tape n Q)` for `PublicPin3`. -/
def nfReduction5 (dupClaim : View I → DupClaim) :
    Keys h × Live.Tape n Q → Option NullifierPair
  | (x, sw) =>
    let p := publishPin3 d x
    let b := build p
    let v := Live.seen b.family b.client sw
    let fromRedirect := (List.finRange k).findSome? fun i =>
      match algorithm5 build p sw i with
      | some y =>
        (List.finRange m).findSome? fun j =>
          if y ≠ input d.base x j ∧ nf y = nf (input d.base x j) then
            some ⟨y, input d.base x j⟩
          else none
      | none => none
    match fromRedirect with
    | some pr => some pr
    | none =>
      match dupClaim v with
      | some (n₁, sk₁, n₂, sk₂) =>
        let x₁ := joinInput sk₁ n₁.salt
        let x₂ := joinInput sk₂ n₂.salt
        if x₁ ≠ x₂ ∧ nf x₁ = nf x₂ then some ⟨x₁, x₂⟩ else none
      | none => none

/-- Constructive Faerie Gold salt-collision finder over `(Keys h × Live.Tape n Q)` for `PublicPin3`. -/
def saltReduction5 (ledgerOfTape : Keys h → Live.Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim) : Keys h × Live.Tape n Q → Option SaltCollisionPair
  | (x, sw) =>
    let b := build (publishPin3 d x)
    let v := Live.seen b.family b.client sw
    match dupClaim v with
    | some (n₁, _, n₂, _) => extractSaltCollisionFromOrigins (ledgerOfTape x sw) n₁.origin n₂.origin
    | none => none

private theorem findSome?_isSome_iff {α β : Type*} {xs : List α} {f : α → Option β} :
    (∃ b, xs.findSome? f = some b) ↔ ∃ a ∈ xs, ∃ b, f a = some b := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.findSome?_cons, List.mem_cons]
    cases hfa : f a with
    | none =>
      simp only [ih]
      constructor
      · rintro ⟨x, hx, b, hfx⟩; exact ⟨x, Or.inr hx, b, hfx⟩
      · rintro ⟨x, rfl | hx, b, hfx⟩
        · simp [hfa] at hfx
        · exact ⟨x, hx, b, hfx⟩
    | some b =>
      constructor
      · intro _; exact ⟨a, Or.inl rfl, b, hfa⟩
      · intro _; exact ⟨b, rfl⟩

private theorem findSome?_sound {α β : Type*} {xs : List α} {f : α → Option β} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.findSome?_cons] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    | some b' =>
      rw [hfa] at h
      cases h
      exact ⟨a, List.mem_cons_self, hfa⟩

theorem nfReduction5_of_clash (dupClaim : View I → DupClaim) (x : Keys h) (sw : Live.Tape n Q)
    (hcl : clash d.base x (algorithm5 build (publishPin3 d x) sw)) :
    ∃ pr, nfReduction5 d build dupClaim (x, sw) = some pr ∧ pr.valid := by
  obtain ⟨i, y, hiy, j, hne, heq⟩ := hcl
  unfold nfReduction5
  dsimp only
  set f : Fin k → Option NullifierPair := fun i' =>
    match algorithm5 build (publishPin3 d x) sw i' with
    | some y' =>
      (List.finRange m).findSome? fun j' =>
        if y' ≠ input d.base x j' ∧ nf y' = nf (input d.base x j') then
          some ⟨y', input d.base x j'⟩
        else none
    | none => none
  have hinner : ∃ pr, f i = some pr := by
    simp only [f, hiy]
    rw [findSome?_isSome_iff]
    exact ⟨j, List.mem_finRange j, ⟨y, input d.base x j⟩, by simp [hne, heq]⟩
  have houter : ∃ pr, (List.finRange k).findSome? f = some pr := by
    rw [findSome?_isSome_iff]
    exact ⟨i, List.mem_finRange i, hinner⟩
  obtain ⟨pr, hpr⟩ := houter
  refine ⟨pr, by simp [hpr], ?_⟩
  obtain ⟨i', _, hfi'⟩ := findSome?_sound hpr
  simp only [f] at hfi'
  cases hai' : algorithm5 build (publishPin3 d x) sw i' with
  | none => rw [hai'] at hfi'; cases hfi'
  | some y' =>
    rw [hai'] at hfi'
    obtain ⟨j', _, hgj'⟩ := findSome?_sound hfi'
    split_ifs at hgj' with hcond
    · cases hgj'; exact hcond

theorem dupHit5_gives_reduction (spec : FaerieSaltSpec)
    (ledgerOfTape : Keys h → Live.Tape n Q → CampaignLedger)
    (dupClaim : View I → DupClaim) (x : Keys h) (sw : Live.Tape n Q)
    (hL : LedgerValid (pin3Profile modelPoseidon24Ops spec) (ledgerOfTape x sw))
    (hhit : dupNoteHit modelPoseidon24Ops (ledgerOfTape x sw)
      (dupClaim (Live.seen (build (publishPin3 d x)).family (build (publishPin3 d x)).client sw))) :
    (∃ pr, nfReduction5 d build dupClaim (x, sw) = some pr ∧ pr.valid) ∨
    (∃ pr, saltReduction5 d build ledgerOfTape dupClaim (x, sw) = some pr ∧ pr.valid spec) := by
  let b := build (publishPin3 d x)
  let v := Live.seen b.family b.client sw
  let L := ledgerOfTape x sw
  obtain ⟨n₁, sk₁, n₂, sk₂, hcl, hn₁, hn₂, horig, _, _, hnf⟩ := hhit
  by_cases hinp : joinInput sk₁ n₁.salt = joinInput sk₂ n₂.salt
  · right
    have hsaltEq : n₁.salt = n₂.salt := (joinInput_injective hinp).2
    have hsrc : ∀ n ∈ createdNotes modelPoseidon24Ops L,
        (∃ (i : ℕ) (hi : i < L.deposits.length),
          n.origin = .deposit i (L.deposits[i]'hi).lane (L.deposits[i]'hi).pairIdx ∧
          n.salt = (L.deposits[i]'hi).salt) ∨
        (∃ (i : ℕ) (hi : i < L.spends.length),
          (L.spends[i]'hi).pub.kind = .privateTransfer ∧
          n.origin = .transferRecipient i ∧
          n.salt = (L.spends[i]'hi).wit.recipientSalt) ∨
        (∃ (i : ℕ) (hi : i < L.spends.length),
          n.origin = .spendChange i ∧
          n.salt = (L.spends[i]'hi).wit.changeSalt) := by
      intro n hn
      unfold createdNotes at hn
      rcases List.mem_append.mp hn with hdep | hsp
      · rcases List.mem_map.mp hdep with ⟨⟨dep, i⟩, hmem, rfl⟩
        rw [List.mem_iff_getElem] at hmem
        rcases hmem with ⟨j, hj, heq⟩
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact Or.inl ⟨j, hj, rfl, rfl⟩
      · rcases List.mem_flatMap.mp hsp with ⟨⟨e, i⟩, hmem, hn'⟩
        rw [List.mem_iff_getElem] at hmem
        rcases hmem with ⟨j, hj, heq⟩
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        cases hk : (L.spends[j]'hj).pub.kind with
        | privateTransfer =>
          simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hn'
          rcases hn' with rfl | rfl
          · exact Or.inr (Or.inl ⟨j, hj, hk, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)
        | withdrawal =>
          simp only [hk, List.mem_singleton] at hn'
          subst hn'
          exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)
    have hspNe : ∀ {i j : ℕ} (hi : i < L.spends.length) (hj : j < L.spends.length),
        i ≠ j →
        joinInput (L.spends[i]'hi).wit.sk (L.spends[i]'hi).wit.salt ≠
          joinInput (L.spends[j]'hj).wit.sk (L.spends[j]'hj).wit.salt := by
      intro i j hi hj hne hjeq
      obtain ⟨hsk, hsa⟩ := joinInput_injective hjeq
      have h1 := (hL.spendsValid i hi).1.nullifierEq
      have h2 := (hL.spendsValid j hj).1.nullifierEq
      exact hL.spendsDistinctNullifiers i j hi hj hne (by rw [h1, h2, hsk, hsa])
    have hsr : saltReduction5 d build ledgerOfTape dupClaim (x, sw) =
        extractSaltCollisionFromOrigins L n₁.origin n₂.origin := by
      unfold saltReduction5; dsimp only
      change (match dupClaim v with | some (a, _, c, _) => _ | none => _) = _
      rw [hcl]
    rw [hsr]
    rcases hsrc n₁ hn₁ with ⟨i₁, hi₁, ho₁, hs₁⟩ | ⟨i₁, hi₁, hk₁, ho₁, hs₁⟩ | ⟨i₁, hi₁, ho₁, hs₁⟩ <;>
    rcases hsrc n₂ hn₂ with ⟨i₂, hi₂, ho₂, hs₂⟩ | ⟨i₂, hi₂, hk₂, ho₂, hs₂⟩ | ⟨i₂, hi₂, ho₂, hs₂⟩
    · have hneIdx : i₁ ≠ i₂ := fun h => by subst h; exact horig (ho₁.trans ho₂.symm)
      have hnePos := hL.depositsDistinctPos i₁ i₂ hi₁ hi₂ hneIdx
      have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      refine ⟨.depositSalt (L.deposits[i₁]'hi₁).lane (L.deposits[i₁]'hi₁).pairIdx
        (L.deposits[i₂]'hi₂).lane (L.deposits[i₂]'hi₂).pairIdx, ?_, hv₁, hv₂, hnePos,
        by rw [← hd₁, ← hd₂, ← hs₁, ← hs₂, hsaltEq]⟩
      rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂]
    · have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
      refine ⟨.depositOutput (L.deposits[i₁]'hi₁).lane (L.deposits[i₁]'hi₁).pairIdx
        (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt) true, ?_, hv₁, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput, ↓reduceIte]
        rw [← hd₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq]
    · have hv₁ := (hL.depositsValid i₁ hi₁).2.1
      have hd₁ := (hL.depositsValid i₁ hi₁).2.2.1
      have hc₂ := (hL.spendsValid i₂ hi₂).2.1
      refine ⟨.depositOutput (L.deposits[i₁]'hi₁).lane (L.deposits[i₁]'hi₁).pairIdx
        (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt) false, ?_, hv₁, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput, Bool.false_eq_true, ↓reduceIte]
        rw [← hd₁, ← hc₂, ← hs₁, ← hs₂, hsaltEq]
    · have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      refine ⟨.depositOutput (L.deposits[i₂]'hi₂).lane (L.deposits[i₂]'hi₂).pairIdx
        (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt) true, ?_, hv₂, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput, ↓reduceIte]
        rw [← hd₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq]
    · have hneIdx : i₁ ≠ i₂ := fun h => by subst h; exact horig (ho₁.trans ho₂.symm)
      have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
      have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
      refine ⟨.recipientSalt
        (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
        (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt),
        ?_, hspNe hi₁ hi₂ hneIdx, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput]
        rw [← hr₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq]
    · by_cases hsame : i₁ = i₂
      · subst hsame
        have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
        have hc₂ := (hL.spendsValid i₁ hi₂).2.1
        exact absurd (by rw [← hc₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq])
          (spec.output_disjoint (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
      · have hr₁ := (hL.spendsValid i₁ hi₁).2.2.1 hk₁
        have hc₂ := (hL.spendsValid i₂ hi₂).2.1
        refine ⟨.changeRecipient
          (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt)
          (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt),
          ?_, hspNe hi₂ hi₁ (Ne.symm hsame), ?_⟩
        · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
            List.getElem?_eq_getElem hi₂]
        · simp only [keyPart_joinInput, saltPart_joinInput]
          rw [← hc₂, ← hr₁, ← hs₁, ← hs₂, hsaltEq]
    · have hc₁ := (hL.spendsValid i₁ hi₁).2.1
      have hv₂ := (hL.depositsValid i₂ hi₂).2.1
      have hd₂ := (hL.depositsValid i₂ hi₂).2.2.1
      refine ⟨.depositOutput (L.deposits[i₂]'hi₂).lane (L.deposits[i₂]'hi₂).pairIdx
        (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt) false, ?_, hv₂, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput, Bool.false_eq_true, ↓reduceIte]
        rw [← hd₂, ← hc₁, ← hs₁, ← hs₂, hsaltEq]
    · by_cases hsame : i₁ = i₂
      · subst hsame
        have hc₁ := (hL.spendsValid i₁ hi₁).2.1
        have hr₂ := (hL.spendsValid i₁ hi₂).2.2.1 hk₂
        exact absurd (by rw [← hc₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq])
          (spec.output_disjoint (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
      · have hc₁ := (hL.spendsValid i₁ hi₁).2.1
        have hr₂ := (hL.spendsValid i₂ hi₂).2.2.1 hk₂
        refine ⟨.changeRecipient
          (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
          (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt),
          ?_, hspNe hi₁ hi₂ hsame, ?_⟩
        · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
            List.getElem?_eq_getElem hi₂]
        · simp only [keyPart_joinInput, saltPart_joinInput]
          rw [← hc₁, ← hr₂, ← hs₁, ← hs₂, hsaltEq]
    · have hneIdx : i₁ ≠ i₂ := fun h => by subst h; exact horig (ho₁.trans ho₂.symm)
      have hc₁ := (hL.spendsValid i₁ hi₁).2.1
      have hc₂ := (hL.spendsValid i₂ hi₂).2.1
      refine ⟨.changeSalt
        (joinInput (L.spends[i₁]'hi₁).wit.sk (L.spends[i₁]'hi₁).wit.salt)
        (joinInput (L.spends[i₂]'hi₂).wit.sk (L.spends[i₂]'hi₂).wit.salt),
        ?_, hspNe hi₁ hi₂ hneIdx, ?_⟩
      · rw [ho₁, ho₂]; simp [extractSaltCollisionFromOrigins, List.getElem?_eq_getElem hi₁,
          List.getElem?_eq_getElem hi₂]
      · simp only [keyPart_joinInput, saltPart_joinInput]
        rw [← hc₁, ← hc₂, ← hs₁, ← hs₂, hsaltEq]
  · left
    unfold nfReduction5
    dsimp only
    set f : Fin k → Option NullifierPair := fun i' =>
      match algorithm5 build (publishPin3 d x) sw i' with
      | some y' =>
        (List.finRange m).findSome? fun j' =>
          if y' ≠ input d.base x j' ∧ nf y' = nf (input d.base x j') then
            some ⟨y', input d.base x j'⟩
          else none
      | none => none
    cases hfr : (List.finRange k).findSome? f with
    | some pr =>
      refine ⟨pr, rfl, ?_⟩
      obtain ⟨i', _, hfi'⟩ := findSome?_sound hfr
      simp only [f] at hfi'
      cases hai' : algorithm5 build (publishPin3 d x) sw i' with
      | none => rw [hai'] at hfi'; cases hfi'
      | some y' =>
        rw [hai'] at hfi'
        obtain ⟨j', _, hgj'⟩ := findSome?_sound hfi'
        split_ifs at hgj' with hcond
        · cases hgj'; exact hcond
    | none =>
      have hnf' : nf (joinInput sk₁ n₁.salt) = nf (joinInput sk₂ n₂.salt) := hnf
      refine ⟨NullifierPair.mk (joinInput sk₁ n₁.salt) (joinInput sk₂ n₂.salt), ?_, hinp, hnf'⟩
      change (match dupClaim v with
        | some (a, b1, c, d1) =>
          let x₁ := joinInput b1 a.salt
          let x₂ := joinInput d1 c.salt
          if x₁ ≠ x₂ ∧ nf x₁ = nf x₂ then some (NullifierPair.mk x₁ x₂) else none
        | none => none) = _
      rw [hcl]
      simp [hinp, hnf']

#print axioms publishPin3_toPublic
#print axioms allSlots5
#print axioms chargedAll5
#print axioms coversAt_of_openings
#print axioms hit_game5_at
#print axioms nfReduction5_of_clash
#print axioms dupHit5_gives_reduction
end V2Model.Model5
