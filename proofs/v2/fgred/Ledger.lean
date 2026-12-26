import model.NoDuplicateNotes

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- False selects change. The two roles need not have disjoint images. -/
abbrev Derive := Bool → Digest24 → Digest24 → Digest24

def offset : Derive := fun r =>
  if r then v2FaerieSaltSpec.recipientSalt else v2FaerieSaltSpec.changeSalt

def domain (r : Bool) : M := if r then 0x41530008 else 0x41530007

def packed (t : StateM) : Digest24 :=
  fun i => t (if i.val < 4 then 10 + i.val else i.val - 4)

def squeeze (perm : StateM → StateM → StateM) (r : Bool) (s : StateM) : Digest24 :=
  packed (perm s (fun j => if j = 0 then domain r else 0))

def d1 : Derive := fun r sk salt =>
  squeeze (fun s a => blockState s a 11) r (nullifierFinalState sk salt)

theorem tags : domain false ≠ domain true ∧
    (0x41530006 : M) ∉ [0x41530001, 0x41530002, 0x41530003, 0x41531005,
      domain false, domain true] := by decide

theorem deposit (l i : ℕ) (h : ValidDepositPos l i) :
    l < 8 ∧ i < 2^20 ∧
    v2FaerieSaltSpec.depositSalt l i =
      fun j => blockState (fun k => if k = 14 then 0x41530006 else if k = 15 then 2 else 0)
        (fun k => if k = 0 then l else if k = 1 then i else (0 : M)) 11 j.val :=
  ⟨h.1, h.2, rfl⟩

def merkleNodeTweak : M := 0x41531005
def pairLeafTweak : M := 0x41531006

def pairLeafState (first second : Digest24) (secondOccupied : Bool) : StateM := fun i =>
  if h : i < 10 then first ⟨i, h⟩
  else if h' : i < 20 then second ⟨i - 10, by omega⟩
  else if i = 22 then if secondOccupied then 1 else 0
  else if i = 23 then pairLeafTweak
  else 0

def pairLeafCompress24 (perm : StateM → StateM → StateM)
    (first second : Digest24) (secondOccupied : Bool) : Digest24 :=
  fun i => perm (pairLeafState first second secondOccupied) (fun _ => 0) i.val

def modelPairLeafCompress24 (first second : Digest24) (secondOccupied : Bool) : Digest24 :=
  pairLeafCompress24 (fun s a => blockState s a 11) first second secondOccupied

def IsNoteCommitment (ops : HashOps24) (cm : Digest24) : Prop :=
  ∃ owner value asset salt, ops.noteCommitment owner value asset salt = cm

def PairLeafCollision (ops : HashOps24) (compress : Digest24 → Digest24 → Bool → Digest24)
    (f₁ s₁ : Digest24) (o₁ : Bool) (f₂ s₂ : Digest24) (o₂ : Bool) : Prop :=
  (f₁, s₁, o₁) ≠ (f₂, s₂, o₂) ∧
  compress f₁ s₁ o₁ = compress f₂ s₂ o₂ ∧
  (IsNoteCommitment ops f₁ ∨ IsNoteCommitment ops s₁) ∧
  (IsNoteCommitment ops f₂ ∨ IsNoteCommitment ops s₂)

def PairLeafCR (ops : HashOps24) (compress : Digest24 → Digest24 → Bool → Digest24) : Prop :=
  ∀ f₁ s₁ o₁ f₂ s₂ o₂, ¬ PairLeafCollision ops compress f₁ s₁ o₁ f₂ s₂ o₂

def PairLeafZeroPreimageEvent (ops : HashOps24) (compress : Digest24 → Digest24 → Bool → Digest24)
    (f s : Digest24) (o sel : Bool) : Prop :=
  compress f s o = zeroDigest24 ∧ IsNoteCommitment ops (if sel then s else f)

def PairLeafZeroPreimage (ops : HashOps24) (compress : Digest24 → Digest24 → Bool → Digest24) : Prop :=
  ∀ f s o sel, ¬ PairLeafZeroPreimageEvent ops compress f s o sel

theorem pairLeaf_tweak_disjoint :
    pairLeafTweak ≠ merkleNodeTweak ∧
    pairLeafTweak ∉ ([0x41530001, 0x41530002, 0x41530003, 0x41530006,
      merkleNodeTweak, domain false, domain true] : List M) := by decide

theorem pairLeaf_unoccupied_second_impossible
    {ops : HashOps24} {compress : Digest24 → Digest24 → Bool → Digest24}
    (cr : PairLeafCR ops compress)
    {cm other inCm : Digest24} (hDep : IsNoteCommitment ops cm) (hIn : IsNoteCommitment ops inCm) :
    compress other inCm true ≠ compress cm zeroDigest24 false := by
  intro eq
  exact cr other inCm true cm zeroDigest24 false
    ⟨(fun h => by cases h), eq, Or.inr hIn, Or.inl hDep⟩

theorem pairLeaf_empty_leaf_impossible
    {ops : HashOps24} {compress : Digest24 → Digest24 → Bool → Digest24}
    (zp : PairLeafZeroPreimage ops compress)
    {f s : Digest24} {o sel : Bool} (hSel : IsNoteCommitment ops (if sel then s else f)) :
    compress f s o ≠ zeroDigest24 :=
  fun eq => zp f s o sel ⟨eq, hSel⟩

def profile (f : Derive) : SpendProfile modelPoseidon24Ops where
  spendExtra p w :=
    w.changeSalt = f false w.sk w.salt ∧
    (p.kind = .privateTransfer → w.recipientSalt = f true w.sk w.salt)
  depositExtra d :=
    ValidDepositPos d.lane d.pairIdx ∧
    d.salt = v2FaerieSaltSpec.depositSalt d.lane d.pairIdx

theorem b3_weaker_than_pin3 :
    (∀ p w, (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec).spendExtra p w →
      (profile offset).spendExtra p w) ∧
    (∀ d, (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec).depositExtra d →
      (profile offset).depositExtra d) :=
  ⟨fun _ _ h => ⟨h.1, h.2.1⟩, fun _ h => ⟨h.1, h.2.1⟩⟩

inductive Tag where
  | pool (lane index : ℕ)
  | output (role : Bool) (key salt : Digest24)

def Tag.valid : Tag → Prop
  | .pool l i => ValidDepositPos l i
  | .output .. => True

def Tag.eval (f : Derive) : Tag → Digest24
  | .pool l i => v2FaerieSaltSpec.depositSalt l i
  | .output r k s => f r k s

def roleOrigin (r : Bool) (i : ℕ) :=
  if r then NoteOrigin.transferRecipient i else NoteOrigin.spendChange i

def spent (e : SpendEntry) (r : Bool) := Tag.output r e.wit.sk e.wit.salt

variable {L : CampaignLedger} {f : Derive}

/-- The reduction reads only recorded positions and extracted witness fields. -/
def lookup (L : CampaignLedger) : NoteOrigin → Option Tag
  | .deposit _ l i => some (.pool l i)
  | .transferRecipient i => L.spends[i]?.map (spent · true)
  | .spendChange i => L.spends[i]?.map (spent · false)

inductive AtOrigin (L : CampaignLedger) : NoteOrigin → Tag → Prop where
  | dep (i : ℕ) (h : i < L.deposits.length) :
      AtOrigin L (.deposit i L.deposits[i].lane L.deposits[i].pairIdx)
        (.pool L.deposits[i].lane L.deposits[i].pairIdx)
  | out (i : ℕ) (h : i < L.spends.length) (r : Bool) :
      AtOrigin L (roleOrigin r i) (spent L.spends[i] r)

theorem unique (v : LedgerValid (profile f) L) {o p : NoteOrigin} {t u : Tag}
    (a : AtOrigin L o t) (b : AtOrigin L p u) (eq : t = u) : o = p := by
  cases a with
  | dep i hi =>
    cases b with
    | dep j hj =>
      obtain ⟨hl,hm⟩ := Tag.pool.inj eq
      have ij : i = j := Classical.byContradiction fun h => v.depositsDistinctPos i j hi hj h (Prod.ext hl hm)
      subst j
      rfl
    | out => cases eq
  | out i hi r =>
    cases b with
    | dep => cases eq
    | out j hj s =>
      obtain ⟨hr,hk,hs⟩ := Tag.output.inj eq
      have ij : i = j := Classical.byContradiction fun h => v.spendsDistinctNullifiers i j hi hj h (by
        rw [(v.spendsValid i hi).1.nullifierEq, (v.spendsValid j hj).1.nullifierEq, hk, hs])
      rw [ij,hr]

abbrev notes := createdNotes modelPoseidon24Ops

theorem source (v : LedgerValid (profile f) L) {n : CreatedNote} (hn : n ∈ notes L) :
    ∃ t, lookup L n.origin = some t ∧ AtOrigin L n.origin t ∧ t.valid ∧ t.eval f = n.salt := by
  rcases List.mem_append.mp hn with hd | hs
  · obtain ⟨⟨d,i⟩,h,rfl⟩ := List.mem_map.mp hd
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨_,rfl,.dep j hj,(v.depositsValid j hj).2.1,(v.depositsValid j hj).2.2.symm⟩
  · obtain ⟨⟨e,i⟩,h,hn'⟩ := List.mem_flatMap.mp hs
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp h
    simp only [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    have read (r : Bool) : lookup L (roleOrigin r j) = some (spent L.spends[j] r) := by
      cases r <;> simp [lookup, roleOrigin, List.getElem?_eq_getElem hj]
    have w := (v.spendsValid j hj).2
    cases hk : L.spends[j].pub.kind with
    | privateTransfer =>
      simp only [hk, List.mem_cons, List.not_mem_nil, or_false] at hn'
      rcases hn' with rfl | rfl
      · exact ⟨_, read true, .out j hj true, trivial, (w.2 hk).symm⟩
      · exact ⟨_, read false, .out j hj false, trivial, w.1.symm⟩
    | withdrawal =>
      simp only [hk, List.mem_singleton] at hn'
      subst n
      exact ⟨_, read false, .out j hj false, trivial, w.1.symm⟩

#print axioms tags
#print axioms pairLeaf_tweak_disjoint
#print axioms pairLeaf_unoccupied_second_impossible
#print axioms pairLeaf_empty_leaf_impossible
#print axioms deposit
#print axioms validDepositPos_cast_injective
#print axioms b3_weaker_than_pin3
#print axioms unique
#print axioms source
end V2Model.FG
