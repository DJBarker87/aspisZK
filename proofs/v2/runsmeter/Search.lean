import runsmeter.Oracle

noncomputable section
namespace V2Model.D1Route.RunsMeter
open FG Redirect3 V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Read fields directly so that an eager evaluator never builds commitments
for unrelated ledger entries. -/
structure Row where
  origin : NoteOrigin
  salt : Digest24
  value : Fin (2 ^ 30)
  asset : M24

def project (c : CreatedNote) : Row := ⟨c.origin, c.salt, c.value, c.assetId⟩

def scan (L : CampaignLedger) : List Row :=
  (L.deposits.zipIdx.map fun ⟨d,i⟩ =>
    ⟨.deposit i d.lane d.pairIdx, d.salt, d.value, d.assetId⟩) ++
  (L.spends.zipIdx.flatMap fun ⟨e,i⟩ =>
    let change : Row := ⟨.spendChange i, e.wit.changeSalt, e.wit.changeValue, e.pub.assetId⟩
    match e.pub.kind with
    | .privateTransfer =>
      [⟨.transferRecipient i, e.wit.recipientSalt, e.wit.outputValue, e.pub.assetId⟩, change]
    | .withdrawal => [change])

theorem scan_eq (L : CampaignLedger) : scan L = (notes L).map project := by
  unfold scan notes createdNotes
  rw [List.map_append, List.map_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro ⟨e,i⟩ _
  cases hk : e.pub.kind <;> simp only [hk] <;> rfl

def recoverTags (L : CampaignLedger) : Program (Option (Tag × Tag)) :=
  let rows := scan L
  pure (do
    let (a,b) ← (rows.product rows).find? fun p =>
      decide (p.1.origin ≠ p.2.origin ∧ p.1.salt = p.2.salt)
    return (← lookup L a.origin, ← lookup L b.origin))

private theorem pairs (xs ys : List CreatedNote) :
    (xs.map project).product (ys.map project) =
      (xs.product ys).map (fun p => (project p.1, project p.2)) := by
  simp only [List.product, List.flatMap_map, List.map_flatMap, Function.comp_def, List.map_map]

theorem eval_recoverTags (L : CampaignLedger) :
    eval (recoverTags L) = (reduceSalt L, 0) := by
  unfold recoverTags
  rw [eval_pure, scan_eq, pairs, List.find?_map]
  unfold reduceSalt
  congr 1
  change (Option.map (fun p => (project p.1, project p.2)) (findPair L) >>= _) = _
  cases findPair L with
  | none => rfl
  | some p => cases p; rfl

def serialRow (x : Input20) : Program (Input20 × Key) := do
  return (x, ← serial x)

def nullSearch (xs : List Input20) : Program (Option NullifierPair) := do
  let rows ← walk serialRow xs
  return ((rows.product rows).find? fun e =>
    decide (e.1.1 ≠ e.2.1 ∧ e.1.2 = e.2.2)).map fun e => ⟨e.1.1,e.2.1⟩

theorem eval_nullSearch (xs : List Input20) :
    eval (nullSearch xs) = (collision xs, 2 * xs.length) := by
  have tab := eval_table serialRow (fun x => (x,nf x)) 2 (fun _ => rfl) xs
  rw [nullSearch, eval_bind, tab]
  rfl

def openingRow (o : Opening) : Program (Opening × Digest24) := do
  return (o, ← digest o)

def bindSearch (xs ys : List Opening) : Program (Option (Opening × Opening)) := do
  let spent ← walk openingRow xs
  let found ← walk openingRow ys
  return ((spent.product found).find? fun e =>
    decide (e.1.1.words ≠ e.2.1.words ∧ e.1.2 = e.2.2)).map fun e => (e.1.1,e.2.1)

theorem eval_bindSearch (xs ys : List Opening) :
    eval (bindSearch xs ys) =
      ((((tabulateOpening xs).product (tabulateOpening ys)).find? fun e =>
        decide (e.1.1.words ≠ e.2.1.words ∧ e.1.2 = e.2.2)).map (fun e => (e.1.1,e.2.1)),
        3 * (xs.length + ys.length)) := by
  have tab := eval_table openingRow (fun o => (o,o.digest)) 3 (fun _ => rfl)
  simp only [bindSearch, eval_bind, tab, eval_pure, Nat.add_zero, Nat.mul_add, tabulateOpening]

/- The separate collision tests run only on a returned pair. -/
def testSalt (p : Tag × Tag) : Program Prop := do
  let a ← derive p.1
  let b ← derive p.2
  return p.1.valid ∧ p.2.valid ∧ p.1 ≠ p.2 ∧ a = b

def testNull (p : NullifierPair) : Program Prop := do
  let a ← serial p.x₁
  let b ← serial p.x₂
  return p.x₁ ≠ p.x₂ ∧ a = b

def testBind (p : Opening × Opening) : Program Prop := do
  let a ← digest p.1
  let b ← digest p.2
  return p.1.words ≠ p.2.words ∧ a = b

theorem eval_testSalt (p : Tag × Tag) :
    eval (testSalt p) = (SaltFamilyCR_24 d1 p, tagCost p.1 + tagCost p.2) ∧
      tagCost p.1 + tagCost p.2 ≤ 6 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> exact ⟨rfl, by simp [tagCost]⟩

theorem eval_testNull (p : NullifierPair) :
    eval (testNull p) = (NullifierHashCR_24 p, 4) := rfl

theorem eval_testBind (p : Opening × Opening) :
    eval (testBind p) = (Opening.collide p, 6) := rfl

#print axioms scan_eq
#print axioms eval_recoverTags
#print axioms eval_nullSearch
#print axioms eval_bindSearch
#print axioms eval_testSalt
#print axioms eval_testNull
#print axioms eval_testBind
end V2Model.D1Route.RunsMeter
