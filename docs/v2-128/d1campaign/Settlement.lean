import runsmeter.Audit

noncomputable section
namespace V2Model.D1Route.Campaign
open FG Redirect3 RunsMeter V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h k n Q D T : ℕ}

def input (e : SpendEntry) : Opening :=
  ⟨e.wit.sk, e.wit.salt, e.wit.inputValue, e.pub.assetId⟩

/-- The same input commitment cannot be consumed twice, even with different keys. -/
def spentTwice (L : CampaignLedger) :=
  ∃ i j : Fin L.spends.length, i ≠ j ∧
    (input (L.spends.get i)).digest = (input (L.spends.get j)).digest

def compareRows (rows : List (Opening × Digest24)) :=
  ((rows.product rows).find? fun e =>
    decide (e.1.1.words ≠ e.2.1.words ∧ e.1.2 = e.2.2)).map fun e => (e.1.1,e.2.1)

def settlementStep (a : Frame h k) (_ : List Target) : Program (Option (Opening × Opening)) := do
  return compareRows (← walk openingRow (a.ledger.spends.map input))

theorem settlementCount (a : Frame h k) :
    eval (execute settlementStep a) =
      (if a.enabled then compareRows (tabulateOpening (a.ledger.spends.map input)) else none,
       pathWork a + 3 * a.ledger.spends.length) := by
  have tab := eval_table openingRow (fun o => (o,o.digest)) 3 (fun _ => rfl)
  rw [eval_execute]
  simp only [settlementStep, eval_bind, tab, eval_pure, List.length_map,
    Nat.add_zero, tabulateOpening]

theorem settlementHit {L : CampaignLedger} (valid : LedgerValid (profile d1) L)
    (twice : spentTwice L) :
    ∃ pair, compareRows (tabulateOpening (L.spends.map input)) = some pair ∧
      Opening.collide pair := by
  obtain ⟨i,j,ne,same⟩ := twice
  let x := input (L.spends.get i)
  let y := input (L.spends.get j)
  have diff : x.words ≠ y.words := by
    intro eq
    apply valid.spendsDistinctNullifiers i j i.isLt j.isLt (fun e => ne (Fin.ext e))
    exact (valid.spendsValid i i.isLt).1.nullifierEq.trans
      ((congrArg nf eq).trans (valid.spendsValid j j.isLt).1.nullifierEq.symm)
  let rows := tabulateOpening (L.spends.map input)
  have mem (l : Fin L.spends.length) :
      (input (L.spends.get l), (input (L.spends.get l)).digest) ∈ rows :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.get_mem _ _))
  let test := fun e : (Opening × Digest24) × (Opening × Digest24) =>
    decide (e.1.1.words ≠ e.2.1.words ∧ e.1.2 = e.2.2)
  have hit : ((rows.product rows).find? test).isSome := by
    rw [List.find?_isSome]
    exact ⟨((x,x.digest),(y,y.digest)), List.mem_product.mpr ⟨mem i,mem j⟩,
      decide_eq_true ⟨diff,same⟩⟩
  obtain ⟨⟨u,v⟩,got⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨hu,hv⟩ := List.mem_product.mp (List.mem_of_find?_eq_some got)
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
  have found := List.find?_some got
  have validPair : a.words ≠ b.words ∧ a.digest = b.digest := of_decide_eq_true found
  exact ⟨(a,b),congrArg (Option.map fun e : (Opening × Digest24) × (Opening × Digest24) =>
    (e.1.1,e.2.1)) got, validPair⟩

/-- A supplied claim names two actual origins and provides their keys.
Producing the claim belongs to the upstream budget. -/
def claimStep (report : Frame h k → Claim) (a : Frame h k) (_ : List Target) :
    Program (Option NullifierPair) := pure (some (report a).pair)

theorem claimCount (report : Frame h k → Claim) (a : Frame h k) :
    eval (execute (claimStep report) a) =
      (if a.enabled then some (report a).pair else none, pathWork a) := by
  rw [eval_execute]
  simp only [claimStep, eval_pure, Nat.add_zero]

theorem claimHit {L : CampaignLedger} {c : Claim} (distinct : ¬ repeated L)
    (hit : c.hit L) : NullifierHashCR_24 c.pair := by
  obtain ⟨ha,hb,ne,_,_,eq⟩ := hit
  exact ⟨fun e => distinct ⟨_,ha,_,hb,ne,(joinInput_injective e).2⟩,eq⟩

variable {Ω α : Type} (law : PMF Ω) (front : Ω → Front h k)

def output (f : Step h k α) (z : Ω) := (finish f (start (front z))).1

theorem recorded (size : ∀ z, Limits n Q D T (start (front z)))
    (f : Step h k α)
    (cap : ∀ z, let a := (start (front z)).data
       (eval (execute f a)).2 ≤ pathWork a + 2*(T+k) + 3*(k+T)) :
    Costed (operational law front f) law (output front f) Q (auxCeiling n h k D T) := by
  refine ⟨fun z => (finish f (start (front z))).2, ⟨rfl,fun _ => rfl⟩, fun z => ?_⟩
  refine ⟨(size z).caller,?_⟩
  have sim := (size z).sim
  have setup := (size z).setup
  have batch := (size z).batch
  have lim := cap z
  simp only [finish, charge_append, price_calls, auxCeiling]
  omega

theorem settlementReceipt (size : ∀ z, Limits n Q D T (start (front z)))
    (slots : ∀ z, (start (front z)).data.ledger.spends.length ≤ k + T) :
    Costed (operational law front settlementStep) law (output front settlementStep)
      Q (auxCeiling n h k D T) := by
  apply recorded law front size
  intro z
  simp only [settlementCount]
  have := slots z
  omega

theorem claimReceipt (size : ∀ z, Limits n Q D T (start (front z)))
    (report : Frame h k → Claim) :
    Costed (operational law front (claimStep report)) law (output front (claimStep report))
      Q (auxCeiling n h k D T) := by
  apply recorded law front size
  intro z
  simp only [claimCount]
  omega

#print axioms settlementCount
#print axioms settlementHit
#print axioms claimCount
#print axioms claimHit
#print axioms recorded
#print axioms settlementReceipt
#print axioms claimReceipt
end V2Model.D1Route.Campaign
