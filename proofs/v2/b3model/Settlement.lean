import b3model.Model
import b3model.Figures

noncomputable section
namespace V2Model.B3.Settlement
open V2.Cost2 V2.Sound.Geom V2.ZK3.Campaign.Seeded.Online.Wire
open FG Redirect3 V2.ZK3 V2.Cost2.Security V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

-- The settlement scan also includes earlier authenticated entries.

def input (e : SpendEntryB3) : Opening :=
  ⟨e.wit.sk, e.wit.salt, e.wit.inputValue, e.pub.assetId⟩

/-- The same input commitment cannot be consumed twice, even with different keys. -/
def spentTwice (L : CampaignLedgerB3) :=
  ∃ i j : Fin L.spends.length, i ≠ j ∧
    (input (L.spends.get i)).digest = (input (L.spends.get j)).digest

def compareRows (rows : List (Opening × Digest24)) :=
  ((rows.product rows).find? fun e =>
    decide (e.1.1.words ≠ e.2.1.words ∧ e.1.2 = e.2.2)).map fun e => (e.1.1,e.2.1)

theorem settlementHit {L : CampaignLedgerB3} (valid : LedgerValidB3 d1 L)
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

def reported (L : CampaignLedgerB3) (c : Claim) :=
  c.a ∈ notesB3 L ∧ c.b ∈ notesB3 L ∧ c.a.origin ≠ c.b.origin ∧
    SpendableBy modelPoseidon24Ops c.a c.x ∧ SpendableBy modelPoseidon24Ops c.b c.y ∧
    nf c.pair.x₁ = nf c.pair.x₂

theorem claimHit {L : CampaignLedgerB3} {c : Claim} (distinct : ¬ repeatedB3 L)
    (hit : reported L c) : NullifierHashCR_24 c.pair := by
  obtain ⟨ha,hb,ne,_,_,eq⟩ := hit
  exact ⟨fun e => distinct ⟨_,ha,_,hb,ne,(joinInput_injective e).2⟩,eq⟩

variable {I V : Type} {h n r k Q u m : ℕ} (g : Game d1 I V h n r k)
    (R : Recovery g) (H : HistoryB3 g R) (E : SpendsB3 g R)
    (report : Sample h n r → Claim)

def scan (z : Sample h n r) :=
  compareRows (tabulateOpening ((H.ledger z).spends.map input))

def failure (x : Keys h) (v : View I) :=
  win g x v ∨ ¬ ∃ sw ∈ (simWorldLaw v2EquivF_comp n r).support,
    let z := (x,sw)
    let L := H.ledger z
    view g R z = v ∧ R.ok x sw ∧ LedgerValidB3 d1 L ∧
    ¬ repeatedB3 L ∧ intact g R H E z ∧ ¬ spentTwice L ∧ ¬ reported L (report z) ∧
    ∀ i, let a := (plan g x).submit v i
         g.accept v.1 a → ∃ hv : V2.Sound.IOP.Payment.validate a.pay = some a.pay.toStatement,
           let e := E.extractB3 z i
           e.pub = publicPaymentOfValidated _ _ hv ∧ Spend e.pub e.wit

def losses (z : Sample h n r) :=
  extendedB3 g R H E z ∨
  NullifierHashCR_24 (report z).pair ∨ success (scan g R H) Opening.collide z

theorem reduce (reg : Complete g R H) (bound : BoundEntries g R E)
    (x : Keys h) (sw : Live.Tape n r) (hs : sw ∈ (simWorldLaw v2EquivF_comp n r).support)
    (bad : failure g R H E report x (view g R (x,sw))) (ok : R.ok x sw) :
    losses g R H E report (x,sw) := by
  let z := (x,sw)
  by_cases red : win g x (view g R z)
  · exact .inl (.inl (classifyB3 g R H z ok red))
  have valid := H.valid z ok
  by_cases repeated : repeatedB3 (H.ledger z)
  · exact .inl (.inl (.inr (.inr (extractB3 valid repeated))))
  by_cases twice : spentTwice (H.ledger z)
  · exact .inr (.inr (settlementHit valid twice))
  by_cases hit : reported (H.ledger z) (report z)
  · exact .inr (.inl (claimHit repeated hit))
  by_cases theft : theftB3 g R H E z
  · exact .inl (.inr ((consumptionB3 g R H E z ok theft).resolve_left red))
  exfalso
  apply bad.resolve_left red
  refine ⟨sw,hs,rfl,ok,valid,repeated,?_,twice,hit,?_⟩
  · intro i a e acc c hc j own same
    obtain ⟨b,hb,orig,key,salt⟩ := reg z ok c hc j own
    by_contra denied
    have unauth : ¬ authorised g x (view g R z) b a := by
      rintro ⟨l,hl,eq,bytes⟩
      exact denied ⟨l,hl,eq.trans orig,bytes⟩
    rcases same with cm | nfEq
    · have own' : c.owner = owner (x b.key) := by rw [key]; exact own
      exact theft ⟨i,acc,b,hb,c,hc,orig.symm,salt.symm,own',cm,unauth⟩
    · exact red ⟨i,acc,b,hb,by rw [Note.input,key,salt]; exact nfEq,unauth⟩
  · intro i a acc
    obtain ⟨hv,he⟩ := bound z ok i acc
    exact ⟨hv,he,(E.correct z ok i acc).2⟩

variable (law : PMF (Keys h)) (A : Experiment g)
local notation "μ" => Live.simTapeJoint law n r

theorem combined {curve : ℕ → ℚ} (reg : Complete g R H) (bound : BoundEntries g R E)
    (a : Meter g A law Q) (b : Replay g A R Q)
    (risk : Risk g R H E law Q u m curve)
    (claim : mass μ (fun z => NullifierHashCR_24 (report z).pair) ≤ (crBound (Q+u+4) : ℝ))
    (spent : mass μ (success (scan g R H) Opening.collide) ≤ (curve (Q+u+6) : ℝ)) :
    mass (Live.jointCampaign law A.real) (liftEvent (V := V) (failure g R H E report)) ≤
      Figures.total n Q u (keyCost (h+5*m) h k (Q+u) 6) curve := by
  refine le_min (yes_le_one _) ?_
  have t := transferB3 g R law A.real (simulation g A law R a b)
    (failure g R H E report) (losses g R H E report) (reduce g R H E report reg bound)
  have j := splitMass μ (extendedB3 g R H E) (gamesB3 g R H) (bindingHitB3 g R H E) (fun _ e => e)
  have s := splitMass μ (losses g R H E report) (extendedB3 g R H E)
    (fun z => NullifierHashCR_24 (report z).pair ∨ success (scan g R H) Opening.collide z)
    (fun _ e => e)
  have d := splitMass μ (fun z => NullifierHashCR_24 (report z).pair ∨ success (scan g R H) Opening.collide z)
    (fun z => NullifierHashCR_24 (report z).pair) (success (scan g R H) Opening.collide) (fun _ e => e)
  exact (t.trans (add_le_add le_rfl (s.trans (add_le_add (j.trans
    (add_le_add risk.games risk.binding)) (d.trans (add_le_add claim spent)))))).trans_eq (by ring)

#print axioms settlementHit
#print axioms claimHit
#print axioms reduce
#print axioms combined
end V2Model.B3.Settlement
