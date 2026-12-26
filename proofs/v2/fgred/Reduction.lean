import fgred.Ledger
import model4.Work

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
open V2.Campaign V2.SimSound3 V2Model.Work

def SaltFamilyCR_24 (f : Derive) (p : Tag × Tag) :=
  p.1.valid ∧ p.2.valid ∧ p.1 ≠ p.2 ∧ p.1.eval f = p.2.eval f

def NullifierHashCR_24 (p : NullifierPair) := p.valid

def repeated (L : CampaignLedger) :=
  ∃ a ∈ notes L, ∃ b ∈ notes L, a.origin ≠ b.origin ∧ a.salt = b.salt

def duplicate (L : CampaignLedger) :=
  ∃ a ∈ notes L, ∃ b ∈ notes L,
    a.origin ≠ b.origin ∧ (a.owner, a.salt) = (b.owner, b.salt)

/-- Materialise the extracted ledger once. Searching its stored fields needs
no new calls to the permutation or the SHA oracle. -/
def findPair (L : CampaignLedger) :=
  ((notes L).product (notes L)).find? fun p =>
    decide (p.1.origin ≠ p.2.origin ∧ p.1.salt = p.2.salt)

def reduceSalt (L : CampaignLedger) : Option (Tag × Tag) := do
  let (a,b) ← findPair L
  return (← lookup L a.origin, ← lookup L b.origin)

theorem extract {L : CampaignLedger} {f : Derive} (v : LedgerValid (profile f) L)
    (bad : repeated L) : ∃ p, reduceSalt L = some p ∧ SaltFamilyCR_24 f p := by
  obtain ⟨a,ha,b,hb,ne,eq⟩ := bad
  have hit : (findPair L).isSome := by
    rw [findPair,List.find?_isSome]
    exact ⟨(a,b),List.mem_product.mpr ⟨ha,hb⟩,decide_eq_true ⟨ne,eq⟩⟩
  obtain ⟨⟨c,d⟩,h⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨hc,hd⟩ := List.mem_product.mp (List.mem_of_find?_eq_some h)
  have found := List.find?_some h
  have same : c.origin ≠ d.origin ∧ c.salt = d.salt := of_decide_eq_true found
  obtain ⟨t,rt,atc,vt,et⟩ := source v hc
  obtain ⟨u,ru,atd,vu,eu⟩ := source v hd
  exact ⟨(t,u),by simp [reduceSalt,h,rt,ru],vt,vu,
    fun e => same.1 (unique v atc atd e),et.trans (same.2.trans eu.symm)⟩

/-- A nullifier claim supplies both openings. The salt search requires no claim. -/
structure Claim where
  a : CreatedNote
  b : CreatedNote
  x : Digest24
  y : Digest24

def Claim.pair (c : Claim) : NullifierPair :=
  ⟨joinInput c.x c.a.salt,joinInput c.y c.b.salt⟩

def Claim.hit (L : CampaignLedger) (c : Claim) :=
  c.a ∈ notes L ∧ c.b ∈ notes L ∧ c.a.origin ≠ c.b.origin ∧
    SpendableBy modelPoseidon24Ops c.a c.x ∧ SpendableBy modelPoseidon24Ops c.b c.y ∧
    nf c.pair.x₁ = nf c.pair.x₂

def success {Ω α : Type} (a : Ω → Option α) (win : α → Prop) (z : Ω) :=
  ∃ p, a z = some p ∧ win p

variable {Ω : Type} {k Q u : ℕ}

/-- The execution relation certifies the complete log for the caller,
auxiliary code and extraction before the final pair check. -/
abbrev Runs (Ω α : Type) (k : ℕ) :=
  PMF Ω → (Ω → Option α) → (Ω → Receipt k) → Prop

def Costed {α : Type} (E : Runs Ω α k) (μ : PMF Ω) (a : Ω → Option α) (Q u : ℕ) :=
  ∃ log, E μ a log ∧ ∀ z, charge (log z).caller ≤ Q ∧
    charge (log z).extra + charge (log z).batch ≤ u

def checkedTotal (r : Receipt k) (c : ℕ) :=
  r.total + charge (List.replicate c (Call.permute (k := k) .outside))

def CR {α : Type} (E : Runs Ω α k) (win : α → Prop) (check : ℕ) (bound : ℕ → ℝ) :=
  ∀ μ a log t, E μ a log → (∀ z, checkedTotal (log z) check ≤ t) →
    mass μ (success a win) ≤ bound t

theorem budget {α : Type} {E : Runs Ω α k} {win : α → Prop} {c : ℕ}
    {B : ℕ → ℝ} {a : Ω → Option α} {μ : PMF Ω} (cr : CR E win c B)
    (cost : Costed E μ a Q u) : mass μ (success a win) ≤ B (Q+u+c) := by
  obtain ⟨l,run,h⟩ := cost
  apply cr μ a l _ run
  intro z
  obtain ⟨p,q⟩ := h z
  have extra : Work.charge (List.replicate c (Call.permute (k := k) .outside)) = c := by
    simp [Work.charge, Work.price]
  rw [checkedTotal, Receipt.total, extra]
  omega

variable (f : Derive) (μ : PMF Ω) (ledger : Ω → CampaignLedger)
    (claim : Ω → Claim) {S : Runs Ω (Tag × Tag) k} {N : Runs Ω NullifierPair k}
    {B C : ℕ → ℝ} {c : ℕ}

/-- The event covers the entire realised ledger of one pool, including all
deposits. Invalid or unextracted histories require a separate recovery bound. -/
theorem family (salt : CR S (SaltFamilyCR_24 f) c B)
    (rs : Costed S μ (reduceSalt ∘ ledger) Q u) :
    mass μ (fun z => LedgerValid (profile f) (ledger z) ∧ duplicate (ledger z)) ≤
      B (Q+u+c) := by
  refine (yes_pure_decide_le μ _ _ ?_).trans (budget salt rs)
  rintro z ⟨v,a,ha,b,hb,ne,eq⟩
  exact extract v ⟨a,ha,b,hb,ne,(Prod.mk.inj eq).2⟩

theorem joint (salt : CR S (SaltFamilyCR_24 f) c B)
    (null : CR N NullifierHashCR_24 4 C)
    (rs : Costed S μ (reduceSalt ∘ ledger) Q u)
    (rn : Costed N μ (fun z => some (claim z).pair) Q u) :
    mass μ (fun z => LedgerValid (profile f) (ledger z) ∧
      (duplicate (ledger z) ∨ (claim z).hit (ledger z))) ≤
      min 1 (B (Q+u+c) + C (Q+u+4)) := by
  refine le_min (yes_le_one _) ((splitMass μ _ _ _ ?_).trans
    (add_le_add (budget salt rs) (budget null rn)))
  rintro z ⟨v,dup|hit⟩
  · obtain ⟨a,ha,b,hb,ne,eq⟩ := dup
    exact .inl (extract v ⟨a,ha,b,hb,ne,(Prod.mk.inj eq).2⟩)
  · obtain ⟨ha,hb,ne,_,_,eq⟩ := hit
    by_cases h : (claim z).pair.x₁ = (claim z).pair.x₂
    · exact .inl (extract v ⟨_,ha,_,hb,ne,(joinInput_injective h).2⟩)
    · exact .inr ⟨_,rfl,h,eq⟩

theorem pin5Family (salt : CR S (SaltFamilyCR_24 offset) 4 B)
    (rs : Costed S μ (reduceSalt ∘ ledger) Q u) :
    mass μ (fun z => LedgerValid (profile offset) (ledger z) ∧ duplicate (ledger z)) ≤
      B (Q+u+4) :=
  family offset μ ledger salt rs

theorem d1Family (salt : CR S (SaltFamilyCR_24 d1) 6 B)
    (rs : Costed S μ (reduceSalt ∘ ledger) Q u) :
    mass μ (fun z => LedgerValid (profile d1) (ledger z) ∧ duplicate (ledger z)) ≤
      B (Q+u+6) := family d1 μ ledger salt rs

#print axioms extract
#print axioms budget
#print axioms family
#print axioms joint
#print axioms pin5Family
#print axioms d1Family
end V2Model.FG
