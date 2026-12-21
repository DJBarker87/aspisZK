import b3model.Adaptive

noncomputable section
namespace V2Model.B3
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- The change opening witnesses a computed child in both variants. -/
def fromOutput (p : PublicPayment) {w : SpendWitnessB3} (h : Spend (pubOf p) w) : Child where
  pair := output p.data.toStatement
  slot := p.data.transfer
  owner := w.changeOwner
  value := w.changeValue
  asset := (pubOf p).assetId
  salt := w.changeSalt
  enabled ht := by simp [output,ht]
  computed := by
    have he : p.data.change = changeCommitmentB3 modelPoseidon24Ops (pubOf p) w := h.1.changeEq
    cases ht : p.data.transfer <;> simp [output,PairLeafB3.selectedCommitment,ht] <;> exact he

def fromDeposit (d : DepositNote) : Child :=
  ⟨⟨d.commitment modelPoseidon24Ops,zeroDigest24,false⟩,false,
   d.owner,d.value,d.assetId,d.salt,fun h => h,rfl⟩

variable {I V : Type} {h n r k : ℕ} (g : Game d1 I V h n r k)

structure Menu (geo : Geometry M F G) where
  rows : Keys h → I → Witness M
  valid : ∀ x i, Valid (baseB3 (g.wallet x i).data.toStatement geo) (rows x i)
  key : ∀ x i, rowDigest (rows x i) 12 0 = x (g.spend x i).key
  salt : ∀ x i, noteSalt (rows x i) 28 = (g.spend x i).path.salt d1 x

variable {geo : Geometry M F G} (m : Menu g geo)

def walletOfAir (m : Menu g geo) : Wallet g := by
  have h := fun x i => readRows_valid geo (g.wallet x i).data _ (m.rows x i)
    ((validated _ _).mpr ⟨(g.wallet x i).valid,rfl⟩) (m.valid x i)
  exact ⟨fun x i => readRows (g.wallet x i).data.toStatement (m.rows x i),
    fun x i => (h x i).1,
    fun x i => (h x i).2.1.trans (m.key x i),
    fun x i => (h x i).2.2.1.trans (m.salt x i)⟩

theorem appended (x : Keys h) (i : I) :
    rowDigest (m.rows x i) 539 0 =
      (fromOutput (g.wallet x i) ((walletOfAir g m).valid x i)).pair.hash :=
  outputHash (m.valid x i)

variable (R : Recovery g)
def offered (z : Sample h n r) (i : Fin k) := (plan g z.1).submit (view g R z) i

/-- This premise includes byte replays. A fresh-offer extractor alone does
not supply the rows for all accepted offers. -/
def Recovered (geo : Geometry M F G) :=
  ∀ z, R.ok z.1 z.2 → ∀ i, let a := offered g R z i
    g.accept (view g R z).1 a → validPublic a.pay ∧ ∃ w, Valid (baseB3 a.pay.toStatement geo) w

theorem entriesOfAir (defaultEntry : SpendEntryB3) (rec : Recovered g R geo) :
    ∃ E : SpendsB3 g R, BoundEntries g R E ∧
      ∀ z i, ¬ (R.ok z.1 z.2 ∧ g.accept (view g R z).1 (offered g R z i)) →
        E.extractB3 z i = defaultEntry := by
  have all : ∀ z i, ∃ e : SpendEntryB3,
      (R.ok z.1 z.2 → g.accept (view g R z).1 (offered g R z i) →
        ∃ hv : validate (offered g R z i).pay = some (offered g R z i).pay.toStatement,
          e.pub = publicPaymentOfValidated _ _ hv ∧ Spend e.pub e.wit) ∧
      (¬ (R.ok z.1 z.2 ∧ g.accept (view g R z).1 (offered g R z i)) → e = defaultEntry) := by
    intro z i
    by_cases ok : R.ok z.1 z.2 ∧ g.accept (view g R z).1 (offered g R z i)
    · obtain ⟨pub,w,hw⟩ := rec z ok.1 i ok.2
      have hv := (validated _ _).mpr ⟨pub,rfl⟩
      obtain ⟨wit,hsp,_⟩ := spendOfAir geo _ _ w hv hw
      exact ⟨⟨_,wit⟩,fun _ _ => ⟨hv,rfl,hsp⟩,fun h => (h ok).elim⟩
    · exact ⟨defaultEntry,fun a b => (ok ⟨a,b⟩).elim,fun _ => rfl⟩
  choose e spec dflt using all
  refine ⟨⟨e,?_⟩,?_,dflt⟩
  · intro z ok i a acc
    obtain ⟨hv,he,hsp⟩ := spec z i ok acc
    exact ⟨congrArg PublicPayment24.nullifier he,hsp⟩
  · intro z ok i a acc
    obtain ⟨hv,he,_⟩ := spec z i ok acc
    exact ⟨hv,he⟩

#print axioms fromOutput
#print axioms fromDeposit
#print axioms walletOfAir
#print axioms appended
#print axioms entriesOfAir
end V2Model.B3
