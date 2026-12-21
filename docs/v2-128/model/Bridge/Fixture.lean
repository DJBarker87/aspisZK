import model.Pin3Witness

noncomputable section
namespace V2Model.Bridge
open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


/- Populate just the cells mentioned by Pin3TraceExtra. All ten words
of the change and recipient salts occur in the transfer case. -/
def extraRows (cap recipient : Payment.Digest) (input output : M) : Witness M :=
  fun c j =>
    let r := (number j).val
    let k := c.val
    if r = 427 then cap ⟨(k-14)%10,by omega⟩
    else if r = 492 then cap ⟨(k-10)%10,by omega⟩
    else if r = 508 then cap ⟨(4+k)%10,by omega⟩
    else if r = 444 then recipient ⟨(k-10)%10,by omega⟩
    else if r = 460 then recipient ⟨(4+k)%10,by omega⟩
    else if r = 43 then input
    else if r = 540 then output
    else if r = 1019 then
      if k = 0 then input else if k = 1 then input⁻¹ else if k = 2 then output else output⁻¹
    else 0

theorem extraRows_valid (s : Statement) (cap recipient : Payment.Digest) (input output : M)
    (x : input ≠ 0) (y : output ≠ 0)
    (hr : ∀ i, recipient i = cap i + recipientSaltOffset24 i) :
    Pin3TraceExtra s (extraRows cap recipient input output) := by
  constructor
  · intro i
    fin_cases i <;> simp [traceCellM, extraRows]
  · intro i
    fin_cases i <;> simp [traceCellM, extraRows]
  · intro _ i
    fin_cases i <;> simp [traceCellM, extraRows,hr]
  · intro _ i
    fin_cases i <;> simp [traceCellM, extraRows,hr]
  · simp [traceCellM,extraRows]
  · simp [traceCellM,extraRows]
  · simp [traceCellM,extraRows,x]
  · simp [traceCellM,extraRows,y]

def fixtureRows := extraRows demoSpend0.wit.changeSalt demoSpend0.wit.recipientSalt
  (inputCommitment24 modelPoseidon24Ops demoSpend0.pub demoSpend0.wit 9)
  (recipientCommitment24 modelPoseidon24Ops demoSpend0.pub demoSpend0.wit 9)

/-- The concrete transfer supplies both nonzero sentinel limbs and
all salt words. The extra equations hold even with both recipient links enabled. -/
theorem fixture_valid (s : Statement) :
    ProfileSpendRelation (pin3Profile modelPoseidon24Ops v2FaerieSaltSpec) demoSpend0.pub demoSpend0.wit ∧
    Pin3TraceExtra {s with transfer := true} fixtureRows := by
  refine ⟨demoPin3Ledger_valid.spendsValid 0 (by decide), ?_⟩
  exact extraRows_valid _ _ _ _ _ demoDep0_sentinel demoSpend0_recipient_sentinel (fun _ => rfl)

#print axioms fixture_valid
end V2Model.Bridge
