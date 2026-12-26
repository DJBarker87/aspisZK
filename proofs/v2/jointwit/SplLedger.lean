import SplPath


noncomputable section
namespace V2.JointWitness
open Aeneas Aeneas.Std
open Sound.RO Sound.RO.Exchange Sound.IOP Sound.RO.Exchange.Strict.Run
open Compose Redirect2 Campaign SimSound3 Cost2 V2Model V2Model.Bridge
open Funds.BoundedCollision Funds.MerkleForest24 Funds.UtxoConservation24
open Funds2.RuntimeRows24 Funds5 Funds5P Funds10 Funds11 Funds11.NonVacuity
open Funds12 Funds12.Step3Discharge Refine.Rev
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
attribute [local irreducible] byteRun

namespace SplPath
variable {p sys token inc master sv cb rb cl}
  (a : SplPath p sys token inc master sv cb rb cl)
local notation "G" => a.experiment
local notation "expt" => a.experiment.toExperiment

theorem consistent : Refine.Fwd8.TraceConsistent a.full := by
  rw [← a.replay]
  exact fun {_ _ _} => byteRun_consistent _ _ _ _ _ _

theorem onTrace (b : TrialSample) (h : ((expt).out b).1 = a.full) :
    (expt).run b = ⟨a.start,a.finish,a.events⟩ := ite_eq_left h

theorem offTrace (b : TrialSample) (h : ((expt).out b).1 ≠ a.full) :
    (expt).run b = ⟨a.start,a.start,[]⟩ := ite_eq_right h

theorem spends (b : TrialSample) (q : Query) :
    q ∈ (expt).spends b ↔ ((expt).out b).1 = a.full ∧ (q = a.tr ∨ q = a.wd) := by
  unfold Experiment.spends
  by_cases h : ((expt).out b).1 = a.full
  · rw [a.onTrace b h]
    simp [events,logOf,queries,h]
  · rw [a.offTrace b h]
    simp [logOf,h]

theorem runtime (sdk : AdoptedV1SdkRows24 p sys cb rb cl) (va : VerifierAllocations) :
    GenesisExecutedVisibleRuntime G a.spec := by
  have gen : ∀ b, ∃ before, As2iGenesis24 p sys a.spec ⟨sv.vaultKey,false⟩ cb cl
      before ((expt).run b).initial := by
    intro b
    refine ⟨a.pre,?_⟩
    by_cases h : ((expt).out b).1 = a.full
    · rw [a.onTrace b h]; exact a.genesis
    · rw [a.offTrace b h]; exact a.genesis
  have phys : ∀ b, PhysicalHistoryW24 p sys a.spec cb cl
      ((expt).run b).initial ((expt).run b).final ((expt).run b).events := by
    intro b
    by_cases h : ((expt).out b).1 = a.full
    · rw [a.onTrace b h]; exact a.physical
    · rw [a.offTrace b h]; exact .nil _
  refine ⟨sdk,va,gen,phys,?_,?_⟩
  · intro b q mem
    have acc := acceptedW24On_of_genesis_history (expt) sdk gen phys b q mem
    obtain ⟨hit,hq⟩ := (a.spends b q).mp mem
    dsimp only
    intro c inv
    rw [hit]
    rcases hq with rfl | rfl
    · have eq := a.send.unique _ _ acc
      rw [eq] at inv
      exact (invokedOn_unique inv a.send.invoked.1).symm ▸ a.send.recorded
    · have eq := a.draw.unique _ _ acc
      rw [eq] at inv
      exact (invokedOn_unique inv a.draw.invoked.1).symm ▸ a.draw.recorded
  · intro b q mem
    have acc := acceptedW24On_of_genesis_history (expt) sdk gen phys b q mem
    obtain ⟨c,hc,_⟩ := invokedOn_of_acceptedOn acc
    rcases ((a.spends b q).mp mem).2 with rfl | rfl
    · refine ⟨0,c,hc,?_⟩
      rw [a.send.unique _ _ acc] at hc
      rw [invokedOn_unique hc a.send.invoked.1]
      rfl
    · refine ⟨1,c,hc,?_⟩
      rw [a.draw.unique _ _ acc] at hc
      rw [invokedOn_unique hc a.draw.invoked.1]
      rfl

def beforeTransfer := singleDepositLanes24 a.owner depositAmt1000 a.asset a.salt
def transferPub := publicPaymentOfValidated (offerOfCall a.send.call).pay _ (a.send.valid a.consistent)
def drawPub := publicPaymentOfValidated (offerOfCall a.draw.call).pay _ (a.draw.valid a.consistent)
def afterTransfer := match terminalPairLeaf24 modelPoseidon24Ops a.transferPub with
  | some lf => Function.update a.beforeTransfer 3 (a.beforeTransfer 3 ++ [lf])
  | none => a.beforeTransfer
def ledger : List LedgerEvent24 :=
  [.deposit 0 a.owner depositAmt1000 a.asset a.salt, .checkpoint a.beforeTransfer,
    .terminal 3 a.transferPub, .checkpoint a.afterTransfer, .terminal 3 a.drawPub]
def history (b : TrialSample) := if ((expt).out b).1 = a.full then a.ledger else []
def indices (b : TrialSample) (i : Nat) : Option (Fin 2) :=
  if ((expt).out b).1 = a.full then
    if i = 4 then some 1 else if i = 2 then some 0 else none
  else none

theorem ordered (sdk : AdoptedV1SdkRows24 p sys cb rb cl) (b : TrialSample) :
    ∃ lanes cks, AuthenticatedHistoryPostW24 (expt) a.spec master b ((expt).run b).initial
      ((expt).run b).final lanes cks ((expt).run b).events (a.history b) (a.indices b) := by
  by_cases h : ((expt).out b).1 = a.full
  · have ht : (expt).trace b = a.full := h
    have x := a.send.authorise (E := expt) b 0 rfl rfl rfl
      ((a.spends b _).mpr ⟨h,.inl rfl⟩) rfl ht a.consistent
    have y := a.draw.authorise (E := expt) b 1 rfl rfl rfl
      ((a.spends b _).mpr ⟨h,.inr rfl⟩) rfl ht a.consistent
    have l0 : Function.update (fun _ : Fin 8 => ([] : List Digest24)) 0
        ([] ++ [pairLeafCompress24 modelPoseidon24Ops
          (modelPoseidon24Ops.noteCommitment a.owner (depositAmt1000.val : M24) a.asset a.salt)
          zeroDigest24 false]) = a.beforeTransfer := by
      funext l
      by_cases hl : l = 0
      · subst l; simp [beforeTransfer,singleDepositLanes24]
      · simp [beforeTransfer,singleDepositLanes24,hl]
    have d := AuthenticatedHistoryPostW24.deposit (E := expt) (spec := a.spec)
      (masterKey := master) (sSample := b) (sInit := a.start) .nil a.deposit a.depositLink
    rw [l0] at d
    have f := AuthenticatedHistoryPostW24.checkpoint d a.ck0 a.ck0Link
    obtain ⟨t⟩ := asq2_execution_of_processAtPhysicalW24 sdk (a.send.step inc)
    obtain ⟨w⟩ := asq2_execution_of_processAtPhysicalW24 sdk (a.draw.step inc)
    have u := AuthenticatedHistoryPostW24.spend (laneId := 3) f (a.send.step inc)
      ⟨t,a.send.lane t⟩ x (a.send.valid a.consistent)
    have v := AuthenticatedHistoryPostW24.checkpoint u a.ck1 a.ck1Link
    have z := AuthenticatedHistoryPostW24.spend (laneId := 3) v (a.draw.step inc)
      ⟨w,a.draw.lane w⟩ y (a.draw.valid a.consistent)
    rw [a.onTrace b h, history, ite_eq_left h, show a.indices b =
        (fun i => if i = 4 then some 1 else if i = 2 then some 0 else none) by
          funext i; simp [indices,h]]
    exact ⟨_,_,z⟩
  · rw [a.offTrace b h, history, ite_eq_right h, show a.indices b = (fun _ => none) by
          funext i; simp [indices,h]]
    exact ⟨_,_,.nil⟩

theorem context (sdk : AdoptedV1SdkRows24 p sys cb rb cl) :
    GenesisOrderedNoteContext sparseLedgerMeter (expt) a.spec master a.history a.indices
      (2^96-8192) 8192 := by
  refine ⟨a.ordered sdk,?_,sparseLedgerMeter_game modelPoseidon24Ops,
    sparse_paid (expt) a.full a.nonempty (fun _ => List.Sublist.refl _) a.history _
      (fun _ h => ite_eq_right h) (by omega)⟩
  intro b
  by_cases h : ((expt).out b).1 = a.full
  · rw [history, ite_eq_left h, ledger]
    have small : ∀ l, a.beforeTransfer l = [] ∨ ∃ lf, a.beforeTransfer l = [lf] := by
      intro l
      by_cases hl : l = 0
      · right; subst l; simp [beforeTransfer,singleDepositLanes24]
      · left; simp [beforeTransfer,singleDepositLanes24,hl]
    apply charge24_le_of_5event _ _ _ _ _ _ _ _ small
    intro l
    unfold afterTransfer
    cases terminalPairLeaf24 modelPoseidon24Ops a.transferPub
    · exact small l
    · by_cases hl : l = 3
      · right; subst l; simp [beforeTransfer,singleDepositLanes24]
      · simpa [hl] using small l
  · rw [history, ite_eq_right h, charge24_empty]; omega

#print axioms runtime
#print axioms ordered
#print axioms context
end SplPath
end V2.JointWitness
