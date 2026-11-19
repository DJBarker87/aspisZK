import AspisRR173Terminal
import AspisRR173Background
import AspisRR170CampaignCollision

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace AspisRR.Round174
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round102.install Round163Core.indexedValue
  Round163Core.indexedLog Round168.Fixed.campaign Round168.campaign

abbrev B : Nat := 524284
abbrev perCall : Nat := 262142

/-- The two opened positions are outside this fixed sampling carrier. -/
def hiddenCoord (j : Fin B) : Fin Round168.Fixed.N :=
  ⟨(j.val / perCall)*Round168.Fixed.L + (j.val % perCall + 2),by
    have := j.isLt
    dsimp [B,perCall,Round168.Fixed.N,Round168.Fixed.L] at *
    omega⟩

def hiddenIndex (a : Fin 2) (p : Fin Round168.Fixed.L) (unopened : 2 ≤ p.val) : Fin B :=
  ⟨a.val*perCall+(p.val-2),by
    have := a.isLt
    have := p.isLt
    dsimp [B,perCall,Round168.Fixed.L] at *
    omega⟩

theorem hiddenCoord_parts (j : Fin B) :
    (hiddenCoord j).val / Round168.Fixed.L = j.val / perCall ∧
    (hiddenCoord j).val % Round168.Fixed.L = j.val % perCall + 2 := by
  have := j.isLt
  dsimp [hiddenCoord,B,perCall,Round168.Fixed.L] at *
  omega

theorem hiddenCoord_injective : Function.Injective hiddenCoord := by
  intro i j eq
  have v := congrArg Fin.val eq
  have hi := hiddenCoord_parts i
  have hj := hiddenCoord_parts j
  have di : i.val / perCall = j.val / perCall := by rw [← hi.1,← hj.1,v]
  have mi : i.val % perCall = j.val % perCall := by rw [v] at hi; omega
  apply Fin.ext
  dsimp [perCall] at *
  omega

theorem hiddenIndex_parts (a : Fin 2) (p : Fin Round168.Fixed.L) (h : 2 ≤ p.val) :
    (hiddenCoord (hiddenIndex a p h)).val = a.val*Round168.Fixed.L+p.val := by
  have := a.isLt
  have := p.isLt
  dsimp [hiddenCoord,hiddenIndex,perCall,Round168.Fixed.L] at *
  omega

/-- Literal eligibility, with the existing clean-branch indicator retained. -/
theorem eligible_iff_unopened (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round173.queryCap
      (run H (Round168.Fixed.campaign tape f D))) (a : Fin 2)
    (p : Fin Round168.Fixed.L) :
    p ∈ Round173.eligible tape H a ↔ 2 ≤ p.val := by
  rw [Round173.eligible_exact tape H a (by
    intro p q eq
    have inj := Round173.campaign_labels_injective tape f D iv H clean
    have same : (a,p) = (a,q) := inj (a₁ := (a,p)) (a₂ := (a,q)) eq
    exact congrArg Prod.snd same)]
  simp only [Finset.mem_sdiff,Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,
    true_and,Fin.ext_iff]
  omega

/-- Exactly the unopened coordinates are installed; salts remain first-stage
coordinates and the four opened leaf answers remain in the lazy remainder. -/
def hiddenAddress (salt : Fin Round168.Fixed.N → State) (j : Fin B) : Bytes :=
  Round168.leafAddress salt (hiddenCoord j)

theorem hiddenAddress_injective (salt : Fin Round168.Fixed.N → State)
    (good : Function.Injective salt) : Function.Injective (hiddenAddress salt) :=
  (Round166.leafAddress_injective salt good).comp hiddenCoord_injective

def stagedTable (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin B → State) : Table Bytes State :=
  Round102.install (hiddenAddress salt) labels
    (Round102.install (Round168.address coins) salt emptyTable)

/-- Complete-view equality, for every program, including unrestricted
continuations. There is no finite byte-string oracle or view quotient. -/
theorem eligible_presampling {O : Type} (coins : Fin Round168.coinCount)
    (p : Program Bytes State O) (score : View Bytes State O → ℚ) :
    lazyMean p emptyTable score = mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then mean (fun labels : Fin B → State =>
        lazyMean p (stagedTable coins salt labels) score)
      else lazyMean p (Round102.install (Round168.address coins) salt emptyTable) score) := by
  have law := Round166.adaptive_presampling Round168.Fixed.N B (Round168.address coins)
    hiddenAddress (fun salt => Function.Injective salt)
    (Round168.Fixed.address_injective _) hiddenAddress_injective
    (fun salt _ i j => Round168.derivation_leaf_separate coins salt i (hiddenCoord j))
    p emptyTable (fun _ => rfl) (fun _ _ _ => rfl) score
  convert law using 1
  apply mean_congr
  intro salt
  by_cases hs : Function.Injective salt
  · simp only [if_pos hs]
    rfl
  · simp only [if_neg hs]

/-- All staged samples obey their intended first- and second-stage cells. -/
theorem staged_values (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin B → State)
    (good : Function.Injective salt) (H : Bytes → State) :
    (∀ i, complete (stagedTable coins salt labels) H (Round168.address coins i) = salt i) ∧
    (∀ j, complete (stagedTable coins salt labels) H (hiddenAddress salt j) = labels j) :=
  Round166.staged_answers Round168.Fixed.N B (Round168.address coins) (hiddenAddress salt)
    (Round168.Fixed.address_injective _) (hiddenAddress_injective salt good)
    (fun i j => Round168.derivation_leaf_separate coins salt i (hiddenCoord j))
    salt labels emptyTable H

/-- The adaptive address is the actual honest leaf address, not an auxiliary
salt target. This statement installs only the unopened answers. -/
theorem actual_hidden_address (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin B → State)
    (good : Function.Injective salt) (H : Bytes → State) (j : Fin B) :
    let K := complete (stagedTable coins salt labels) H
    let t := Round168.expand (Round168.decodeCoins coins)
    Round168.Fixed.indexedAddress t (Round156.base ((hiddenCoord j).val / Round168.Fixed.L)) K
      ((hiddenCoord j).val % Round168.Fixed.L) = hiddenAddress salt j := by
  intro K t
  let i := hiddenCoord j
  have atSalt := (staged_values coins salt labels good H).1 i
  have ha : i.val / Round168.Fixed.L = 0 ∨ i.val / Round168.Fixed.L = 1 := by
    have := i.isLt
    dsimp [Round168.Fixed.L,Round168.Fixed.N] at *
    omega
  have hp : i.val % Round168.Fixed.L < Round168.Fixed.L := Nat.mod_lt _ (by decide)
  have hs : Round168.Fixed.saltAt t K (Round156.base (i.val / Round168.Fixed.L))
      (Round156.base (i.val / Round168.Fixed.L)) (i.val % Round168.Fixed.L) =
      K (Round168.address coins i) := by
    rcases ha with ha | ha
    · simpa only [ha,Round168.Fixed.saltAt,Round168.Fixed.historyFor,Round156.base,ite_true,
        Round168.Fixed.firstHistory,Round168.address,Round168.Fixed.address] using
        Round168.Fixed.sampled_salt t K 0 (i.val % Round168.Fixed.L) Round168.Fixed.initial hp
    · simpa only [ha,Round168.Fixed.saltAt,Round168.Fixed.historyFor,Round156.base,
        show (1:Nat) ≠ 0 from by omega,ite_false,Round168.Fixed.nextHistory,
        Round168.address,Round168.Fixed.address] using
        Round168.Fixed.sampled_salt t K 1 (i.val % Round168.Fixed.L)
          (Round168.Fixed.afterFirst t K) hp
  change [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes
    (Round168.Fixed.saltAt t K (Round156.base (i.val / Round168.Fixed.L))
      (Round156.base (i.val / Round168.Fixed.L)) (i.val % Round168.Fixed.L)) = _
  change K (Round168.address coins i) = salt i at atSalt
  rw [hs,atSalt]
  rfl

#print axioms hiddenCoord_parts
#print axioms hiddenCoord_injective
#print axioms hiddenIndex_parts
#print axioms eligible_iff_unopened
#print axioms hiddenAddress_injective
#print axioms eligible_presampling
#print axioms staged_values
#print axioms actual_hidden_address
end AspisRR.Round174
end
