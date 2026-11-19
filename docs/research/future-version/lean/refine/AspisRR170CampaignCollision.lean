import AspisRR170Collision
import AspisRR169CampaignAlias

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round170
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round168.Fixed.indexedAddress Round168.Fixed.indexedValue
  Round168.Fixed.saltAt Round102.install Round168.Fixed.campaign Round168.campaign
  Round168.Fixed.callCode Round168.Fixed.sample Round168.Fixed.readAll
  Round163Core.indexedValue Round163Core.jointRun Round163Core.jointLog

/-- Symbolic leaf coverage; no concrete height-18 tree is normalized. -/
theorem indexed_leaf_issued (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (n i j : Nat) (bound : j < 2^n) :
    (Round163Core.indexedAddress σ b (2^n*i+j),
      H (Round163Core.indexedAddress σ b (2^n*i+j))) ∈
        Round163Core.indexedLog σ b H n i := by
  induction n generalizing i j with
  | zero =>
    have zero : j = 0 := by simpa using bound
    subst j
    simp only [pow_zero,one_mul,Nat.add_zero,Round163Core.indexedLog,List.mem_singleton]
  | succ n ih =>
    by_cases left : j < 2^n
    · have mem := ih (2*i) j left
      have eq : 2^n*(2*i)+j = 2^(n+1)*i+j := by rw [pow_succ]; ring
      rw [eq] at mem
      exact List.mem_append_left _ (List.mem_append_left _ mem)
    · have lower : 2^n ≤ j := by omega
      have upper : j-2^n < 2^n := by rw [pow_succ] at bound; omega
      have mem := ih (2*i+1) (j-2^n) upper
      have eq : 2^n*(2*i+1)+(j-2^n) = 2^(n+1)*i+j := by
        rw [pow_succ]
        have sub := Nat.sub_add_cancel lower
        nlinarith
      rw [eq] at mem
      exact List.mem_append_left _ (List.mem_append_right _ mem)

/-- Actual first-call leaf reads occur in the original campaign log, with
arbitrary stored submission and decoder. -/
theorem campaign_leaf_issued (t : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (j : Nat) (bound : j < Round168.Fixed.L) :
    let a := Round168.Fixed.indexedAddress t (Round156.base 0) H j
    (a,H a) ∈ (run H (Round168.Fixed.campaign t f D)).1 := by
  intro a
  rw [(Round168.Fixed.actual t f D H).1]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  rw [(Round168.Fixed.tracked_source t H).1]
  unfold Round168.Fixed.jointLog Round163Core.jointLog
  apply List.mem_append_left
  apply List.mem_append_left
  have mem := indexed_leaf_issued (Round168.Fixed.saltAt t H (Round156.base 0))
    (Round156.base 0) H 18 0 j bound
  simpa only [a,Round168.Fixed.base,Nat.mul_zero,Nat.zero_add,Round168.Fixed.indexedAddress,
    Round168.Fixed.jointLog,Round163Core.jointLog] using mem

/-- The original round169 actual-tree alias witness is inside the existing
END collision event even on an injective-salt branch. -/
theorem campaign_alias_paid (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (good : Function.Injective salt)
    (H : Bytes → State) (f : OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) :
    let K := Round169.zeroLeafOracle coins salt H
    let t := Round168.expand (Round168.decodeCoins coins)
    Round56.Collision iv Round168.Fixed.Q (run K (Round168.Fixed.campaign t f D)) := by
  intro K t
  let T := Round168.Fixed.campaign t f D
  let a := Round168.Fixed.indexedAddress t (Round156.base 0) K 2
  let b := Round168.Fixed.indexedAddress t (Round156.base 0) K 4
  have ma := campaign_leaf_issued t f D K 2 (by decide)
  have mb := campaign_leaf_issued t f D K 4 (by decide)
  have distinct : a ≠ b := by
    let i : Fin Round168.Fixed.N := ⟨2,by decide⟩
    let j : Fin Round168.Fixed.N := ⟨4,by decide⟩
    have ai := Round168.actual_leaf_address coins salt (fun _ => 0) good H i
    have bj := Round168.actual_leaf_address coins salt (fun _ => 0) good H j
    have di : i.val / Round168.Fixed.L = 0 := by decide
    have mi : i.val % Round168.Fixed.L = 2 := by decide
    have dj : j.val / Round168.Fixed.L = 0 := by decide
    have mj : j.val % Round168.Fixed.L = 4 := by decide
    simp only [di,mi] at ai
    simp only [dj,mj] at bj
    change a = Round168.leafAddress salt i at ai
    change b = Round168.leafAddress salt j at bj
    rw [ai,bj]
    intro same
    have eq := Round166.leafAddress_injective salt good same
    have vals := congrArg Fin.val eq
    change 2 = 4 at vals
    omega
  apply hashed_input_collision_included T iv Round168.Fixed.Q K
    (Round168.Fixed.budget t f D K)
  refine ⟨a,b,List.mem_map.mpr ⟨_,ma,rfl⟩,List.mem_map.mpr ⟨_,mb,rfl⟩,distinct,?_⟩
  exact (Round169.campaign_zero_leaf coins salt good H 2 (by decide)).trans
    (Round169.campaign_zero_leaf coins salt good H 4 (by decide)).symm

/-- Every sampled noninjective salt vector in the original END staged law
has a collision witness at the derivation reads themselves. -/
theorem campaign_noninjective_salt_paid (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (H : Bytes → State)
    (bad : ¬ Function.Injective salt) (f : OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) :
    let K := complete (Round102.install (Round168.address coins) salt emptyTable) H
    Round56.Collision iv Round168.Fixed.Q
      (run K (Round168.campaign coins f D)) := by
  intro K
  have distinct : Function.Injective (Round168.address coins) :=
    Round168.Fixed.address_injective _
  have atSalt (i : Fin Round168.Fixed.N) : K (Round168.address coins i) = salt i :=
    complete_cached _ H _ _ (Round102.install_at _ distinct salt emptyTable i)
  have issued : ∀ i, (Round168.address coins i,K (Round168.address coins i)) ∈
      (run K (Round168.campaign coins f D)).1 := by
    intro i
    have bound : i.val % Round168.Fixed.L < Round168.Fixed.L := Nat.mod_lt _ (by decide)
    have either : i.val / Round168.Fixed.L = 0 ∨ i.val / Round168.Fixed.L = 1 := by
      have := i.isLt
      dsimp [Round168.Fixed.L,Round168.Fixed.N] at *
      omega
    rw [Round168.campaign_eq,(Round168.Fixed.actual _ f D K).1]
    rcases either with first | second
    · apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      simpa only [Round168.address,Round168.Fixed.address,first] using
        Round168.Fixed.sample_read (Round168.expand (Round168.decodeCoins coins)) K 0
          (i.val % Round168.Fixed.L) bound
    · apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_right
      simpa only [Round168.address,Round168.Fixed.address,second] using
        Round168.Fixed.sample_read (Round168.expand (Round168.decodeCoins coins)) K 1
          (i.val % Round168.Fixed.L) bound
  exact noninjective_answers_included (Round168.campaign coins f D) iv Round168.Fixed.Q
    Round168.Fixed.N K (Round168.address coins) distinct issued (Round168.budget coins f D K)
    (by simpa only [atSalt] using bad)

#print axioms indexed_leaf_issued
#print axioms campaign_leaf_issued
#print axioms campaign_alias_paid
#print axioms campaign_noninjective_salt_paid
end AspisRR.Round170
end
