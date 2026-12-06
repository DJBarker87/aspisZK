import AspisRRSalt10Collide
import AspisRRSalt9Trees

/-! RR-SALT round 10, item 2 (counterexample): the probability half of `NodeHit` cannot be a
statement about one fixed background oracle.

For every shape with a node tag `τ` (any tag, any `nAtt, nFam > 0`), every constant background
oracle `fun _ => c`, every tape, every salt vector `vf` and label vector `lf`, the staged oracle
`Kst3` answers `c` at every node address (node addresses are neither derivation nor leaf
addresses: the tag separation of round 9). Hence every value of the tree above the leaves is `c`,
and the one-entry list `[(nodeAddrT τ c c, c)]` contains an internal-node address of the tree of
attempt `0`, family `0` of every call (`nodeHit_const_oracle`): `NodeHit3T` holds for the list at
every seed, salt and label, and the mean over seeds, salts and labels of its indicator is `1`
(`nodeHit_const_mass`). The list has one entry.

This does not say that a campaign can produce this list; it says that no bound of the form "mean
over seeds, salts and labels, for a fixed background oracle `H`, at most a small term" holds for
`NodeHit3T`, so the statement must also average over the oracle's answers at the node addresses
(the lazy chain, round 201's `chain_law`), as round 9's record states. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt10
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt7 AspisRR.RoundSalt8 AspisRR.RoundSalt9
attribute [local instance] Classical.propDecidable
attribute [instance] CampaignShape2.carFin CampaignShape2.carNe

/-- If an oracle answers `c` at every node address, every node above the leaves has value `c`. -/
theorem famValueT_const (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State)
    (K : Bytes → State) (c : State) (hK : ∀ l r, K (nodeAddrT τ l r) = c) :
    ∀ n i, famValueT τ f pay σ K (n + 1) i = c := by
  intro n i
  simp only [famValueT]
  exact hK _ _

/-- The root address of a tree of height `n + 2` over such an oracle is `nodeAddrT τ c c`. -/
theorem famNodesT_const (τ : Fin 256) (f : Nat) (pay : Nat → Bytes) (σ : Nat → State)
    (K : Bytes → State) (c : State) (hK : ∀ l r, K (nodeAddrT τ l r) = c) (n i : Nat) :
    nodeAddrT τ c c ∈ famNodesT τ f pay σ K (n + 2) i := by
  simp only [famNodesT, List.mem_append, List.mem_singleton]
  right
  rw [famValueT_const τ f pay σ K c hK n (2 * i), famValueT_const τ f pay σ K c hK n (2 * i + 1)]

/-- The staged oracle over a constant background answers `c` at every node address. -/
theorem Kst3_const_node {n : Nat} (S : CampaignShape3T n) (t : S.Tape)
    (vf lf : Fin (NF S.toCampaignShape3) → State) (c l r : State) :
    Kst3 S.toCampaignShape3 t vf lf (fun _ => c) (nodeAddrT S.nodeTag l r) = c := by
  apply Kst3_off
  · intro c' e
    obtain ⟨rr, hr⟩ := DA_head S.toCampaignShape3 t c'
    have h := congrArg List.head? (e.symm.trans rfl)
    rw [hr, nodeAddrT_head] at h
    exact S.nodeTag_ne_derive (Option.some.inj h)
  · intro c' e
    have h := congrArg List.head? e
    rw [HA_head, nodeAddrT_head] at h
    exact S.nodeTag_ne_leaf (Option.some.inj h).symm

namespace CampaignShape3T

/-- On the staged oracle over a constant background, the one-entry list `[(nodeAddrT τ c c, c)]`
contains an internal-node address of the tree of attempt `0`, family `0` of every call. -/
theorem nodeHit_const_oracle {n : Nat} (S : CampaignShape3T n) (t : S.Tape)
    (vf lf : Fin (NF S.toCampaignShape3) → State) (c : State) (m : Nat) :
    S.NodeHit3T t (Kst3 S.toCampaignShape3 t vf lf (fun _ => c)) m
      [(nodeAddrT S.nodeTag c c, c)] := by
  refine ⟨(nodeAddrT S.nodeTag c c, c), List.mem_singleton_self _, 0, 0,
    lt_of_le_of_lt (Nat.zero_le _) (S.stop_lt t (fun _ => c) m), S.nFam_pos, ?_⟩
  unfold CampaignShape3T.nodeAddrsT
  exact famNodesT_const S.nodeTag 0 _ _ _ c (Kst3_const_node S t vf lf c) 16 0

end CampaignShape3T

/-- The mean over seeds, salts and labels of the indicator of `NodeHit3T` for that list is `1`: no
bound for one fixed background oracle holds. -/
theorem nodeHit_const_mass {n : Nat} (S : CampaignShape3T n) (c : State) (m : Nat) :
    mean (fun σ : Fin S.nSeed → S.Car => mean (fun vf : Fin (NF S.toCampaignShape3) → State =>
      mean (fun lf : Fin (NF S.toCampaignShape3) → State =>
        if S.NodeHit3T (S.tapeEquiv.symm σ)
            (Kst3 S.toCampaignShape3 (S.tapeEquiv.symm σ) vf lf (fun _ => c)) m
            [(nodeAddrT S.nodeTag c c, c)] then (1 : ℚ) else 0))) = 1 := by
  have : ∀ σ vf lf, (if S.NodeHit3T (S.tapeEquiv.symm σ)
      (Kst3 S.toCampaignShape3 (S.tapeEquiv.symm σ) vf lf (fun _ => c)) m
      [(nodeAddrT S.nodeTag c c, c)] then (1 : ℚ) else 0) = 1 := fun σ vf lf =>
    (if_pos (CampaignShape3T.nodeHit_const_oracle S _ vf lf c m))
  simp only [this, mean_const]

#print axioms famNodesT_const
#print axioms Kst3_const_node
#print axioms CampaignShape3T.nodeHit_const_oracle
#print axioms nodeHit_const_mass
end AspisRR.RoundSalt10
end
