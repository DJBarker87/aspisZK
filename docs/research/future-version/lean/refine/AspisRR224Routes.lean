import AspisRR224End

/-! Round 224, item 4 (routes and units): `RR_end_N_comp_G` for the current node address and for the
item-29 node format, and the explicit-constant form of the first bracket.

* `RR_end_N_comp_G_ev`: `N = not Ev`, `mu = shiftEps (Q + 1111)` with `Q = traceLenN n + Q_H`; the mass
  of `Ev` is round 216's `Ev_mass` at the first-read budget `Q + 1111`.  This is the route for the
  present node address `0x12 || l || r` (for which `NodeSepModel` is false).
* `RR_end_N_comp_G_sep`: `N = True`, `mu = 0`, under the named assumption `NodeSepModel`
  (`NodeTagSeparated` for the model's node address; the item-29 format).  The hypothesis is about the
  node address only; it is not a premise on the adversary.
* `ksEpsG_le_units`: `ksEpsG` with explicit constants, `2^-100` as the unit, from round 217's
  `ksEpsE_le_units'` at `M = 0`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round224
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
open AspisRR.Round211 AspisRR.Round214
open AspisRR.Round223 (NodeInert)
open AspisRR.Round216 (Ev Ev_mono Ev_mass shiftEps shiftEps_nonneg shiftEps_state)
open AspisV8R19.CausalFirstHitUnionBound (indicator)
attribute [local instance] Classical.propDecidable

theorem mu_ev {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Q_H : Nat) (adv : ∀ H : Bytes → State, AdvReads tape C H Q_H) :
    lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun v => indicator (¬ ¬ Ev v.1)) ≤ shiftEps (Round191.traceLenN n + Q_H + 1111) := by
  have hq : ∀ H : Bytes → State,
      (eval H (RoundKS1.prodN tape C)).1.length ≤ Round191.traceLenN n + Q_H :=
    fun H => RoundKS1.prodN_length tape C H Q_H (adv H)
  have hP := AspisR33.projected_first_reads D (RoundKS1.prodN tape C) _ hq
  have h2 := Ev_mass (Round191.traceLenN n + Q_H + 1111) (AspisR33.exp D (RoundKS1.prodN tape C)) hP
  rw [shiftEps_state] at h2
  refine le_trans (le_of_eq ?_) h2
  congr 1
  funext v
  simp only [not_not]

theorem mu_sep {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) :
    lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun v => indicator (¬ (fun _ : List (Bytes × State) => True) v.1)) ≤ 0 := by
  have h : lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable
      (fun v => indicator (¬ (fun _ : List (Bytes × State) => True) v.1)) =
      lazyMean (AspisR33.exp D (RoundKS1.prodN tape C)) emptyTable (fun _ => 0) := by
    congr 1
    funext v
    simp [indicator]
  rw [h, lazyMean_const]

theorem RR_end_N_comp_G_ev {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (c : Nat) (hcomp : ∀ J : Bytes → State, CampComp J C 0 c) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      ksEpsG (Round191.traceLenN n + Q_H) Q_H (shiftEps (Round191.traceLenN n + Q_H + 1111)) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n (64 * QRef n c) (QRef n c) + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 :=
  RR_end_N_comp_G C D iv Q_H coins Qv viewBudget advBudget c hcomp (fun L => ¬ Ev L)
    (fun L V h => NodeInert.of_notEv L (fun hev => h (Ev_mono (fun q hq => List.mem_append_left V hq) hev)))
    _ (shiftEps_nonneg _) (fun tape adv => mu_ev tape C D Q_H adv)

theorem RR_end_N_comp_G_sep {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (c : Nat) (hcomp : ∀ J : Bytes → State, CampComp J C 0 c)
    (hsep : AspisRR.Round223.NodeSepModel) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      ksEpsG (Round191.traceLenN n + Q_H) Q_H 0 +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n (64 * QRef n c) (QRef n c) + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 :=
  RR_end_N_comp_G C D iv Q_H coins Qv viewBudget advBudget c hcomp (fun _ => True)
    (fun L _ _ => NodeInert.of_sep L hsep) 0 le_rfl (fun tape _ => mu_sep tape C D)

/-- `ksEpsG` with explicit constants; `2^-100` is the unit.  The `DomainPrefixAnswer` term is
`(Q+1111) * 2^-116` units. -/
theorem ksEpsG_le_units (Q Z : Nat) (mu : ℚ) :
    ksEpsG Q Z mu ≤ BinCombinedMerkleCollision.kappa (Q+1111) +
      (((Z : ℚ) * (9063 / 320000) + 15068 / 100000 + 1 / (2:ℚ)^26 + 1 / (2:ℚ)^354 +
        ((Q + 1111 : Nat) : ℚ) / (2:ℚ)^116 + mu * (2:ℚ)^100) / (2:ℚ)^100) := by
  have h := AspisRR.Round217End.ksEpsE_le_units' Q Z 0
  rw [AspisRR.Round216.ksEpsE_zero] at h
  simp only [Nat.cast_zero, zero_mul, add_zero] at h
  unfold ksEpsG
  have e : ((Q + 1111 : Nat) : ℚ) / (256 : ℚ) ^ 27 =
      (((Q + 1111 : Nat) : ℚ) / (2:ℚ)^116) / (2:ℚ)^100 := by
    rw [show (256 : ℚ) ^ 27 = (2:ℚ)^216 by norm_num]
    ring
  have key : (((Z : ℚ) * (9063 / 320000) + 15068 / 100000 + 1 / (2:ℚ)^26 + 1 / (2:ℚ)^354 +
        ((Q + 1111 : Nat) : ℚ) / (2:ℚ)^116 + mu * (2:ℚ)^100) / (2:ℚ)^100) =
      ((Z : ℚ) * (9063 / 320000) + 15068 / 100000 + 1 / (2:ℚ)^26 + 1 / (2:ℚ)^354) / (2:ℚ)^100 +
        (((Q + 1111 : Nat) : ℚ) / (2:ℚ)^116) / (2:ℚ)^100 + mu := by
    ring
  rw [key, e]
  linarith [h]

#print axioms mu_ev
#print axioms mu_sep
#print axioms RR_end_N_comp_G_ev
#print axioms RR_end_N_comp_G_sep
#print axioms ksEpsG_le_units
end AspisRR.Round224
end
