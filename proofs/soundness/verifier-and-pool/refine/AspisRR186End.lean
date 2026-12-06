import AspisRR186Closure
import AspisRR171End
import AspisRR180Terminal
import AspisRR180Product

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round186
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
open Round176.HashTree Round178 Round179 Round180
attribute [local instance] Classical.propDecidable

/-- The terminal charge of the original END campaign, averaged over the honest
coins, for every public suffix `endSuffix f D` and every distinct-window budget
`W` met by the suffix's own log; the query budget is the campaign's original
`Round168.Fixed.Q`. Collision stays inside the original clean score. -/
theorem terminal_mass_bound (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) (W : Nat)
    (windows : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      Round178.distinctW (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (Round180.endSuffix f D l r)))).2.1 ≤ W) :
    averageMass (fun coins : Fin Round168.coinCount => Round168.campaign coins f D)
      (fun _ => Round170.chargedTerminal D iv Round168.Fixed.Q) ≤
    Round179.threeTerm W Round168.Fixed.Q := by
  have queries : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round180.endSuffix f D))).1 ≤
        Round168.Fixed.Q :=
    fun coins H => Round180.end_program_budget _ f D H
  refine (Round180.average_terminal_product_domination f D iv).trans ?_
  rw [← Round180.clean_average_product iv Round168.Fixed.Q (Round180.endSuffix f D) queries]
  exact interleaved_kernel Bool iv W Round168.Fixed.Q (Round180.endSuffix f D) queries windows

#print axioms terminal_mass_bound

/-- Round 171's collision-partition END instance on the round-168 fixture,
with the terminal charge left as the exact terminal mass of each tape. Only
OutsideTarget remains an epsilon premise. -/
theorem round186_END (coins : Fin Round168.coinCount) (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : OutsideTarget (Round168.T coins D) D eps_outside) :
    weakMass (erase (Round168.T coins D)) ≤
      lazyMean (erase (Round168.T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round168.T coins D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      mass (Round168.T coins D) (Round170.chargedTerminal D 0 Round168.Fixed.Q) +
      6*1574126^2/(256^32:ℚ) + eps_outside := by
  have hh := Round168.honest coins (Round158.acceptedInput D) D
  have hb := Round168.budget coins (Round158.acceptedInput D) D
  have hq := Round168.hashBudget coins (Round158.acceptedInput D) D
  have hs := Round168.samplerTotal coins (Round158.acceptedInput D) D
  have hi := Round168.fresh_inventory coins (Round158.acceptedInput D) D
  have hm : mass (Round168.T coins D) (Round170.chargedTerminal D 0 Round168.Fixed.Q) ≤
      mass (Round168.T coins D) (Round170.chargedTerminal D 0 Round168.Fixed.Q) := le_refl _
  simp only [Round168.T,Round168.campaign,Round168.Fixed.initial] at hh hb hq hs hi outside
  have result := Round170.RR_end_collision_partition
    Round155.fixedPublic 0 Round168.coinCount (Round89.cellCount 18+75)
    Round168.Fixed.Q 1 Round168.Fixed.Q_S Round168.Fixed.N
    Round168.sample Round168.runs Round168.code Round168.provider Round168.conditionalLaw
    Round168.sourceBudget (fun _ => coins) (fun _ => coins)
    (Round168.Fixed.adv (Round158.acceptedInput D)) D extractorCoins
    (Round168.address coins) Round168.Fixed.coord
    (mass (Round168.T coins D) (Round170.chargedTerminal D 0 Round168.Fixed.Q)) eps_outside
    hh hb hq hs hi hm outside
  simpa only [Round168.T,Round168.campaign,Round168.Fixed.initial,
    Round159.collisionEps_formula,Round168.Fixed.numerical_Q,
    show 1+Round168.Fixed.Q_S+1111=525402 from rfl,Nat.cast_ofNat] using result

/-- The collision-partition END bound on the round-168 fixture, averaged over
the honest coins, with the terminal epsilon replaced by the three-term kernel
`W*524284/2^256 + Q*2/2^256 + Q*1048574/2^256` (Q = the campaign's original
`Fixed.Q`). The distinct-window budget `W` of the fixture's own suffix is a
premise; `eps_outside` is the one epsilon left. -/
theorem average_END_terminal_substituted (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ) (W : Nat)
    (windows : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      Round178.distinctW (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (Round180.endSuffix (Round158.acceptedInput D) D l r)))).2.1 ≤ W)
    (outside : ∀ coins, OutsideTarget (Round168.T coins D) D eps_outside) :
    mean (fun coins => weakMass (erase (Round168.T coins D))) ≤
      mean (fun coins => lazyMean (erase (Round168.T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round168.T coins D))))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm W Round168.Fixed.Q +
      6*1574126^2/(256^32:ℚ) + eps_outside := by
  have bound := mean_mono (fun coins => round186_END coins D extractorCoins eps_outside (outside coins))
  have term := terminal_mass_bound (Round158.acceptedInput D) D 0 W windows
  simp only [HonestIdeal.mean_add, mean_const] at bound
  unfold averageMass at term
  have same : (fun coins : Fin Round168.coinCount =>
      mass (Round168.T coins D) (Round170.chargedTerminal D 0 Round168.Fixed.Q)) =
      (fun coins : Fin Round168.coinCount => mass (Round168.campaign coins (Round158.acceptedInput D) D)
        (Round170.chargedTerminal D 0 Round168.Fixed.Q)) := rfl
  rw [same] at bound
  linarith

#print axioms round186_END
#print axioms average_END_terminal_substituted
end AspisRR.Round186
end
