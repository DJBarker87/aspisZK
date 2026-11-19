import AspisRR171FrontierBound
import AspisRR170End
import AspisRR168Terminal

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round171
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round168.T Round168.campaign Round168.Fixed.campaign
  Round168.Fixed.callCode Round168.Fixed.sample Round168.Fixed.readAll

/-- The window and seed charges only. Collision is charged by the END
partition; no salt-vector or honest-parent birthday term is added here. -/
def terminalEps (B C_H k Q S : Nat) : ℚ :=
  Round164.missingEps B C_H k + (Q:ℚ)*S/(2:ℚ)^256

theorem terminalEps_formula (B C_H k Q S : Nat) :
    terminalEps B C_H k Q S =
      64*((C_H:ℚ)+k*Round133.C_V)*B/(2:ℚ)^256 + (Q:ℚ)*S/(2:ℚ)^256 := rfl

/-- Work form of the new honest-frontier bound. Suffix programs are arbitrary;
these are the same query/window budgets as in the reference kernels. -/
theorem frontier_work_bound {O : Type} (B S R C_H k Q : Nat)
    (left : Fin R → Fin B)
    (address : (Fin B → State) → (Fin S → State) → Fin R → Bytes)
    (right : (Fin B → State) → (Fin S → State) → Fin R → State)
    (extra : (Fin B → State) → (Fin S → State) → List State → List (Bytes × State))
    (decode : Bytes → Bytes) (honest : PublicationFrontier left address right extra decode)
    (p : List State → Program Bytes State O)
    (windows : ∀ (roots : Fin R → State) H,
      Round133.W (Round167.inputReads (eval H (p (List.ofFn roots))).1) ≤
        64*(C_H+k*Round133.C_V))
    (queries : ∀ (roots : Fin R → State) H, (eval H (p (List.ofFn roots))).1.length ≤ Q) :
    mean (fun labels : Fin B → State => mean (fun secret : Fin S → State =>
      if Function.Injective (address labels secret) then
        lazyMean (Round170.readFrontier (List.ofFn (address labels secret))) emptyTable (fun v =>
          lazyMean (p (v.1.map Prod.snd))
            (Round167.cacheWrites (extra labels secret (v.1.map Prod.snd) ++ v.1) emptyTable)
            (fun s => if ∃ input answer, (input,answer) ∈ s.1 ∧
              Round167.boundaryDanger labels secret decode input then (1:ℚ) else 0))
      else 0)) ≤ terminalEps B C_H k Q S := by
  simpa only [terminalEps,Round164.missingEps,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
    publication_frontier_bound B S R (64*(C_H+k*Round133.C_V)) Q left address right extra
      decode honest p windows queries

/-- On the existing round168 fixture, the original one-cell terminal bound
also bounds the disjoint terminal charge. This proof uses the fixture gate;
it is not the whole-campaign frontier membership or an every-adversary claim. -/
theorem round168_charged_terminal (coins : Fin Round168.coinCount)
    (D : LiteralByteProtocol.Decoder) :
    mass (Round168.T coins D) (Round170.chargedTerminal D 0 Round168.Fixed.Q) ≤
      terminalEps Round168.Fixed.N 0 1 Round168.Fixed.Q 2 := by
  have sub : mass (Round168.T coins D) (Round170.chargedTerminal D 0 Round168.Fixed.Q) ≤
      mass (Round168.T coins D) (Round164.TerminalArm D) := by
    unfold mass
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    rw [Round104.materialize_eval]
    by_cases hit : Round170.chargedTerminal D 0 Round168.Fixed.Q (run H (Round168.T coins D))
    · rw [if_pos hit,if_pos hit.1]
    · rw [if_neg hit]; split <;> norm_num
  have scalar : 1/(2:ℚ)^256 ≤ terminalEps Round168.Fixed.N 0 1 Round168.Fixed.Q 2 := by
    rw [terminalEps_formula,Round168.Fixed.numerical_Q,Round133.C_V_value]
    norm_num [Round168.Fixed.N]
  exact sub.trans ((Round168.terminal_mass coins D).trans scalar)

/-- The collision-partition END instance on round168, with only OutsideTarget
left as an epsilon premise. The arbitrary-adversary generalization remains a
separate obligation; the fixture's adversary is unchanged. -/
theorem round168_END (coins : Fin Round168.coinCount) (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : OutsideTarget (Round168.T coins D) D eps_outside) :
    weakMass (erase (Round168.T coins D)) ≤
      lazyMean (erase (Round168.T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round168.T coins D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Round168.Fixed.N 0 1 Round168.Fixed.Q 2 +
      6*1574126^2/(256^32:ℚ) + eps_outside := by
  have hh := Round168.honest coins (Round158.acceptedInput D) D
  have hb := Round168.budget coins (Round158.acceptedInput D) D
  have hq := Round168.hashBudget coins (Round158.acceptedInput D) D
  have hs := Round168.samplerTotal coins (Round158.acceptedInput D) D
  have hi := Round168.fresh_inventory coins (Round158.acceptedInput D) D
  have hm := round168_charged_terminal coins D
  simp only [Round168.T,Round168.campaign,Round168.Fixed.initial] at hh hb hq hs hi hm outside
  have result := Round170.RR_end_collision_partition
    Round155.fixedPublic 0 Round168.coinCount (Round89.cellCount 18+75)
    Round168.Fixed.Q 1 Round168.Fixed.Q_S Round168.Fixed.N
    Round168.sample Round168.runs Round168.code Round168.provider Round168.conditionalLaw
    Round168.sourceBudget (fun _ => coins) (fun _ => coins)
    (Round168.Fixed.adv (Round158.acceptedInput D)) D extractorCoins
    (Round168.address coins) Round168.Fixed.coord
    (terminalEps Round168.Fixed.N 0 1 Round168.Fixed.Q 2) eps_outside
    hh hb hq hs hi hm outside
  simpa only [Round168.T,Round168.campaign,Round168.Fixed.initial,
    Round159.collisionEps_formula,Round168.Fixed.numerical_Q,
    show 1+Round168.Fixed.Q_S+1111=525402 from rfl,Nat.cast_ofNat] using result

/-- Honest-tape average of the new collision-partition fixture instance. -/
theorem round168_average_END (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : ∀ coins, OutsideTarget (Round168.T coins D) D eps_outside) :
    mean (fun coins => weakMass (erase (Round168.T coins D))) ≤
      mean (fun coins => lazyMean (erase (Round168.T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round168.T coins D))))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Round168.Fixed.N 0 1 Round168.Fixed.Q 2 +
      6*1574126^2/(256^32:ℚ) + eps_outside := by
  have bound := mean_mono (fun coins => round168_END coins D extractorCoins eps_outside (outside coins))
  simpa only [HonestIdeal.mean_add,mean_const] using bound

#print axioms terminalEps_formula
#print axioms frontier_work_bound
#print axioms round168_charged_terminal
#print axioms round168_END
#print axioms round168_average_END
end AspisRR.Round171
end
