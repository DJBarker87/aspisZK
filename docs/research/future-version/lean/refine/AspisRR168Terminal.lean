import AspisRR168Satisfier
import AspisRR168Masses
import AspisRR167Teeth

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] T campaign Fixed.campaign Fixed.callCode Fixed.sample Fixed.readAll
  Round104.materialize Round154.mass Round102.install mean

/-- The concrete fixture's terminal arm implies its existing probe gate. -/
theorem terminal_gate (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (arm : Round164.TerminalArm D (run H (T coins D))) :
    H Fixed.probe = 0 := by
  obtain ⟨p,q,kind,k,v,id,t,_,_,preimage⟩ := arm
  apply Fixed.accepts_gate (expand (decodeCoins coins)) (Round158.acceptedInput D) D H
  simpa only [T,campaign_eq] using preimage.1

/-- Direct single-cell bound on the same campaign, including the secret tape.
This fixture-specific argument does not identify an END blindness boundary. -/
theorem terminal_mass (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) :
    mass (T coins D) (Round164.TerminalArm D) ≤ 1/(2:ℚ)^256 := by
  let a : Fin 1 → Bytes := fun _ => Fixed.probe
  have distinct : Function.Injective a := fun i j _ => Subsingleton.elim i j
  have law := Round102.presample_distinct a distinct (Round104.materialize (T coins D))
    emptyTable (fun _ => rfl)
    (fun r => if Round164.TerminalArm D r.2 then (1:ℚ) else 0)
  unfold mass
  rw [law]
  have domination : mean (fun salt : Fin 1 → State =>
      lazyMean (Round104.materialize (T coins D)) (Round102.install a salt emptyTable)
        (fun r => if Round164.TerminalArm D r.2 then (1:ℚ) else 0)) ≤
      mean (fun salt : Fin 1 → State => if salt 0 = 0 then (1:ℚ) else 0) := by
    apply mean_mono
    intro salt
    apply Round102.lazyMean_bound
    intro H
    rw [Round104.materialize_eval]
    let K := complete (Round102.install a salt emptyTable) H
    have atCell : K Fixed.probe = salt 0 :=
      complete_cached _ H _ _ (Round102.install_at a distinct salt emptyTable 0)
    change (if Round164.TerminalArm D (run K (T coins D)) then (1:ℚ) else 0) ≤
      (if salt 0 = 0 then (1:ℚ) else 0)
    by_cases hit : Round164.TerminalArm D (run K (T coins D))
    · have zero : salt 0 = 0 := atCell.symm.trans (terminal_gate coins D K hit)
      simp only [if_pos hit,if_pos zero,le_refl]
    · simp only [if_neg hit]; split <;> norm_num
  apply domination.trans
  rw [Round123.mean_coordinate (a := 1) (0 : Fin 1)
    (fun s : State => if s = 0 then (1:ℚ) else 0)]
  norm_num [mean,seed_card]

/-- The three requested charges; two private call seeds, one salt-vector exception. -/
def terminalEps (B C_H k Q : Nat) : ℚ :=
  Round167.terminalEps B C_H k Q 2 Fixed.N

theorem terminalEps_formula (B C_H k Q : Nat) :
    terminalEps B C_H k Q =
      64*((C_H:ℚ)+k*Round133.C_V)*B/(2:ℚ)^256 +
      (Q:ℚ)*2/(2:ℚ)^256 + (Nat.choose 524288 2:ℚ)/(2:ℚ)^256 := by
  have denom : (256^32:ℚ) = (2:ℚ)^256 := by norm_num
  simpa only [terminalEps,denom,Fixed.N,Nat.cast_ofNat] using
    Round167.terminalEps_formula B C_H k Q 2 Fixed.N

/-- A scalar comparison for this fixture, not an attachment of its work ledger. -/
theorem terminal_target (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder) :
    Round165.TerminalOnly.TerminalMissingTarget (T coins D) D
      (terminalEps Fixed.N 0 1 Fixed.Q) := by
  have comparison : 1/(2:ℚ)^256 ≤ terminalEps Fixed.N 0 1 Fixed.Q := by
    rw [terminalEps_formula,Nat.choose_two_right]
    norm_num [Fixed.N,Fixed.numerical_Q,Round133.C_V_value]
  exact (terminal_mass coins D).trans comparison

theorem terminal_eps_lt_one : terminalEps Fixed.N 0 1 Fixed.Q < 1 := by
  rw [terminalEps_formula,Nat.choose_two_right]
  norm_num [Fixed.N,Fixed.numerical_Q,Round133.C_V_value]

theorem average_terminal_target (D : LiteralByteProtocol.Decoder) :
    Round165.TerminalOnly.AverageTerminalMissingTarget (fun coins => T coins D) D
      (terminalEps Fixed.N 0 1 Fixed.Q) := by
  exact (mean_mono (fun coins => terminal_target coins D)).trans (le_of_eq (mean_const _))

/-- The unchanged terminal-only END consumer instantiated on the fixed honest
coin-input code. Its one remaining event target is OutsideTarget. -/
theorem END (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder)
    (extractorCoins : HonestIdeal.Coins) (eps_outside : ℚ)
    (outside : OutsideTarget (T coins D) D eps_outside) :
    weakMass (erase (T coins D)) ≤
      lazyMean (erase (T coins D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T coins D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      terminalEps Fixed.N 0 1 Fixed.Q + 6*1574126^2/(256^32:ℚ) +
      (Nat.choose 524288 2:ℚ)/(256^32:ℚ) + eps_outside := by
  have hh := honest coins (Round158.acceptedInput D) D
  have hb := budget coins (Round158.acceptedInput D) D
  have hq := hashBudget coins (Round158.acceptedInput D) D
  have hs := samplerTotal coins (Round158.acceptedInput D) D
  have hm := terminal_target coins D
  have hi := fresh_inventory coins (Round158.acceptedInput D) D
  simp only [T,campaign,Fixed.initial] at hh hb hq hs hm hi outside
  have result := Round165.TerminalOnly.RR_end_one_collision_duplicate_reuse
    Round155.fixedPublic 0 coinCount (Round89.cellCount 18+75) Fixed.Q 1 Fixed.Q_S Fixed.N
    sample runs code provider conditionalLaw sourceBudget
    (fun _ => coins) (fun _ => coins) (Fixed.adv (Round158.acceptedInput D)) D extractorCoins
    (address coins) Fixed.coord (terminalEps Fixed.N 0 1 Fixed.Q) eps_outside
    hh hb hq hs hm hi outside
  simpa only [T,campaign,Fixed.initial,Round159.collisionEps_formula,
    Round160.duplicateEps_formula,Fixed.numerical_Q,
    show 1+Fixed.Q_S+1111=525402 from rfl,Nat.cast_ofNat] using result

#print axioms terminal_gate
#print axioms terminal_mass
#print axioms terminalEps_formula
#print axioms terminal_target
#print axioms terminal_eps_lt_one
#print axioms average_terminal_target
#print axioms END
end AspisRR.Round168
end
