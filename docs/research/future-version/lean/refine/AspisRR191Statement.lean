import AspisRR190End
import AspisRR183Kernel

/-! Round 191, item 1: the END bound EXPECTED for a campaign of `N` honest calls
interleaved with adversary queries, written as one explicit expression with each
term's dependence on `N`. This module states and checks arithmetic only. It
proves nothing about the N-call experiment itself; the N = 2 and no-interleaving
instance is shown equal to round 190's right-hand side, and every constant is
tied to the per-call quantity it counts. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round191
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-! ### Per-call census (the quantities round 168 to 190 count for two calls). -/

/-- Leaves per honest call (tree height 18). -/
abbrev leaves : Nat := 262144
/-- Hidden (unopened) label coordinates per call: all leaves but the two opened. -/
abbrev hiddenPerCall : Nat := 262142
/-- Touch guards per call: salt guards (one per leaf) plus child guards (one per
internal node), in each of the call's tree: 262144 + 262143. -/
abbrev guardsPerCall : Nat := 524287
/-- First reads of one honest call: tree cells, 632 fixed cells, derivations. -/
abbrev firstReadsPerCall : Nat := 524287 + 632 + 262144
/-- Trace length of one honest call: derivation reads plus the trailing empty
read, plus the simulator segment of 524287 + 75 reads. -/
abbrev traceLenPerCall : Nat := (262144 + 1) + (524287 + 75)

def Bc (N : Nat) : Nat := N * hiddenPerCall
def Sc (N : Nat) : Nat := N
def Gc (N : Nat) : Nat := N * guardsPerCall
def QSc (N : Nat) : Nat := N * (leaves + 1)
def Qc (N : Nat) : Nat := N * firstReadsPerCall
def traceLenN (N : Nat) : Nat := N * traceLenPerCall

theorem census_two :
    Bc 2 = Round174.B ∧ Sc 2 = Round178.S ∧ Gc 2 = Round178.G ∧
    QSc 2 = Round168.Fixed.Q_S ∧ Qc 2 = Round168.Fixed.Q ∧ traceLenN 2 = 1573014 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl⟩
  rw [Round168.Fixed.numerical_Q]; rfl

theorem census_linear (N : Nat) :
    Bc (N+1) = Bc N + hiddenPerCall ∧ Sc (N+1) = Sc N + 1 ∧
    Gc (N+1) = Gc N + guardsPerCall ∧ QSc (N+1) = QSc N + (leaves + 1) ∧
    Qc (N+1) = Qc N + firstReadsPerCall ∧ traceLenN (N+1) = traceLenN N + traceLenPerCall := by
  simp only [Bc, Sc, Gc, QSc, Qc, traceLenN, Nat.succ_mul]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- The per-call first-read figure and the trace length differ by 556 reads per
call, the quantity round 190 wrote as `Q - 1112` for two calls. -/
theorem trace_vs_first (N : Nat) : Qc N = traceLenN N + 556 * N := by
  simp only [Qc, traceLenN]
  rw [show firstReadsPerCall = traceLenPerCall + 556 by rfl]
  ring

/-! ### The terms. -/

/-- The terminal arm with `N` calls: window, seed-test and guard-test terms. -/
def threeTermN (N W Q : Nat) : ℚ :=
  (W:ℚ) * (Bc N : ℚ) / (2:ℚ)^256 + (Q:ℚ) * (Sc N : ℚ) / (2:ℚ)^256 +
    (Q:ℚ) * (Gc N : ℚ) / (2:ℚ)^256

theorem threeTermN_two (W Q : Nat) : threeTermN 2 W Q = Round179.threeTerm W Q := by
  unfold threeTermN Round179.threeTerm
  have b : (Bc 2 : ℚ) = 524284 := by norm_num [Bc]
  have s : (Sc 2 : ℚ) = 2 := by norm_num [Sc]
  have g : (Gc 2 : ℚ) = 1048574 := by norm_num [Gc]
  rw [b, s, g]

/-- EXPECTED, not proved here: the Outside2-type term for `N` calls. An
adversary read made before honest call `j` can hit a later call's salted leaf
address only by matching that call's secret derivation seed (one 256-bit
candidate per query and call) or one of its `leaves` secret salts. `Qa` is the
number of adversary reads made before the last honest call. With `Qa = 0` (all
adversary reads after the honest calls, as in rounds 188 to 190) the term is 0. -/
def outsideEpsN (N Qa : Nat) : ℚ :=
  (Qa:ℚ) * ((N - 1 : Nat) : ℚ) * (1 + (leaves:ℚ)) / (2:ℚ)^256

theorem outsideEpsN_no_interleave (N : Nat) : outsideEpsN N 0 = 0 := by
  simp [outsideEpsN]

theorem outsideEpsN_one (Qa : Nat) : outsideEpsN 1 Qa = 0 := by
  simp [outsideEpsN]

/-- The END bound EXPECTED for `N` honest calls: FreshKS at the trace-length
budget, the key-schedule term, the terminal arm, Collision once, and the touch
term. `Q_H` is the number of adversary reads in the whole campaign, `Qa` those
made before the last honest call, `C_H` the adversary's compression budget and
`Q` the campaign's first-read budget. -/
def expectedEND (N C_H Q_H Qa Q : Nat) : ℚ :=
  Round190.ksEps (traceLenN N + Q_H) +
  ((Q_H + QSc N + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
  threeTermN N (64 * (C_H + Round133.C_V)) Q +
  6 * (Q:ℚ)^2 / (256^32:ℚ) + outsideEpsN N Qa

/-- Round 190's right-hand side is exactly the expected bound at `N = 2`,
`Qa = 0`. -/
theorem expectedEND_two (C_H Q_H Q : Nat) :
    expectedEND 2 C_H Q_H 0 Q =
      Round190.ksEps (1573014 + Q_H) +
      ((Q_H + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm (64 * (C_H + Round133.C_V)) Q +
      6*(Q:ℚ)^2/(256^32:ℚ) := by
  unfold expectedEND
  rw [outsideEpsN_no_interleave, threeTermN_two]
  have t : traceLenN 2 = 1573014 := rfl
  have s : QSc 2 = 524290 := rfl
  rw [t, s]
  ring

/-- Round 190's averaged END bound, restated as the expected bound at `N = 2`. -/
theorem average_END_two_calls (post : Reply → Reply → Program Bytes State OraclePortStoredExperimentC4.Input)
    (D : LiteralByteProtocol.Decoder) (iv : State) (C_H Q_H Q : Nat)
    (hash : ∀ l r H, Round187.compSum (eval H (post l r)).1 ≤ C_H)
    (count : ∀ l r H, (eval H (post l r)).1.length ≤ Q_H)
    (budget : ∀ (coins : Fin Round168.coinCount) (H : Bytes → State),
      firstReads emptyTable (eval H (Round174.twoCallProgram
        (Round168.expand (Round168.decodeCoins coins)) (Round187.advSuffix post D))).1 ≤ Q)
    (extractorCoins : HonestIdeal.Coins) :
    mean (fun coins => weakMass (erase (Round188.gen coins post D))) ≤
      expectedEND 2 C_H Q_H 0 Q := by
  rw [expectedEND_two]
  exact Round190.average_END_explicit post D iv C_H Q_H Q hash count budget extractorCoins

/-- Each term is monotone in the number of calls where it depends on `N`
(the expected bound never decreases when a call is added, other budgets fixed). -/
theorem threeTermN_mono (N M W Q : Nat) (h : N ≤ M) : threeTermN N W Q ≤ threeTermN M W Q := by
  unfold threeTermN
  have hb : (Bc N : ℚ) ≤ (Bc M : ℚ) := by
    exact_mod_cast Nat.mul_le_mul_right _ h
  have hs : (Sc N : ℚ) ≤ (Sc M : ℚ) := by exact_mod_cast h
  have hg : (Gc N : ℚ) ≤ (Gc M : ℚ) := by
    exact_mod_cast Nat.mul_le_mul_right _ h
  have p : (0:ℚ) < (2:ℚ)^256 := by positivity
  have w : (0:ℚ) ≤ W := Nat.cast_nonneg _
  have q : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  gcongr

#print axioms census_two
#print axioms census_linear
#print axioms trace_vs_first
#print axioms threeTermN_two
#print axioms outsideEpsN_no_interleave
#print axioms expectedEND_two
#print axioms average_END_two_calls
#print axioms threeTermN_mono
end AspisRR.Round191
end
