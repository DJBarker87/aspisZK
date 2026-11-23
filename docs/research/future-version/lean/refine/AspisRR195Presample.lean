import AspisRR195Outside
import AspisRR195Family

/-! Round 195, item 1 (assembly): the lazy mean of `Outside2`, averaged over the
tape, as a mean over the tape and the pre-sampled answers at the derivation
addresses of every call, of a complete-oracle statement. For `n <= 256` calls the
derivation addresses of all calls are distinct (`deriveN_injective`), so for a
fixed tape the lazy oracle is pre-sampled at all `n * 262144` of them
(`Round102.presample_distinct`). The pair (tape, pre-sampled answers) is a
product of `n` uniform coordinates `Coord = State x (Fin 262144 -> State)`
(`tauEquiv`), and `lazyMean_family_bound` swaps this product mean with the lazy
oracle for the tape-dependent trees. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round195
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round193 AspisRR.Round194
attribute [local instance] Classical.propDecidable

abbrev KK : Nat := 262144

/-- One coordinate: the seed of a call and the pre-sampled answers at its
derivation addresses. -/
abbrev Coord := State × (Fin KK → State)

/-- The tape and the pre-sampled answers of `n` calls. -/
def tauEquiv (n : Nat) : (Fin n → Coord) ≃ (Fin n → State) × (Fin (n * KK) → State) where
  toFun τ := (fun j => (τ j).1,
    fun c => (τ (finProdFinEquiv.symm c).1).2 (finProdFinEquiv.symm c).2)
  invFun x := fun j => (x.1 j, fun i => x.2 (finProdFinEquiv (j, i)))
  left_inv τ := by
    funext j
    refine Prod.ext rfl ?_
    funext i
    simp only [Equiv.symm_apply_apply]
  right_inv x := by
    refine Prod.ext rfl ?_
    funext c
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

def tapeOf {n : Nat} (τ : Fin n → Coord) : Nat → State := extTape (fun j => (τ j).1)

/-- Derivation address of call `j`, position `i`, for the tape `t`. -/
def pairAddr (t : Nat → State) {n : Nat} (p : Fin n × Fin KK) : Bytes := deriveN t p.1 p.2

theorem pairAddr_inj {n : Nat} (hn : n ≤ 256) (t : Nat → State) :
    Function.Injective (pairAddr (n := n) t) := by
  intro p q e
  have := deriveN_injective t p.1 q.1 p.2 q.2 (by omega) (by omega) p.2.isLt q.2.isLt e
  exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)

def addrFin {n : Nat} (t : Nat → State) : Fin (n * KK) → Bytes :=
  fun c => pairAddr t (finProdFinEquiv.symm c)

theorem addrFin_inj {n : Nat} (hn : n ≤ 256) (t : Nat → State) :
    Function.Injective (addrFin (n := n) t) :=
  fun _ _ e => (finProdFinEquiv.symm).injective (pairAddr_inj hn t e)

def tabOf {n : Nat} (τ : Fin n → Coord) : Table Bytes State :=
  Round102.install (addrFin (tapeOf τ)) (tauEquiv n τ).2 (fun _ => none)

/-- The complete oracle of the pre-sampled experiment: the pre-sampled answers at
the derivation addresses, the background oracle `H` elsewhere. -/
def Ktau {n : Nat} (H : Bytes → State) (τ : Fin n → Coord) : Bytes → State :=
  complete (tabOf τ) H

/-- The answer at the derivation address of call `j`, position `i`. -/
theorem Ktau_at {n : Nat} (hn : n ≤ 256) (H : Bytes → State) (τ : Fin n → Coord)
    (j : Fin n) (i : Fin KK) :
    Ktau H τ (deriveN (tapeOf τ) j i) = (τ j).2 i := by
  have a := Round102.install_at (addrFin (tapeOf τ)) (addrFin_inj hn _) (tauEquiv n τ).2
    (fun _ => none) (finProdFinEquiv (j, i))
  unfold Ktau tabOf
  have e : addrFin (tapeOf τ) (finProdFinEquiv (j, i)) = deriveN (tapeOf τ) j i := by
    simp only [addrFin, pairAddr, Equiv.symm_apply_apply]
  rw [e] at a
  rw [complete_cached _ H _ _ a]
  simp only [tauEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

/-- Off the derivation addresses the oracle is the background oracle. -/
theorem Ktau_off {n : Nat} (H : Bytes → State) (τ : Fin n → Coord) (x : Bytes)
    (off : ∀ (j : Fin n) (i : Fin KK), x ≠ deriveN (tapeOf τ) j i) : Ktau H τ x = H x := by
  unfold Ktau tabOf
  have : Round102.install (addrFin (tapeOf τ)) (tauEquiv n τ).2 (fun _ => none) x = none := by
    rw [Round102.install_outside _ _ _ _ (fun b => by
      intro e
      exact off (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 e.symm)]
  rw [complete_missing _ H x this]

/-- The lazy mean of any event on the tree of the game, averaged over the tape,
is the mean over the tape and the pre-sampled answers of the lazy mean with the
table installed. -/
theorem average_lazy_eq {n : Nat} (hn : n ≤ 256) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Ev : Round56.Observation → Prop) :
    mean (fun t : Fin n → State => Round154.mass (genN (extTape t) C D) Ev) =
      mean (fun τ : Fin n → Coord =>
        lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ)
          (fun r => if Ev r.2 then (1 : ℚ) else 0)) := by
  have step : ∀ t : Fin n → State,
      Round154.mass (genN (extTape t) C D) Ev =
        mean (fun vals : Fin (n * KK) → State =>
          lazyMean (Round104.materialize (genN (extTape t) C D))
            (Round102.install (addrFin (extTape t)) vals (fun _ => none))
            (fun r => if Ev r.2 then (1 : ℚ) else 0)) := by
    intro t
    exact Round102.presample_distinct (addrFin (extTape t)) (addrFin_inj hn _)
      (Round104.materialize (genN (extTape t) C D)) _ (fun _ => rfl) _
  rw [mean_congr step]
  rw [← mean_prod (fun (t : Fin n → State) (vals : Fin (n * KK) → State) =>
    lazyMean (Round104.materialize (genN (extTape t) C D))
      (Round102.install (addrFin (extTape t)) vals (fun _ => none))
      (fun r => if Ev r.2 then (1 : ℚ) else 0))]
  rw [← mean_equiv (tauEquiv n)
    (fun p : (Fin n → State) × (Fin (n * KK) → State) =>
      lazyMean (Round104.materialize (genN (extTape p.1) C D))
        (Round102.install (addrFin (extTape p.1)) p.2 (fun _ => none))
        (fun r => if Ev r.2 then (1 : ℚ) else 0))]
  rfl

/-- The swap: a complete-oracle bound on the tape-and-answers mean bounds the
lazy mean of the event averaged over the tape. -/
theorem average_mass_le {n : Nat} (hn : n ≤ 256) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Ev : Round56.Observation → Prop) (ε : ℚ)
    (hb : ∀ H : Bytes → State, mean (fun τ : Fin n → Coord =>
      if Ev (run (Ktau H τ) (genN (tapeOf τ) C D)) then (1 : ℚ) else 0) ≤ ε) :
    mean (fun t : Fin n → State => Round154.mass (genN (extTape t) C D) Ev) ≤ ε := by
  rw [average_lazy_eq hn C D Ev]
  apply lazyMean_family_bound
  intro H
  refine le_trans (le_of_eq ?_) (hb H)
  apply mean_congr
  intro τ
  rw [Round104.materialize_eval]
  rfl

#print axioms tauEquiv
#print axioms addrFin_inj
#print axioms Ktau_at
#print axioms Ktau_off
#print axioms average_lazy_eq
#print axioms average_mass_le
end AspisRR.Round195
end
