import AspisRR196_195Outside
import AspisRR195Family

/-! Round 195, item 1 (assembly): the lazy mean of `Outside2`, averaged over the
tape, as a mean over the tape and the pre-sampled answers at the derivation
addresses of every call, of a complete-oracle statement. For a tape whose `n` seeds
are pairwise distinct (`GoodTape`) the derivation addresses of all calls are
distinct (`deriveN_inj`), so the lazy oracle is pre-sampled at all `n * 262144` of
them (`Round102.presample_distinct`). No bound on `n` is used; tapes with a repeated
seed are left to the seed-collision term. The pair (tape, pre-sampled answers) is a
product of `n` uniform coordinates `Coord = State x (Fin 262144 -> State)`
(`tauEquiv`), and `lazyMean_family_bound` swaps this product mean with the lazy
oracle for the tape-dependent trees. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196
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

/-- The `n` seeds of a tape are pairwise distinct. -/
def GoodTape (n : Nat) (t : Nat → State) : Prop :=
  ∀ a b : Fin n, t a = t b → a = b

theorem pairAddr_inj {n : Nat} (t : Nat → State) (hg : GoodTape n t) :
    Function.Injective (pairAddr (n := n) t) := by
  intro p q e
  have := deriveN_inj t p.1 q.1 p.2 q.2 p.2.isLt q.2.isLt e
  exact Prod.ext (hg _ _ this.2) (Fin.ext this.1)

def addrFin {n : Nat} (t : Nat → State) : Fin (n * KK) → Bytes :=
  fun c => pairAddr t (finProdFinEquiv.symm c)

theorem addrFin_inj {n : Nat} (t : Nat → State) (hg : GoodTape n t) :
    Function.Injective (addrFin (n := n) t) :=
  fun _ _ e => (finProdFinEquiv.symm).injective (pairAddr_inj t hg e)

def tabOf {n : Nat} (τ : Fin n → Coord) : Table Bytes State :=
  Round102.install (addrFin (tapeOf τ)) (tauEquiv n τ).2 (fun _ => none)

/-- The complete oracle of the pre-sampled experiment: the pre-sampled answers at
the derivation addresses, the background oracle `H` elsewhere. -/
def Ktau {n : Nat} (H : Bytes → State) (τ : Fin n → Coord) : Bytes → State :=
  complete (tabOf τ) H

/-- The answer at the derivation address of call `j`, position `i`, on a tape whose
seeds are pairwise distinct. -/
theorem Ktau_at {n : Nat} (H : Bytes → State) (τ : Fin n → Coord)
    (hg : GoodTape n (tapeOf τ)) (j : Fin n) (i : Fin KK) :
    Ktau H τ (deriveN (tapeOf τ) j i) = (τ j).2 i := by
  have a := Round102.install_at (addrFin (tapeOf τ)) (addrFin_inj _ hg) (tauEquiv n τ).2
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

/-- The lazy mean of any event on the tree of the game, over the tapes with distinct
seeds, is the mean over the tape and the pre-sampled answers of the lazy mean with the
table installed. Tapes with a repeated seed contribute zero on both sides. -/
theorem average_lazy_eq {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Ev : Round56.Observation → Prop) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then Round154.mass (genN (extTape t) C D) Ev else 0) =
      mean (fun τ : Fin n → Coord =>
        lazyMean (Round104.materialize (genN (tapeOf τ) C D)) (tabOf τ)
          (fun r => if GoodTape n (tapeOf τ) ∧ Ev r.2 then (1 : ℚ) else 0)) := by
  have step : ∀ t : Fin n → State,
      (if GoodTape n (extTape t) then Round154.mass (genN (extTape t) C D) Ev else 0) =
        mean (fun vals : Fin (n * KK) → State =>
          lazyMean (Round104.materialize (genN (extTape t) C D))
            (Round102.install (addrFin (extTape t)) vals (fun _ => none))
            (fun r => if GoodTape n (extTape t) ∧ Ev r.2 then (1 : ℚ) else 0)) := by
    intro t
    by_cases hg : GoodTape n (extTape t)
    · rw [if_pos hg]
      simp only [hg, true_and]
      exact Round102.presample_distinct (addrFin (extTape t)) (addrFin_inj _ hg)
        (Round104.materialize (genN (extTape t) C D)) _ (fun _ => rfl) _
    · rw [if_neg hg]
      simp only [hg, false_and, if_false, FS.lazyMean_const, mean_const]
  rw [mean_congr step]
  rw [← mean_prod (fun (t : Fin n → State) (vals : Fin (n * KK) → State) =>
    lazyMean (Round104.materialize (genN (extTape t) C D))
      (Round102.install (addrFin (extTape t)) vals (fun _ => none))
      (fun r => if GoodTape n (extTape t) ∧ Ev r.2 then (1 : ℚ) else 0))]
  rw [← mean_equiv (tauEquiv n)
    (fun p : (Fin n → State) × (Fin (n * KK) → State) =>
      lazyMean (Round104.materialize (genN (extTape p.1) C D))
        (Round102.install (addrFin (extTape p.1)) p.2 (fun _ => none))
        (fun r => if GoodTape n (extTape p.1) ∧ Ev r.2 then (1 : ℚ) else 0))]
  rfl

/-- The swap: a complete-oracle bound on the tape-and-answers mean, restricted to the
tapes with distinct seeds, bounds the lazy mean of the event averaged over those tapes. -/
theorem average_mass_le {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (Ev : Round56.Observation → Prop) (ε : ℚ)
    (hb : ∀ H : Bytes → State, mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Ev (run (Ktau H τ) (genN (tapeOf τ) C D)) then (1 : ℚ)
        else 0) ≤ ε) :
    mean (fun t : Fin n → State =>
      if GoodTape n (extTape t) then Round154.mass (genN (extTape t) C D) Ev else 0) ≤ ε := by
  rw [average_lazy_eq C D Ev]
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
end AspisRR.Round196
end
