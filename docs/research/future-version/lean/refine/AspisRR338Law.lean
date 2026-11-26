import AspisRR338Blocks
import AspisRR338Prediction

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round338
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round320
attribute [local instance] Classical.propDecidable

/-- Exact seed-averaged salt pre-sampling for any family of oracle programs
and any complete-view score. Colliding seed tapes are zero on both sides;
they are not conditioned away. No independence of a resulting prefix is assumed. -/
theorem seed_salt_lazy_law {O : Type} (n : Nat)
    (P : (Fin n → State) → Program Bytes State O)
    (score : (Fin n → State) → View Bytes State O → ℚ) :
    mean (fun t : Fin n → State => if Function.Injective t then
      lazyMean (P t) emptyTable (score t) else 0) =
    mean (fun tau : Fin n → Round196.Coord =>
      lazyMean (P (fun j => (tau j).1)) (Round196.tabOf tau)
        (fun r => if Function.Injective (fun j => (tau j).1) then
          score (fun j => (tau j).1) r else 0)) := by
  have step (t : Fin n → State) :
      (if Function.Injective t then lazyMean (P t) emptyTable (score t) else 0) =
      mean (fun vals : Fin (n * Round196.KK) → State =>
        lazyMean (P t) (Round102.install (Round196.addrFin (Round196.extTape t)) vals emptyTable)
          (fun r => if Function.Injective t then score t r else 0)) := by
    by_cases good : Function.Injective t
    · have addresses : Round196.GoodTape n (Round196.extTape t) := by
        intro a b eq
        apply good
        simpa only [Round196.extTape_at] using eq
      simp only [ite_eq_left good]
      exact Round102.presample_distinct _ (Round196.addrFin_inj _ addresses) (P t)
        emptyTable (fun _ => rfl) (score t)
    · simp only [ite_eq_right good,FS.lazyMean_const,mean_const]
  rw [mean_congr step]
  rw [← mean_prod (fun (t : Fin n → State) (vals : Fin (n * Round196.KK) → State) =>
    lazyMean (P t) (Round102.install (Round196.addrFin (Round196.extTape t)) vals emptyTable)
      (fun r => if Function.Injective t then score t r else 0))]
  rw [← mean_equiv (Round196.tauEquiv n)
    (fun p : (Fin n → State) × (Fin (n * Round196.KK) → State) =>
      lazyMean (P p.1) (Round102.install (Round196.addrFin (Round196.extTape p.1)) p.2 emptyTable)
        (fun r => if Function.Injective p.1 then score p.1 r else 0))]
  rfl

/-- Specialization to the corrected event on the actual interleaved item-29
program. The entire prefix and its earlier verifier reads remain in the score. -/
theorem item29_prestart_presampling {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) :
    mean (fun t : Fin n → State => if Function.Injective t then
      item29PrestartMass (Round196.extTape t) C D else 0) =
    mean (fun tau : Fin n → Round196.Coord =>
      lazyMean (blockProgram (Round196.sampleN (Round196.tapeOf tau))
        (callCodeN item29Node (Round196.tapeOf tau)) Round155.tape Round155.tape D
          (RoundKS14.decision RoundKS14.separatedNode) C 0 Round168.Fixed.initial)
        (Round196.tabOf tau)
        (fun r => if Function.Injective (fun j => (tau j).1) then
          (if PrestartLeafRead item29Node 262144 r.2 then (1:ℚ) else 0) else 0)) := by
  exact seed_salt_lazy_law n
    (fun t => blockProgram (Round196.sampleN (Round196.extTape t))
      (callCodeN item29Node (Round196.extTape t)) Round155.tape Round155.tape D
        (RoundKS14.decision RoundKS14.separatedNode) C 0 Round168.Fixed.initial)
    (fun _ r => if PrestartLeafRead item29Node 262144 r.2 then (1:ℚ) else 0)

/-- Seed collisions are an explicit additive charge; the noncolliding
submass remains averaged over seeds rather than bounded at each fixed seed. -/
theorem average_with_seed_collisions {n : Nat} (f : (Fin n → State) → ℚ)
    (cap : ∀ t, f t ≤ 1) :
    mean f ≤ mean (fun t => if Function.Injective t then f t else 0) +
      Round321.seedCollision n := by
  have point (t : Fin n → State) : f t ≤
      (if Function.Injective t then f t else 0) +
      (if Function.Injective t then (0:ℚ) else 1) := by
    by_cases good : Function.Injective t
    · simp only [ite_eq_left good,add_zero,le_refl]
    · simpa only [ite_eq_right good,zero_add] using cap t
  calc
    _ ≤ mean (fun t => (if Function.Injective t then f t else 0) +
        (if Function.Injective t then (0:ℚ) else 1)) := FS.mean_mono point
    _ = mean (fun t : Fin n → State => if Function.Injective t then f t else 0) +
        mean (fun t : Fin n → State => if Function.Injective t then (0:ℚ) else 1) :=
      Round196.mean_add' _ _
    _ ≤ _ := add_le_add_left (Round321.seed_collision_bound n) _

theorem item29_prestart_mass_cap {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) : item29PrestartMass tape C D ≤ 1 := by
  apply Round102.lazyMean_bound
  intro H
  split <;> norm_num

#print axioms average_with_seed_collisions
#print axioms item29_prestart_mass_cap
#print axioms seed_salt_lazy_law
#print axioms item29_prestart_presampling
end AspisRR.Round338
end
