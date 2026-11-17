import AspisRRKSSelectedScan
import AspisRRObligationHybridFixed

/-! Exact selected-hit test transport through the fixed conditional call law,
and two interface diagnostics. No mixed KS estimate is assumed here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSProgrammedLaw
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisRR.Fixed AspisRR.KSSelectedScan AspisRR.ReadScope
open AspisRR.LazyContext AspisRR.HonestIdeal
attribute [local instance] Classical.propDecidable

/-- SAME complete record and prior table on both sides. The selected hit
observable is the actual KS test by hit_iff, including the completion suffix.
This is an equality of call laws, not a new mass estimate. -/
theorem conditional_selected_hit (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (law : ConditionalTableLawFixed S n code) (x : Public) (h : History)
    (cls : AspisRec40.HitMass.Classifier) :
    probability (S x h) (fun r =>
      ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table r.log,
        siteHit AspisRows40.FinalStarts.decFinal cls s) =
    mean (fun tape : Fin n => lazyMean (code tape x h) h.table (fun run =>
      AspisV8R19.CausalFirstHitUnionBound.indicator (hitsChain3 AspisRows40.FinalStarts.decFinal cls h.table run.2.log))) := by
  have eq := law.2.2 x h (fun r =>
    AspisV8R19.CausalFirstHitUnionBound.indicator (hitsChain3 AspisRows40.FinalStarts.decFinal cls h.table r.log))
  rw [← eq]
  unfold probability
  apply congrArg List.sum
  apply List.map_congr_left
  intro ow member
  rw [hit_iff _ _ 0]
  by_cases hit : ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table ow.1.log,
    siteHit AspisRows40.FinalStarts.decFinal cls s
  · simp [hit, AspisV8R19.CausalFirstHitUnionBound.indicator]
  · simp [hit, AspisV8R19.CausalFirstHitUnionBound.indicator]

/-- The SAME provider's retained call log is its ordinary interpreter trace,
including materializations and duplicates; this is the exact first-hit test. -/
theorem provider_selected_hit (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (provider : ChronologicalProviderFixed n c code)
    (tape : Fin n) (x : Public) (h : History) (H : Bytes → State)
    (cls : AspisRec40.HitMass.Classifier) :
    (∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 h.table
        (eval (complete h.table H) (code tape x h)).2.log,
        siteHit AspisRows40.FinalStarts.decFinal cls s) ↔
      hitsChain3 AspisRows40.FinalStarts.decFinal cls h.table
        (eval (complete h.table H) (code tape x h)).1 := by
  rw [(provider.2 tape x h H).1]
  exact (hit_iff _ _ _ _ _).symm

/-- Equality attachment alone does not certify coverage by the final parser.
Empty selection makes DecoderPathsFixed true, for ANY log/table/path/roots. -/
def emptyFinal (target : Bytes) (roots : List State) : FinalObserver :=
  fun _ => ⟨target,roots,∅⟩

theorem empty_selection_decoder (H : Bytes → State) (log : List (Bytes × State))
    (h : History) (r : CallRecord) (path : PathAnnotation)
    (target : Bytes) (roots : List State) :
    DecoderAdmissible (emptyFinal target roots) (emptyFinal target roots) ∧
    DecoderPathsFixed H log h r path (emptyFinal target roots) := by
  refine ⟨rfl, ?_⟩
  intro i av chosen
  exact False.elim (Finset.notMem_empty i chosen)

/-- At a successful fresh KS site, that admissible empty selection differs
from the actual KS scan. Preconditions are the library's fresh/decode gate;
this is not a counterexample to fresh-root KS failure or to the Rust parser. -/
theorem empty_selection_misses_KS (t : Table Bytes State) (a : Bytes) (v : State)
    (fresh : t a = none) (decoded : AspisRows40.FinalStarts.decFinal a t ≠ none)
    (target : Bytes) (roots : List State) (r : CallRecord) :
    (emptyFinal target roots r).selected = ∅ ∧
      selected AspisRows40.FinalStarts.decFinal t [(a,v)] = {0} := by
  constructor
  · rfl
  · simp [selected, scan, fresh, decoded]

/-- The tenth row is NOT universally impossible for a toy. A constant public
family satisfies it with zero errors. This supplies no HybridAdmissible
attachment to the actual operational family (or the real client). -/
theorem constant_public_hybrid (cap : Nat) (p : PublicRecord) :
    PublicHybridLawFixed cap (fun _ f => f p) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨by intros; exact ⟨le_refl _, le_refl _, le_refl _⟩, ?_⟩
  intro j within f bounded
  have factor : 1 ≤ poleFactor deltaBar := by
    have positive : 0 < 1 - deltaBar := by linarith [deltaBar_range.2]
    have inverse := mul_inv_cancel₀ (ne_of_gt positive)
    have nonnegative : 0 ≤ (1 - deltaBar)⁻¹ := le_of_lt (inv_pos.mpr positive)
    unfold poleFactor
    nlinarith [deltaBar_range.1]
  have power : 1 ≤ poleFactor deltaBar ^ 8 := one_le_pow₀ factor
  simpa using mul_le_mul_of_nonneg_right power (bounded p).1

#check @provider_selected_hit
#print axioms provider_selected_hit
#check @conditional_selected_hit
#print axioms conditional_selected_hit
#check @empty_selection_decoder
#print axioms empty_selection_decoder
#check @empty_selection_misses_KS
#print axioms empty_selection_misses_KS
#check @constant_public_hybrid
#print axioms constant_public_hybrid
end AspisRR.KSProgrammedLaw
end
