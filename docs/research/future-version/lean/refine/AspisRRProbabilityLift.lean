import AspisRRLazyContext

/-! Operational hybrid probability lift. Simulator code remains a parameter.
The density premise is per CALL on complete interpreter records, not an
adjacent-game inequality. No S1--S5 instance or security endpoint is assumed
proved. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Operational
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisR1 OraclePortStoredExperimentC4 AspisRR.LazyContext
variable {Seed : Type}

/-- Once call cut has passed, the two schedules coincide exactly. -/
theorem after_boundary (cut : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary)
    (k : Nat) (xs hs : List Public) (q : Nat) (h : History) (hk : cut < k) :
    hybridGame cut sample entry sim nc pc adv k xs hs q h =
      hybridGame (cut+1) sample entry sim nc pc adv k xs hs q h := by
  induction adv generalizing k xs hs q h with
  | output f => rfl
  | hash a next ih =>
    simp only [hybridGame]
    congr 1
    funext v
    exact ih v _ _ _ _ _ hk
  | prove x w next ih =>
    simp only [hybridGame]
    rw [call_off_boundary cut k (by omega)]
    congr 1
    funext rh
    exact ih rh.1 _ _ _ _ _ (by omega)
  | prove_h i next ih =>
    simp only [hybridGame]
    congr 1
    funext xh
    rw [call_off_boundary cut k (by omega)]
    congr 1
    funext rh
    exact ih rh.1 _ _ _ _ _ (by omega)

/-- Per-call full-record interpreter domination, conditional on actual table t
and simulator bookkeeping h. Universally quantifying both gives a sufficient
generic premise without assuming reachability closure. A concrete instance may
instead establish it on a closed reachable subset; that restriction is not
proved here. g observes the whole call trace AND returned tracked history. -/
def CallDensity
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (B e : ℚ) : Prop :=
  ∀ seed h t x w g, Bounded g →
    lazyMean (track (Prove entry seed x w) h) t g ≤ B *
      (lazyMean (track (Prove (fun x _ seed => sim seed x h) seed x w) h) t g + e)

/-- Conditional per-call domination passes through the common adaptive prefix
and suffix. Both prover-oracle flavours, bottom and all rejected reads remain
in the actual Program, with no call-local lazyMean or reset in its definition. -/
theorem adjacent_probability (cut : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (B e : ℚ)
    (hB : 1 ≤ B) (he : 0 ≤ e) (density : CallDensity entry sim B e)
    (k : Nat) (xs hs : List Public) (q : Nat) (h : History)
    (t : Table Bytes State) (f : View Bytes State Outcome → ℚ) (hf : Bounded f) :
    lazyMean (hybridGame cut sample entry sim nc pc adv k xs hs q h) t f ≤ B *
      (lazyMean (hybridGame (cut+1) sample entry sim nc pc adv k xs hs q h) t f + e) := by
  induction adv generalizing k xs hs q h t f with
  | output out =>
    simp only [hybridGame, lazyMean]
    nlinarith [(hf ([],⟨out,xs,hs,q,k⟩)).1]
  | hash a next ih =>
    simp only [hybridGame, lazyMean]
    cases ht : t a with
    | some v =>
      simp only [ht]
      exact ih v _ _ _ _ _ _ _ (fun r => hf ((a,v)::r.1,r.2))
    | none =>
      simp only [ht]
      calc
        _ ≤ mean (fun v => B * (lazyMean
            (hybridGame (cut+1) sample entry sim nc pc (next v) k xs hs (q+1)
              ⟨put h.table a v,h.log ++ [(a,v)],h.replies⟩)
            (put t a v) (fun r => f ((a,v)::r.1,r.2)) + e)) :=
          mean_mono (fun v => ih v _ _ _ _ _ _ _ (fun r => hf ((a,v)::r.1,r.2)))
        _ = _ := mean_affine _ _ _
  | prove x w next ih =>
    by_cases hk : k = cut
    · subst k
      simp only [hybridGame]
      rw [(call_at_boundary cut entry sim (pc cut) h x w).1,
        (call_at_boundary cut entry sim (pc cut) h x w).2]
      simp only [after_boundary cut sample entry sim nc pc _ (cut+1) _ _ _ _ (by omega)]
      exact postprocess _ _ _ t f B e (density (pc cut) h t x w) hf
    · simp only [hybridGame]
      rw [call_off_boundary cut k hk]
      exact shared_prefix _ _ _ t f B e
        (fun rh t' f' hf' => ih rh.1 _ _ _ _ _ t' f' hf') hf
  | prove_h i next ih =>
    simp only [hybridGame]
    apply shared_prefix _ _ _ t f B e _ hf
    intro xh t' f' hf'
    by_cases hk : k = cut
    · subst k
      rw [(call_at_boundary cut entry sim (pc cut) xh.2 xh.1.1 xh.1.2).1,
        (call_at_boundary cut entry sim (pc cut) xh.2 xh.1.1 xh.1.2).2]
      simp only [after_boundary cut sample entry sim nc pc _ (cut+1) _ _ _ _ (by omega)]
      exact postprocess _ _ _ t' f' B e
        (density (pc cut) xh.2 t' xh.1.1 xh.1.2) hf'
    · rw [call_off_boundary cut k hk]
      exact shared_prefix _ _ _ t' f' B e
        (fun rh t'' f'' hf'' => ih rh.1 _ _ _ _ _ t'' f'' hf'') hf'

/-- Appending the SAME verifier is postprocessing of the whole game record.
In particular f can inspect its final combined digest log and extractor coins. -/
theorem H_adjacent (cut : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (B e : ℚ) (hB : 1 ≤ B) (he : 0 ≤ e)
    (density : CallDensity entry sim B e) (f : Run → ℚ) (hf : Bounded f) :
    lazyMean (H cut sample entry sim nc pc D d adv) (fun _ => none) f ≤ B *
      (lazyMean (H (cut+1) sample entry sim nc pc D d adv) (fun _ => none) f + e) := by
  unfold H experiment
  apply postprocess _ _ _ _ _ B e _ hf
  intro g hg
  exact adjacent_probability cut sample entry sim nc pc adv B e hB he density
    0 [] [] 0 ⟨fun _ => none,[],[]⟩ _ g hg

/-- Eight attempt positions per call give the explicit campaign exponent.
This composes the actual H programs, not an arbitrary family of laws. -/
theorem operational_composition (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (δ : ℚ) (εSim : Nat → ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (he : ∀ j < cap, 0 ≤ εSim j)
    (density : ∀ j < cap, CallDensity entry sim (poleFactor δ ^ 8) (εSim j))
    (f : Run → ℚ) (hf : Bounded f) :
    lazyMean (H 0 sample entry sim nc pc D d adv) (fun _ => none) f ≤
      poleFactor δ ^ (8*cap) *
        (lazyMean (H cap sample entry sim nc pc D d adv) (fun _ => none) f +
          ∑ j ∈ Finset.range cap, εSim j) := by
  have hA : 1 ≤ poleFactor δ := by
    have hp : 0 < 1-δ := by linarith
    have hi : 0 < (1-δ)⁻¹ := inv_pos.mpr hp
    have hid : (1-δ) * (1-δ)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hp)
    unfold poleFactor
    nlinarith
  have hB : 1 ≤ poleFactor δ ^ 8 := one_le_pow₀ hA
  simpa only [Finset.prod_const, Finset.card_range, ← pow_mul] using
    ratio_additive_compose
      (fun j => lazyMean (H j sample entry sim nc pc D d adv) (fun _ => none) f)
      (fun _ => poleFactor δ ^ 8) εSim cap (fun _ _ => hB) he
      (fun j hj => H_adjacent j sample entry sim nc pc D d adv _ _ hB (he j hj)
        (density j hj) f hf)

/-- The simulated endpoint uses the existing independently defined allSimGame.
The structural call limit is stronger than the run-wise Budget in RR_weak. -/
theorem H_all (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (budget : CallLimit cap adv 0) :
    H cap sample entry sim nc pc D d adv =
      experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
        ⟨fun _ => none,[],[]⟩) := by
  unfold H
  rw [hybrid_all cap sample entry sim nc pc adv 0 [] [] 0 _ budget]

/-- Average over the independently selected finite private tape. The ideal
security bound C is a separate premise; no KS/Prog/WH premise is discharged. -/
theorem campaign_probability_lift {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (cap : Nat)
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State Reply)
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Tape → Nat → Seed) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (adv : Adversary) (budget : CallLimit cap adv 0)
    (δ : ℚ) (εSim : Nat → ℚ) (C : ℚ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (he : ∀ j < cap, 0 ≤ εSim j)
    (density : ∀ j < cap, CallDensity entry sim (poleFactor δ ^ 8) (εSim j))
    (f : Run → ℚ) (hf : Bounded f)
    (ideal : mean (fun t => lazyMean
      (experiment D d (allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0
        ⟨fun _ => none,[],[]⟩)) (fun _ => none) f) ≤ C) :
    mean (fun t => lazyMean
      (realExperiment sample entry nc pc D d adv t) (fun _ => none) f) ≤
      poleFactor δ ^ (8*cap) * (C + ∑ j ∈ Finset.range cap, εSim j) := by
  have hfactor : 0 ≤ poleFactor δ ^ (8*cap) := by
    apply pow_nonneg
    exact inv_nonneg.mpr (by linarith)
  have bound := mean_mono (fun t : Tape =>
    operational_composition cap sample entry sim (nc t) (pc t) D d adv δ εSim
      hδ0 hδ1 he density f hf)
  rw [mean_affine] at bound
  have endpoints : mean (fun t => lazyMean
      (realExperiment sample entry nc pc D d adv t) (fun _ => none) f) ≤
      poleFactor δ ^ (8*cap) *
        (mean (fun t => lazyMean
          (experiment D d (allSimGame sample sim (nc t) (pc t) adv 0 [] [] 0
            ⟨fun _ => none,[],[]⟩)) (fun _ => none) f) +
          ∑ j ∈ Finset.range cap, εSim j) := by
    simpa only [H_zero, realExperiment, H_all cap sample entry sim _ _ D d adv budget]
      using bound
  exact endpoints.trans (mul_le_mul_of_nonneg_left
    (add_le_add ideal (le_refl _)) hfactor)

#print axioms after_boundary
#print axioms adjacent_probability
#print axioms H_adjacent
#print axioms operational_composition
#print axioms H_all
#print axioms campaign_probability_lift
end AspisRR.Operational
end
