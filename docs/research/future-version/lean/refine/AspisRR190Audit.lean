import AspisRR190End
import AspisR33Run
import AspisDigTransport

/-! Round 190, step 6: compiled witnesses for the statement-level mismatches
between the existing knowledge-soundness endpoint and `FreshKS` on
`gen coins post D`, and the fixture instance of the explicit bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round190
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4 AspisR33

theorem chain0_reads_ne_nil (D : LiteralByteProtocol.Decoder) (stored : Bytes)
    (H : Bytes → State) (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    (eval H (chainR33 (pr D) stored H pub pf 0).toProgram).1 ≠ [] := by
  have hb : firstCell (LiteralTranscript.samp 0
      (transcriptR33 (pr D) stored H pub pf 0)
      ((pr D).msg stored pf 0 (transcriptR33 (pr D) stored H pub pf 0))) ≠ none :=
    UnifiedSampler.firstCell_some _ _ _ _ _
  have hmap {I J A C : Type} [DecidableEq I] [Inhabited A]
      (label : I → J) (s : Sampler I A C) :
      firstCell (ProgramSamplerMap.map label s) = (firstCell s).map label := by
    cases s <;> rfl
  have hn : firstCell (chainR33 (pr D) stored H pub pf 0) ≠ none := by
    change firstCell (LiteralByteSampler.samp 0 _ _) ≠ none
    unfold LiteralByteSampler.samp
    rw [hmap]
    simpa using hb
  cases h : firstCell (chainR33 (pr D) stored H pub pf 0) with
  | none => exact absurd h hn
  | some a =>
    have := Run.firstCell_mem40 H _ a h
    intro hnil
    rw [hnil] at this
    simp at this

#print axioms chain0_reads_ne_nil

theorem verifier_log_ne_nil (D : LiteralByteProtocol.Decoder) (d : Decision) (i : Input)
    (H : Bytes → State) :
    (eval H (HitMass.verifier D d i)).1 ≠ [] := by
  unfold HitMass.verifier
  rw [Decision.verifier_eval]
  dsimp only
  intro h
  have h1 := (List.append_eq_nil_iff.mp h).1
  have h2 : (eval H (chainR33 (pr D) i.stored H i.statement i.proof 0).toProgram).1 = [] := by
    have := List.flatten_eq_nil_iff.mp h1
    exact this _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩)
  exact chain0_reads_ne_nil D i.stored H i.statement i.proof h2

/-- Mismatch witness 1 (experiment): for EVERY prover, decoder and oracle, the log
of the recorded experiment `AspisR33.exp` is strictly longer than the log of the
single-pass verifier run of the redirect-resistance game, so the two extractor
views never have equal logs. -/
theorem exp_log_strictly_longer (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) :
    (eval H (HitMass.original D dV_aspisR33 P)).1.length <
      (eval H (exp D P)).1.length := by
  rw [exp_log, List.length_append]
  have := verifier_log_ne_nil D dV_aspisR33 (canonInput (eval H P).2) H
  have hpos : 0 < (eval H (HitMass.verifier D dV_aspisR33 (canonInput (eval H P).2))).1.length :=
    List.length_pos_iff.mpr this
  omega

theorem exp_view_not_same (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    ¬ R16CanonExtractor.Same (singleView D P H) (eval H (exp D P)) := by
  intro h
  have := h.log
  have hl := exp_log_strictly_longer D P H
  unfold singleView at this
  simp only [view] at this
  rw [this] at hl
  exact lt_irrefl _ hl

/-- Mismatch witness 2 (event): with a Rust acceptance predicate that never
accepts, the Rust-acceptance failure mass is zero for every prover and oracle;
the left side of `rust_KS_at_transported_budget` is therefore not by itself a
bound on model-acceptance failure. -/
theorem rust_mass_can_vanish {Context : Type} (c : Context) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) :
    AspisRefine.Transport.rustFailureMass (fun _ _ _ => False) c D P H = 0 := by
  unfold AspisRefine.Transport.rustFailureMass
  have h0 : AspisV8R19.CausalFirstHitUnionBound.indicator False = 0 := by
    unfold AspisV8R19.CausalFirstHitUnionBound.indicator
    simp
  simp only [false_and, h0, mean_const]

/-- Fixture: the three work-budget premises are jointly satisfiable, and the
explicit bound for the fixture continuation. -/
theorem fixture_average_END_explicit (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State)
    (extractorCoins : HonestIdeal.Coins) :
    mean (fun coins => weakMass (erase (Round188.gen coins (Round188.fixedPost f) D))) ≤
      ksEps (1573014 + 1) +
      ((1 + 524290 + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      Round179.threeTerm (64 * (9 + Round133.C_V)) Round168.Fixed.Q +
      6*(Round168.Fixed.Q:ℚ)^2/(256^32:ℚ) :=
  average_END_explicit (Round188.fixedPost f) D iv 9 1 Round168.Fixed.Q
    (Round188.fixedPost_hash f) (Round188.fixedPost_count f)
    (Round188.fixedPost_budget f D) extractorCoins

#print axioms verifier_log_ne_nil
#print axioms exp_log_strictly_longer
#print axioms exp_view_not_same
#print axioms rust_mass_can_vanish
#print axioms fixture_average_END_explicit
end AspisRR.Round190
end
