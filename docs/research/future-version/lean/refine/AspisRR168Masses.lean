import AspisRR168End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168.Fixed
open Round163 (counter trace_owner_bound)
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] campaign sample inputs readAll callCode indexedValue jointRun jointLog

/-- Parsing is required by the same (terminal seedTape) verifier even on malformed (inputs seedTape). -/
theorem verifier_nonempty (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (f : Input)
    (accepted : (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 f)).2 = true)
    (empty : f.stored = []) : False := by
  let o : Outcome := ⟨f,[],[],0,0⟩
  have ok : (eval H (AspisRR.experiment D AspisR33.dV_aspisR33 (.done o))).2.2 = true := by
    simpa only [AspisRR.experiment,eval_bind,eval] using accepted
  obtain ⟨p,q,parsed,_⟩ := Round51.accepted_paths D (.done o) H ok
  change AspisOneTx.parseSummed f.stored = some p at parsed
  rw [empty] at parsed
  have header := AspisOneTx.parseSummed_header [] p parsed
  have len := ((AspisOneTx.acceptsSummed_iff []).mp header.1).1
  simp at len

theorem off_gate_stored (seedTape : Nat → State) (f : Input) (H : Bytes → State) (off : H probe ≠ 0) :
    (outcome f ((secondTrack seedTape) H).2.1 (H probe)).forgery.stored = [] := by
  simp only [outcome,if_neg off]
  have old := (Round163Core.published_fields ((salts seedTape) ((nextHistory seedTape) H))
    (base ((nextHistory seedTape) H).replies.length) Round155.fixedPublic ((nextHistory seedTape) H) H).2.2
  simpa only [(secondTrack seedTape),track_eval,(callCode seedTape),Round155.fallback] using old

theorem accepts_gate (seedTape : Nat → State) (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (run H ((campaign seedTape) f D)).2.1.2 = true) : H probe = 0 := by
  by_contra off
  have accepted := ((run_decision seedTape) f D H).symm.trans ok
  exact verifier_nonempty D H (outcome f ((secondTrack seedTape) H).2.1 (H probe)).forgery accepted
    ((off_gate_stored seedTape) f H off)

theorem acceptance_collision (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (run H ((T seedTape) D)).2.1.2 = true) : Round56.Collision 0 Q (run H ((T seedTape) D)) :=
  (gate_collision seedTape) (Round158.acceptedInput D) D H ((accepts_gate seedTape) (Round158.acceptedInput D) D H ok)

theorem mass_inclusion (P : Trace SRun (Outcome × Bool)) (E F : Round56.Observation → Prop)
    (subset : ∀ H, E (run H P) → F (run H P)) : mass P E ≤ mass P F := by
  unfold mass
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  by_cases hit : E (run H P)
  · simp only [if_pos hit,if_pos (subset H hit)]
    exact le_refl _
  · simp only [if_neg hit]; split <;> norm_num

theorem reused_accepts (P : Trace SRun (Outcome × Bool)) (z : Round56.Observation)
    (coins : HonestIdeal.Coins) (h : reused P coins z) : z.2.1.2 = true := h.1

theorem residual_zero (P : Trace SRun (Outcome × Bool)) (D : LiteralByteProtocol.Decoder)
    (iv : State) (q : Nat) (coins : HonestIdeal.Coins)
    (subset : ∀ H, (run H P).2.1.2 = true → Round56.Collision iv q (run H P)) :
    mass P (Round117.acceptedResidual D iv q P coins) = 0 := by
  apply Round158.zero_mass
  intro H h
  exact h.2.2.1 (subset H h.1.1)

theorem numerical_masses (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    (delta ≤ mass ((T seedTape) D) (fun z => z.2.1.2 = true) ∧
      mass ((T seedTape) D) (fun z => z.2.1.2 = true) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (delta ≤ mass ((T seedTape) D) (reused ((T seedTape) D) coins) ∧
      mass ((T seedTape) D) (reused ((T seedTape) D) coins) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (delta ≤ mass ((T seedTape) D) (Round56.Collision 0 Q) ∧
      mass ((T seedTape) D) (Round56.Collision 0 Q) ≤ 6*1574126^2/(256^32 : ℚ)) ∧
    (0 ≤ mass ((T seedTape) D) Round67.DuplicateHonestLeaf ∧
      mass ((T seedTape) D) Round67.DuplicateHonestLeaf ≤ (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ)) ∧
    (0 ≤ mass ((T seedTape) D) (Round162.AcceptedReuse D) ∧
      mass ((T seedTape) D) (Round162.AcceptedReuse D) ≤
        (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 6*1574126^2/(256^32 : ℚ)) := by
  have acceptance := (mass_inclusion ((T seedTape) D) (fun z => z.2.1.2 = true) (Round56.Collision 0 Q)
    ((acceptance_collision seedTape) D)).trans ((collision_bounds seedTape) D).2
  have reuse := (mass_inclusion ((T seedTape) D) (reused ((T seedTape) D) coins) (fun z => z.2.1.2 = true)
    (fun H h => reused_accepts ((T seedTape) D) (run H ((T seedTape) D)) coins h)).trans acceptance
  exact ⟨⟨((positive_acceptance seedTape) D coins).1,acceptance⟩,
    ⟨((positive_acceptance seedTape) D coins).2,reuse⟩,(collision_bounds seedTape) D,(duplicate_bounds seedTape) D,(accepted_reuse_bounds seedTape) D⟩

theorem residual_mass (seedTape : Nat → State) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    mass ((T seedTape) D) (Round117.acceptedResidual D 0 Q ((T seedTape) D) coins) = 0 := by
  exact residual_zero ((T seedTape) D) D 0 Q coins ((acceptance_collision seedTape) D)

#print axioms verifier_nonempty
#print axioms off_gate_stored
#print axioms accepts_gate
#print axioms acceptance_collision
#print axioms mass_inclusion
#print axioms reused_accepts
#print axioms residual_zero
#print axioms numerical_masses
#print axioms residual_mass
end AspisRR.Round168.Fixed
end
