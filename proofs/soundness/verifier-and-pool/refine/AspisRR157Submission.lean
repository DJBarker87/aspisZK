import AspisRR157Satisfier

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

theorem forgery_fields (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign D))).2.1.forgery.statement = Round155.fixedPublic ∧
    (eval H (erase (campaign D))).2.1.forgery.stored = [] := by
  rw [← run_projection,(actual D H).2.1]
  have fields := published_fields (base 1) Round155.fixedPublic (nextHistory H) H
  have tracked : (secondTrack H).2.1 =
      (eval H (publishedCode (base 1) 0 Round155.fixedPublic (nextHistory H))).2 := by
    simp only [secondTrack,track_eval,callCode,(ledger_lengths H).2]
  change (outcome (secondTrack H).2.1).forgery.statement = _ ∧
    (outcome (secondTrack H).2.1).forgery.stored = _
  rw [tracked]
  exact fields.2

theorem not_new (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ¬ NewStatement (eval H (erase (campaign D))) := by
  rw [← run_projection]
  change ¬ (run H (campaign D)).2.1.1.forgery.statement ∉
    (run H (campaign D)).2.1.1.queried
  have fields := (forgery_fields D H).1
  rw [← run_projection] at fields
  rw [(actual D H).2.1] at fields ⊢
  simp only [outcome,fields,List.mem_cons,List.mem_singleton,not_not]
  exact Or.inl fields

theorem rejected (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    (eval H (erase (campaign D))).2.2 ≠ true := by
  intro ok
  let G := VisitTrace.game (Round155.sample Round155.fixedPublic) callCode
    Round155.tape Round155.tape adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
  have proj : (eval H (erase (campaign D))).2.1 = (eval H (erase G)).2 := by
    simp only [campaign,VisitTrace.erase_experiment,AspisRR.experiment,eval_bind,eval]
    rfl
  rw [campaign,VisitTrace.erase_experiment] at ok
  obtain ⟨p,q,parsed,_⟩ := Round51.accepted_paths D (erase G) H ok
  rw [← proj,(forgery_fields D H).2] at parsed
  have header := AspisOneTx.parseSummed_header [] p parsed
  have len := ((AspisOneTx.acceptsSummed_iff []).mp header.1).1
  simp at len

theorem zero_mass (D : LiteralByteProtocol.Decoder) (E : Round56.Observation → Prop)
    (never : ∀ H, ¬ E (run H (campaign D))) : Round154.mass (campaign D) E = 0 := by
  unfold Round154.mass
  calc
    _ = lazyMean (Round104.materialize (campaign D)) emptyTable (fun _ => (0:ℚ)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [Round104.materialize_eval]
      simp only [if_neg (never H)]
    _ = 0 := FS.lazyMean_const _ _ _

theorem reused_residual_masses (D : LiteralByteProtocol.Decoder) (iv : State)
    (coins : HonestIdeal.Coins) :
    Round154.mass (campaign D) (Round154.reused (campaign D) coins) = 0 ∧
    Round154.mass (campaign D) (Round117.acceptedResidual D iv
      (2*Round89.cellCount 18+1264) (campaign D) coins) = 0 := by
  have noReuse (H : Bytes → State) : ¬ Round154.reused (campaign D) coins (run H (campaign D)) := by
    rw [Round154.reused,run_projection]
    exact fun h => not_new D H h.2.1
  exact ⟨zero_mass D _ noReuse,zero_mass D _ (fun H h => noReuse H h.1)⟩

/-- The unchanged submission shape cannot exercise positive reused acceptance. -/
theorem unchanged_submission_obstruction (D : LiteralByteProtocol.Decoder) (iv : State)
    (coins : HonestIdeal.Coins) :
    ¬ (0 < Round154.mass (campaign D) (Round154.reused (campaign D) coins) ∨
      0 < Round154.mass (campaign D) (Round117.acceptedResidual D iv
        (2*Round89.cellCount 18+1264) (campaign D) coins)) := by
  rw [(reused_residual_masses D iv coins).1,(reused_residual_masses D iv coins).2]
  exact not_or.mpr ⟨lt_irrefl _,lt_irrefl _⟩

#print axioms forgery_fields
#print axioms not_new
#print axioms rejected
#print axioms zero_mass
#print axioms reused_residual_masses
#print axioms unchanged_submission_obstruction
end AspisRR.Round157
end
