import AspisRR236Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round238
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round228 AspisRR.Round229 AspisRR.Round230 AspisRR.Round236
attribute [local instance] Classical.propDecidable

/-- A decodable selected-row address read by the sampler contradicts prefix inertness. -/
theorem sampler_prefix_impossible {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (a : Bytes) (u : State)
    (hl : (run H (genNK tape C D)).1[i]? = some (a,u))
    (hs : (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler)
    (prelog : List (Bytes × State)) (T : Table Bytes State)
    (hT : ∀ b z, T b = some z → (b,z) ∈ prelog)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) (inert : NodeInert prelog) : False := by
  obtain ⟨_, _, _, _, cls⟩ := genNK_entry_class_vis tape C D H i a u hl
  obtain ⟨live, _, _, _⟩ := decodable_class prelog inert a T hT hdec
  rcases cls with ha | ⟨hv, _⟩ | ⟨_, hn⟩ | ⟨hi, _⟩
  · rw [hs] at ha; cases ha
  · rw [hs] at hv; cases hv
  · exact hn live
  · rw [hs] at hi; cases hi

/-- At a selected accepted pass, an identified earlier read is adversarial, verifier-origin,
    or binds the forged root to an earlier honest visit, collision, or domain event. -/
theorem prefix_read_classified {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (i : Nat) (a : Bytes) (u : State) (o : VisitTrace.Origin), i < before.length →
      before[i]? = some (a,u) →
      (run H (genNK tape C D)).2.2.1[i]? = some o →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      o = VisitTrace.Origin.adversary ∨ o = VisitTrace.Origin.verifier ∨
      ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
        ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
          root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
          BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
          AspisRR.Round220.DomainPrefixAnswer (before ++ V)) := by
  obtain ⟨bs, lg, og, binding⟩ := prefix_honest_forged_binding tape C D H iv Q
  refine ⟨bs, lg, og, ?_⟩
  intro pre post L V inp eq before i a u o hi read hor T hT dec inert budget j u' hj
  cases o with
  | adversary => exact Or.inl rfl
  | verifier => exact Or.inr (Or.inl rfl)
  | simulator => exact Or.inr (Or.inr (binding pre post L V inp eq i a u hi read hor T hT dec inert budget j u' hj))
  | sampler =>
    exfalso
    apply sampler_prefix_impossible tape C D H i a u _ hor (before ++ V) T hT dec inert
    have full : (run H (genNK tape C D)).1 = before ++ (V ++ post.flatMap KBlk.log) := by
      rw [lg, eq]
      simp [before, List.flatMap_append, KBlk.log, List.append_assoc]
    rw [full, List.getElem?_append_left hi]
    exact read

#print axioms sampler_prefix_impossible
#print axioms prefix_read_classified
end AspisRR.Round238
end
