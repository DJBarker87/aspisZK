import AspisRR236Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round244
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round228 AspisRR.Round229 AspisRR.Round230 AspisRR.Round231 AspisRR.Round235 AspisRR.Round236
attribute [local instance] Classical.propDecidable

theorem prefix_honest_forged_binding_good {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∀ (bs : List KBlk),
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log →
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig →
      (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis →
      GoodK tape D H bs 0 →
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
        bs = pre ++ KBlk.sub L inp true V :: post →
        let before := pre.flatMap KBlk.log ++ L
        ∀ (i : Nat) (a : Bytes) (u : State), i < before.length →
        before[i]? = some (a,u) →
        (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.simulator →
        ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
        AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
        FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
        ∀ (j : Nat) (u' : State),
        (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
        ∃ root : State, LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
          ((∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
            root ∈ (Round47.drawn w.publicInput w.history w.call).roots) ∨
            BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) ∨
            AspisRR.Round220.DomainPrefixAnswer (before ++ V)) := by
  intro bs lg og vs good pre post L V inp eq before i a u hi hread hor T hT hdec inert budget j u' hj
  have good' := good
  rw [eq] at good'
  have orig : ((pre ++ [KBlk.sub L inp true V]).flatMap KBlk.orig)[i]? =
      some VisitTrace.Origin.simulator := by
    have e : bs = (pre ++ [KBlk.sub L inp true V]) ++ post := by simpa [List.append_assoc] using eq
    rw [og, e, List.flatMap_append, List.getElem?_append_left] at hor
    · exact hor
    · rw [flat_orig_lengthK]
      simp [List.flatMap_append, KBlk.log, before] at *
      omega
  obtain ⟨p, mid, S, CL, w, ep, hlo, hhi, hs⟩ := simulator_before_selected pre L V inp true i hi orig
  have goodcall : GoodK tape D H (p ++ KBlk.call S CL w ::
      (mid ++ KBlk.sub L inp true V :: post)) 0 := by
    rw [ep] at good'
    simpa [List.append_assoc] using good'
  have hpref : (p ++ KBlk.call S CL w :: mid).flatMap KBlk.log ++ L ++ V = before ++ V := by
    dsimp [before]; rw [ep]
  have hread' : ((p ++ KBlk.call S CL w :: mid).flatMap KBlk.log ++ L ++ V)[i]? = some (a,u) := by
    rw [hpref, List.getElem?_append_left hi]; exact hread
  have cl := prefix_call_simulator_class tape D H p mid post S CL w L V inp true goodcall i a u
    (by omega) (by omega) hread'
  rw [hpref] at cl
  obtain ⟨_, hleaf, hchal, hnode⟩ := decodable_class (before ++ V) inert a T hT hdec
  rcases cl with hl | hn | hc | ⟨k0, hk0, ch0⟩
  · exact absurd hl hleaf
  · exact absurd hn hnode
  · exact absurd hc hchal
  have hv := good_sub_splitK tape D H pre post L inp true V 0 good'
  have hv1 : V = (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).1 := congrArg Prod.fst hv
  have ha : (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).2 = true := (congrArg Prod.snd hv).symm
  obtain ⟨root, tail, h0, hV, _, _, _, hP⟩ :=
    accepted_verifier_chained D inp.stored H inp.statement inp.proof ha before
  refine ⟨root, h0, ?_⟩
  have hjlt := (List.getElem?_eq_some_iff.mp hj).1
  have hrow : (before ++ V)[before.length + j]? = some (a,u') := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hv1, hV,
      List.getElem?_append_left hjlt]
    exact hj
  have hf := hP j a u' hjlt (by simpa [hv1] using hrow)
  obtain ⟨k1, hk1, ch1⟩ : ∃ k1, k1 ≤ 88 ∧ Round77.ChainAt inp.statement
      (before ++ V) root (PL D inp.stored H inp.statement inp.proof) k1 (before.length+j) u' := by
    rcases hf with ⟨k1, hk1, ch⟩ | ⟨s, k', j', hs, _, _, _⟩
    · exact ⟨k1, hk1, by simpa [hv1] using ch⟩
    · exact absurd ⟨s, hs⟩ hchal
  have full : (run H (genNK tape C D)).1 = (before ++ V) ++ post.flatMap KBlk.log := by
    rw [lg, eq]; simp [before, List.flatMap_append, KBlk.log, List.append_assoc]
  have cons : ∀ q ∈ before ++ V, q.2 = H q.1 := by
    intro q hq
    apply run_log_consistent H (genNK tape C D) q
    rw [full]; exact List.mem_append_left _ hq
  have hi' : (before ++ V)[i]? = some (a,u) := by rw [List.getElem?_append_left hi]; exact hread
  have same : u = u' := (cons (a,u) (List.mem_of_getElem? hi')).trans
    (cons (a,u') (List.mem_of_getElem? hrow)).symm
  rcases chain_binding_cross88 iv Q H (before ++ V, ()) cons budget Round155.fixedPublic inp.statement
    _ root Round87.payload (PL D inp.stored H inp.statement inp.proof) k0 k1 i (before.length+j) u u'
    ch0 ch1 same with ⟨_, _, roots, _⟩ | coll | dp
  · left
    have pc := prefix_call_visit tape D H p mid post S CL w L V inp true goodcall
    have hw : w ∈ (run H (genNK tape C D)).2.2.2 := by
      rw [vs, eq, ep]; simp [List.flatMap_append, KBlk.vis]
    have drawn := genNK_visit_root_drawn tape C D H w hw pc.2.1 (by simpa [pc.2.2.1] using pc.2.2.2.1)
    refine ⟨w, ?_, ?_⟩
    · rw [ep]; exact pc.1
    · simpa [pc.2.2.1, roots] using drawn
  · exact Or.inr (Or.inl coll)
  · exact Or.inr (Or.inr dp)


#print axioms prefix_honest_forged_binding_good
end AspisRR.Round244
end
