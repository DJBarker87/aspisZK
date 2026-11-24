import AspisRR235CallClass

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round236
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round228 AspisRR.Round229 AspisRR.Round230 AspisRR.Round231 AspisRR.Round235
attribute [local instance] Classical.propDecidable

/-- A chronological chain ending in a prefix is already a chain in that prefix. -/
theorem chain_take_prefix (x : Public) (pre post : List (Bytes × State))
    (root : State) (payload : Nat → Bytes) (n i : Nat) (s : State)
    (h : Round77.ChainAt x (pre ++ post) root payload n i s) (hi : i < pre.length) :
    Round77.ChainAt x pre root payload n i s := by
  induction h with
  | start j s read =>
    exact .start j s (by simpa [List.getElem?_append_left hi] using read)
  | step n j k s t prior earlier bound read ih =>
    exact .step n j k s t (ih (by omega)) earlier bound
      (by simpa [List.getElem?_append_left hi] using read)
  | resume32 n j k s t prior selected earlier read ih =>
    exact .resume32 n j k s t (ih (by omega)) selected earlier
      (by simpa [List.getElem?_append_left hi] using read)

/-- A simulator entry before a selected verifier pass lies in an earlier call block. -/
theorem simulator_before_selected (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (i : Nat)
    (hi : i < (pre.flatMap KBlk.log ++ L).length)
    (ho : ((pre ++ [KBlk.sub L inp ok V]).flatMap KBlk.orig)[i]? =
      some VisitTrace.Origin.simulator) :
    ∃ (before between : List KBlk) (S CL : List (Bytes × State)) (w : Invocation SRun),
      pre = before ++ KBlk.call S CL w :: between ∧
      plenK before ≤ i ∧ i < plenK before + (S.length + CL.length) ∧
      S.length ≤ i - plenK before := by
  have lt : i < ((pre ++ [KBlk.sub L inp ok V]).flatMap KBlk.log).length := by
    simp [List.flatMap_append, KBlk.log] at *; omega
  rcases index_blockK (pre ++ [KBlk.sub L inp ok V]) i lt with ⟨before, b, after, eq, h1, h2, hb⟩
  have hs : i < plenK pre := by
    by_contra hn
    have ge : (pre.flatMap KBlk.orig).length ≤ i := by rw [flat_orig_lengthK]; exact Nat.le_of_not_gt hn
    have ho' := ho
    rw [List.flatMap_append, List.getElem?_append_right ge] at ho'
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, KBlk.orig,
      List.length_replicate, List.getElem?_append_left] at ho'
    have ilt : i - (pre.flatMap KBlk.orig).length < L.length := by
      rw [flat_orig_lengthK]; simp [plenK] at *; omega
    rw [List.getElem?_append_left (by simpa using ilt), List.getElem?_replicate, if_pos ilt] at ho'
    cases ho'
  have hop : (pre.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.simulator := by
    rw [List.flatMap_append, List.getElem?_append_left] at ho
    · exact ho
    · rw [flat_orig_lengthK]; exact hs
  rcases entry_owner_blocksK pre i hs with ⟨a, b, c, e, h⟩ |
      ⟨a, b, c, d, e, f, g, h1, h2, h⟩ |
      ⟨a, b, c, d, e, f, g, h1, h⟩ |
      ⟨before, S, CL, w, between, e, h1, h2, hsamp, hsim⟩
  · rw [hop] at h; cases h
  · rw [hop] at h; cases h
  · rw [hop] at h; cases h
  · refine ⟨before, between, S, CL, w, e, h1, h2, ?_⟩
    by_contra hn
    have h := hsamp (by omega)
    rw [hop] at h; cases h

/-- A verifier entry before a selected pass belongs to an earlier verifier pass. -/
theorem verifier_before_selected (pre : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (post : List KBlk)
    (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (good : GoodK tape D H (pre ++ KBlk.sub L inp ok V :: post) 0) (i : Nat)
    (hi : i < (pre.flatMap KBlk.log ++ L).length)
    (ho : ((pre ++ [KBlk.sub L inp ok V]).flatMap KBlk.orig)[i]? =
      some VisitTrace.Origin.verifier) :
    ∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
      pre = before ++ KBlk.sub L' inp' ok' V' :: between ∧
      plenK before + L'.length ≤ i ∧ i < plenK before + L'.length + V'.length ∧
      (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp') := by
  have lt : i < ((pre ++ [KBlk.sub L inp ok V]).flatMap KBlk.log).length := by
    simp [List.flatMap_append, KBlk.log] at *; omega
  rcases index_blockK (pre ++ [KBlk.sub L inp ok V]) i lt with ⟨before, b, after, eq, h1, h2, hb⟩
  have hs : i < plenK pre := by
    by_contra hn
    have ge : (pre.flatMap KBlk.orig).length ≤ i := by rw [flat_orig_lengthK]; exact Nat.le_of_not_gt hn
    have ho' := ho
    rw [List.flatMap_append, List.getElem?_append_right ge] at ho'
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, KBlk.orig,
      List.length_replicate, List.getElem?_append_left] at ho'
    have ilt : i - (pre.flatMap KBlk.orig).length < L.length := by
      rw [flat_orig_lengthK]; simp [plenK] at *; omega
    rw [List.getElem?_append_left (by simpa using ilt), List.getElem?_replicate, if_pos ilt] at ho'
    cases ho'
  have hop : (pre.flatMap KBlk.orig)[i]? = some VisitTrace.Origin.verifier := by
    rw [List.flatMap_append, List.getElem?_append_left] at ho
    · exact ho
    · rw [flat_orig_lengthK]; exact hs
  rcases entry_owner_blocksK pre i hs with ⟨a, b, c, e, h⟩ |
      ⟨before, L', inp', ok', V', between, e, h1, h2, h⟩ |
      ⟨a, b, c, d, e, f, g, h1, h⟩ |
      ⟨a, b, c, d, e, eqcall, h1, h2, hsamp, hsim⟩
  · rw [hop] at h; cases h
  · refine ⟨before, between, L', V', inp', ok', e, h1, h2, ?_⟩
    apply good_sub_splitK tape D H before (between ++ KBlk.sub L inp ok V :: post) L' inp' ok' V' 0
    rw [e] at good
    simpa [List.append_assoc] using good
  · rw [hop] at h; cases h
  · by_cases samp : i - plenK a < b.length
    · have h := hsamp samp
      rw [hop] at h; cases h
    · have h := hsim (by omega)
      rw [hop] at h; cases h

/-- Classify a call's simulator read on the log ending at a selected verifier pass. -/
theorem prefix_call_simulator_class (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (before between after : List KBlk)
    (S CL : List (Bytes × State)) (w : Invocation SRun)
    (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (good : GoodK tape D H (before ++ KBlk.call S CL w ::
      (between ++ KBlk.sub L inp ok V :: after)) 0)
    (i : Nat) (a : Bytes) (u : State)
    (hlo : plenK before + S.length ≤ i)
    (hhi : i < plenK before + S.length + CL.length)
    (hl : ((before ++ KBlk.call S CL w :: between).flatMap KBlk.log ++ L ++ V)[i]? = some (a,u)) :
    LeafShape a ∨ NodeAddr ((before ++ KBlk.call S CL w :: between).flatMap KBlk.log ++ L ++ V) a ∨
      ChalShape a ∨ ∃ k', k' ≤ 71 ∧ Round77.ChainAt Round155.fixedPublic
        ((before ++ KBlk.call S CL w :: between).flatMap KBlk.log ++ L ++ V)
        (Round163Core.indexedValue (saltsN tape w.history) (baseN (before.filter KBlk.isCall).length) H 18 0)
        Round87.payload k' i u := by
  obtain ⟨_, _, _, _, e1, _⟩ := good_splitK tape D H before
    (between ++ KBlk.sub L inp ok V :: after) S CL w 0 good
  simp only [Nat.zero_add] at e1
  have hw : ((before ++ KBlk.call S CL w :: between).flatMap KBlk.log ++ L ++ V) =
      ((before.flatMap KBlk.log ++ S) ++ CL) ++ (between.flatMap KBlk.log ++ L ++ V) := by
    simp [List.flatMap_append, List.flatMap_cons, KBlk.log, List.append_assoc]
  have hge : (before.flatMap KBlk.log ++ S).length ≤ i := by simp [plenK] at *; omega
  have hlim : i < (before.flatMap KBlk.log ++ S).length + CL.length := by simp [plenK] at *; omega
  rw [hw, List.getElem?_append_left (by simpa only [List.length_append] using hlim),
    List.getElem?_append_right hge, e1] at hl
  rcases joint_class (saltsN tape w.history) (baseN (before.filter KBlk.isCall).length) H
    Round155.fixedPublic (before.flatMap KBlk.log ++ S) (between.flatMap KBlk.log ++ L ++ V)
    (i - (before.flatMap KBlk.log ++ S).length) a u hl with h | h | h | ⟨k', hk, ch⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    rw [hw]
    exact h.mono (by intro x hx; rw [e1]; exact hx)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨k', hk, ?_⟩))
    have e : (before.flatMap KBlk.log ++ S).length + (i - (before.flatMap KBlk.log ++ S).length) = i := by omega
    rw [e] at ch
    rw [hw, e1]
    exact ch

/-- Binding of an earlier simulator read to a row of a selected accepted submission. -/
theorem prefix_honest_forged_binding {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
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
  obtain ⟨bs, lg, og, vs, _, _, _, good⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, og, ?_⟩
  intro pre post L V inp eq before i a u hi hread hor T hT hdec inert budget j u' hj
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

#print axioms verifier_before_selected
#print axioms prefix_honest_forged_binding
#print axioms prefix_call_simulator_class
#print axioms simulator_before_selected
#print axioms chain_take_prefix
end AspisRR.Round236
end
