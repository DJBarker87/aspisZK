import AspisRR223Node
import AspisRR223Bind
import AspisRR223Forged

/-! Round 223, item 2 (the consumer of the classification): an honest-origin read and a forged-row
read of the same decodable address bind the forged chain to the honest chain.

`honest_read_forged_binding` is stated for the round 196 `genN`.  Its premises are the
experiment's acceptance, the first-read budget (`FS.firstReads ... <= Q`, as in
`chain_last_binding88`), a decodable address `a` (some table whose cells lie in the log decodes
it), an honest-origin read of `a` (sampler or simulator origin) at index `i0`, a read of `a` in the
row part of the forged proof's verifier run, and `NodeInert` of the log (see
`AspisRR223Node.lean`).  No proposition constrains what the adversary submits or queries.

Conclusion: the forged proof's first root `root` (the message of its row 0) equals the root
`indexedValue (saltsN tape h) (baseN m) H 18 0` of an honest call `m < n`, or `Coll`, or
`DomainPrefixAnswer`.  What this does not say: that the honest root is a root `Reused` counts, and
that the forged `root` is a committed root of the stored bytes; neither link is proved here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round223
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222
attribute [local instance] Classical.propDecidable

theorem honest_read_forged_binding {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) {O : Type}
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (hv : v.1 = (run H (genN tape C D)).1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (ha : ((run H (genN tape C D)).2.1).2 = true)
    (inert : NodeInert v.1)
    (i0 : Nat) (a : Bytes) (u0 : State) (hi0 : v.1[i0]? = some (a, u0))
    (hhon : (run H (genN tape C D)).2.2.1[i0]? = some VisitTrace.Origin.sampler ∨
      (run H (genN tape C D)).2.2.1[i0]? = some VisitTrace.Origin.simulator)
    (T : Table Bytes State) (hT : ∀ b w, T b = some w → (b, w) ∈ v.1)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none)
    (j : Nat) (u1 : State)
    (hj : (eval H (AspisR33.rowsR33 (AspisR33.pr D) (run H (gameN tape C)).2.1.forgery.stored
      (run H (gameN tape C)).2.1.forgery.proof 40 0
      ⟨(run H (gameN tape C)).2.1.forgery.statement, []⟩)).1[j]? = some (a, u1)) :
    ∃ root : State,
      LiteralTranscript.erase (MS D (run H (gameN tape C)).2.1.forgery.stored H
        (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof 0) =
          .initial root ∧
      ((∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
          root = Round163Core.indexedValue (saltsN tape h) (baseN m) H 18 0) ∨
        BinCombinedMerkleCollision.Coll iv Q v ∨ AspisRR.Round220.DomainPrefixAnswer v.1) := by
  obtain ⟨root, T', hlog, h0, hpl, hrr⟩ := genN_forged_rows_chained_PL tape C D H ha
  refine ⟨root, h0, ?_⟩
  have cls := decodable_class v.1 inert a T hT hdec
  obtain ⟨hlive, hleaf, hchal, hnode⟩ := cls
  -- the forged read
  have hjlt := (List.getElem?_eq_some_iff.mp hj).1
  have hi1 : (run H (genN tape C D)).1[(run H (gameN tape C)).1.length + j]? = some (a, u1) := by
    rw [hlog, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hjlt]
    exact hj
  have hforged := hrr j a u1 hjlt hi1
  obtain ⟨k1, hk1, ch1⟩ : ∃ k1, k1 ≤ 88 ∧ Round77.ChainAt
      (run H (gameN tape C)).2.1.forgery.statement (run H (genN tape C D)).1 root
      (PL D (run H (gameN tape C)).2.1.forgery.stored H (run H (gameN tape C)).2.1.forgery.statement
        (run H (gameN tape C)).2.1.forgery.proof) k1
      ((run H (gameN tape C)).1.length + j) u1 := by
    rcases hforged with ⟨k1, hk1, ch⟩ | ⟨s, k, j', hs, _, _, _⟩
    · exact ⟨k1, hk1, ch⟩
    · exact absurd ⟨s, hs⟩ hchal
  -- the honest read
  have hl0 : (run H (genN tape C D)).1[i0]? = some (a, u0) := by rw [← hv]; exact hi0
  obtain ⟨bs, V, lg, og, cases⟩ := genN_entry_class tape C D H i0 a u0 hl0
  rcases cases with ⟨_, hver⟩ | hadv | ⟨hsamp, hlive'⟩ | ⟨hsim, m, h, hm, hh, shape⟩
  · rcases hhon with e | e <;> rw [hver] at e <;> cases e
  · rcases hhon with e | e <;> rw [hadv] at e <;> cases e
  · exact absurd hlive' (not_not.mpr hlive)
  · rcases shape with hl | hn | hc | ⟨k, hk, ch0⟩
    · exact absurd hl hleaf
    · exact absurd (by rw [hv]; exact hn) hnode
    · exact absurd hc hchal
    · have cons : ∀ q ∈ v.1, q.2 = H q.1 := by
        rw [hv]; exact run_log_consistent H _
      have ch0' : Round77.ChainAt Round155.fixedPublic v.1
          (Round163Core.indexedValue (saltsN tape h) (baseN m) H 18 0) Round87.payload k i0 u0 := by
        rw [hv]; exact ch0
      have ch1' : Round77.ChainAt (run H (gameN tape C)).2.1.forgery.statement v.1 root
          (PL D (run H (gameN tape C)).2.1.forgery.stored H
            (run H (gameN tape C)).2.1.forgery.statement
            (run H (gameN tape C)).2.1.forgery.proof) k1 ((run H (gameN tape C)).1.length + j) u1 := by
        rw [hv]; exact ch1
      have hi1' : v.1[(run H (gameN tape C)).1.length + j]? = some (a, u1) := by
        rw [hv]; exact hi1
      rcases chain_last_binding88 iv Q H v cons budget Round155.fixedPublic _ _ _ _ _ k k1 i0 _ u0 u1
        ch0' ch1' a hi0 hi1' with ⟨_, _, hc, _⟩ | hcoll | hdp
      · exact Or.inl ⟨m, h, hm, hh, hc.symm⟩
      · exact Or.inr (Or.inl hcoll)
      · exact Or.inr (Or.inr hdp)

#print axioms honest_read_forged_binding
end AspisRR.Round223
end
