import AspisRR223Honest
import AspisRR223First
import AspisRR218Adv
import AspisRR219Prover

/-! Round 223, item 3 (the core of `ProverFirstPaid` for the `N`-call prover).

`first_read_paid_or_bound`: let `a` be the first cell of row `n0 < 40` of the forged proof's chain
in the round 196 `genN`, read in the prover's trace, and decodable at a table whose cells lie in the
log.  Then the first read of `a` along the marked prover `prodNM tape C` is paid (adversary origin),
or the forged proof's first root equals the root of an honest call, or `Coll`, or
`DomainPrefixAnswer`.

Proof: if the first read is unpaid, `firstMark_mark_false` gives an honest-origin read of `a` (the
marks of the game's blocks are adversary, sampler or simulator); `firstCell_in_rows` gives a read of
`a` in the forged proof's rows; `honest_read_forged_binding` binds the two.

This is the statement-level core.  It is NOT `ProverFirstPaid` itself: `ProverFirstPaid` is stated
for `expE D (canon P)` (the canonical form of the forged proof) and with the freshness predicate
`Fresh` of `HitInPrefix40Adv`; the conclusion here has not been turned into `Reused` (an honest
root is a root that `Reused` counts, and the forged first root is the first committed root of the
stored bytes) and the premises (`hv`, `budget`, acceptance, `NodeInert`) have not been derived from
the premises of `ProverFirstPaid`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round223
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222
open AspisRR.Round218 (prodNM isAdv mbind erase_mbind)
open AspisRR.Round219 (firstMark firstMark_mbind)
attribute [local instance] Classical.propDecidable

theorem orig_not_verifier (b : Blk) : ∀ o ∈ b.orig, o = VisitTrace.Origin.adversary ∨
    o = VisitTrace.Origin.sampler ∨ o = VisitTrace.Origin.simulator := by
  intro o ho
  cases b with
  | adv L =>
    simp only [Blk.orig, List.mem_replicate] at ho
    exact Or.inl ho.2
  | call S CL v =>
    simp only [Blk.orig, List.mem_append, List.mem_replicate] at ho
    rcases ho with ho | ho
    · exact Or.inr (Or.inl ho.2)
    · exact Or.inr (Or.inr ho.2)

theorem first_read_paid_or_bound {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) {O : Type}
    (iv : State) (Q : Nat) (v : View Bytes State O)
    (hv : v.1 = (run H (genN tape C D)).1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (ha : ((run H (genN tape C D)).2.1).2 = true)
    (inert : NodeInert v.1)
    (n0 : Nat) (hn0 : n0 < 40) (a : Bytes)
    (hfirst : firstCell (AspisR33.chainR33 (AspisR33.pr D)
      (run H (gameN tape C)).2.1.forgery.stored H
      (run H (gameN tape C)).2.1.forgery.statement
      (run H (gameN tape C)).2.1.forgery.proof n0) = some a)
    (hin : a ∈ (run H (gameN tape C)).1.map Prod.fst)
    (T : Table Bytes State) (hT : ∀ b w, T b = some w → (b, w) ∈ v.1)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) :
    firstMark H a (prodNM tape C) = true ∨
      ∃ root : State,
        LiteralTranscript.erase (MS D (run H (gameN tape C)).2.1.forgery.stored H
          (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof 0) =
            .initial root ∧
        ((∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
            root = Round163Core.indexedValue (saltsN tape h) (baseN m) H 18 0) ∨
          BinCombinedMerkleCollision.Coll iv Q v ∨ AspisRR.Round220.DomainPrefixAnswer v.1) := by
  by_cases hfm : firstMark H a (prodNM tape C) = true
  · exact Or.inl hfm
  right
  have hfm' : firstMark H a (mark isAdv (gameN tape C)) = false := by
    have e := firstMark_mbind H a (fun o : Outcome => (MarkedMass.Marked.done o.forgery :
      MarkedMass.Marked Bytes State Input)) (mark isAdv (gameN tape C))
    have hmem : a ∈ (eval H (MarkedMass.erase (mark isAdv (gameN tape C)))).1.map Prod.fst := by
      rw [erase_mark, ← run_projection]
      exact hin
    rw [if_pos hmem] at e
    have e' : firstMark H a (prodNM tape C) = firstMark H a (mark isAdv (gameN tape C)) := e
    rw [e'] at hfm
    simpa using hfm
  obtain ⟨i0, u0, o, hlog0, hor0, hno⟩ := firstMark_mark_false H isAdv a (gameN tape C) hin hfm'
  have hno' : o ≠ VisitTrace.Origin.adversary := by
    intro e; subst e; simp [isAdv] at hno
  -- the origin is an honest one
  obtain ⟨bs, hbl, hbo, _, _, _⟩ := game_blocks tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  have hog : (run H (gameN tape C)).2.2.1 = bs.flatMap Blk.orig := hbo
  have hmo : o ∈ bs.flatMap Blk.orig := by
    rw [← hog]; exact List.mem_of_getElem? hor0
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hmo
  have hhon' : o = VisitTrace.Origin.sampler ∨ o = VisitTrace.Origin.simulator := by
    rcases orig_not_verifier b o hb with e | e | e
    · exact absurd e hno'
    · exact Or.inl e
    · exact Or.inr e
  -- transfer to the log of genN
  have hfull := run_experiment_full D H (gameN tape C)
  have hlt : i0 < (run H (gameN tape C)).1.length := (List.getElem?_eq_some_iff.mp hlog0).1
  have hlt' : i0 < (run H (gameN tape C)).2.2.1.length := (List.getElem?_eq_some_iff.mp hor0).1
  have hi0 : v.1[i0]? = some (a, u0) := by
    rw [hv, genN_eq, hfull.1, List.getElem?_append_left hlt]; exact hlog0
  have hhon : (run H (genN tape C D)).2.2.1[i0]? = some VisitTrace.Origin.sampler ∨
      (run H (genN tape C D)).2.2.1[i0]? = some VisitTrace.Origin.simulator := by
    rw [genN_eq, hfull.2.1, List.getElem?_append_left hlt', hor0]
    rcases hhon' with e | e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e])
  obtain ⟨j, u1, hj⟩ := firstCell_in_rows D (run H (gameN tape C)).2.1.forgery.stored H
    (run H (gameN tape C)).2.1.forgery.statement (run H (gameN tape C)).2.1.forgery.proof
    n0 hn0 a hfirst
  exact honest_read_forged_binding tape C D H iv Q v hv budget ha inert i0 a u0 hi0 hhon T hT hdec
    j u1 hj

#print axioms orig_not_verifier
#print axioms first_read_paid_or_bound
end AspisRR.Round223
end
