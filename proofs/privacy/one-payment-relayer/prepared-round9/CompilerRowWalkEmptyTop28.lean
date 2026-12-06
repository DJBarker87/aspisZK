import CompilerRowWalkEmpty28
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The one source-refinement identification the empty walk needs: the roots the compile computes by hashing
(`pair_empty_roots`) are the terminal's literal table at every level used by the walk. -/
def PairEmptyRootsLiteral28 : Prop :=
  ∀ empty, pair_trace.pair_empty_roots = ok empty → ∀ j, j < 20 → empty[j]! = I3.publicEmptyTable[j]!

/-- `walkEmpty` of the digest cells, from a successful compile and the named table identification. -/
theorem walk_empty28 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (lit : PairEmptyRootsLiteral28)
    input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (sp : I3.DigestPublic) (htr : sp.transition = c.public_statement) :
    ∀ m, m < 20 → I3.digestEmptyChoice sp.transition.live_snapshot m →
      I3.BankDigest27 c ((34 + m) * 16) 8 (I3.publicEmptyTable[m]!) true := by
  obtain ⟨records, hr, _, _, _, _, _, hsnap⟩ := compile_digests27 input out rec chg pub anchor snapshot c h
  obtain ⟨stored, hstored, hs⟩ := compile_storage input out rec chg pub anchor snapshot c h
  have same : stored = records := Result.ok_injective (hstored.symm.trans (by simpa using hr))
  subst same
  obtain ⟨hN, _, empty, hemp, hE⟩ := records_new_walk28 _ _ _ _ _ _ _ hr
  have hs' := hs
  obtain ⟨_, _, _, ⟨pt, _, _, _, _, hpt, _⟩, _⟩ := hs'
  intro m hm he
  rw [htr, hsnap] at he
  exact walk_empty_cell28 std platform c stored.w stored.p pt hs hpt snapshot hN
    (fun j hj => (hE j hj).trans (lit empty hemp j hj)) m hm he

#print axioms walk_empty28
end I2
