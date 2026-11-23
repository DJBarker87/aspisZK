import AspisRRSalt12Salt

/-! RR-SALT round 12: the residual of `R3_call_nodehit` is not zero for a fixed cache log.

`leafC_one`: if the cache log `vl` before the call contains a leaf address of the call's first tree
(family 0 of attempt 0, any leaf), then `LeafC` of the call's chain is at least `1`: the leaf-cache
indicator of the first stage is `1` whatever the tree cells. So no bound on the residual can hold
for every cache log at a fixed history `h`; any bound has to come from the law of the salts, which
fix the leaf addresses, against the cache log (the leaf-cache part of `TouchLab`), as the
corrected form in `AspisRRSalt12Salt.lean` states. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt12
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance Round176.HashTree Round178 Round179 Round180
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round197
open AspisRR.Round201 AspisRR.RoundSalt9 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt8
open AspisRR.Round205 AspisRR.Round206 AspisRR.RoundSalt11
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

theorem leafC_one (D : R3Data) (tape : RTape) (h : History) (m k : Nat)
    (vl : List (Bytes × State)) (p : Nat) (hp : p ∈ TT3.leaves)
    (hv : ∃ e ∈ vl, e.1 = addrC D tape h m ⟨0, 0, 0, []⟩ 0 p) :
    1 ≤ LeafC D.tag TT3 (midC D m) (addrC D tape h m) updC (k + 1) ⟨0, 0, 0, []⟩ vl := by
  simp only [LeafC]
  rw [midC_done D m _ (by decide)]
  have hl : LeafIn TT3 (addrC D tape h m ⟨0, 0, 0, []⟩ 0) ((vl ++ ([] : List (Bytes × State))).map Prod.fst) := by
    obtain ⟨e, he, ee⟩ := hv
    exact ⟨e.1, List.mem_map.mpr ⟨e, by simpa using he, rfl⟩, p, hp, ee⟩
  have hn := mean_nonneg' (fun s : PartialTree.Samples (addrC D tape h m ⟨0, 0, 0, []⟩ 0) emptyT TT3 =>
    LeafC D.tag TT3 (midC D m) (addrC D tape h m) updC k
      (updC ⟨0, 0, 0, []⟩ ([], 0) (logT D.tag (addrC D tape h m ⟨0, 0, 0, []⟩ 0) emptyT TT3 s,
        PartialTree.root (addrC D tape h m ⟨0, 0, 0, []⟩ 0) emptyT TT3 s))
      (vl ++ [] ++ logT D.tag (addrC D tape h m ⟨0, 0, 0, []⟩ 0) emptyT TT3 s))
    (fun s => LeafC_nonneg _ _ _ _ _ _ _ _)
  show 1 ≤ (if LeafIn TT3 (addrC D tape h m ⟨0, 0, 0, []⟩ 0) ((vl ++ ([] : List (Bytes × State))).map Prod.fst)
      then (1 : ℚ) else 0) + _
  rw [if_pos hl]
  linarith

#print axioms leafC_one
end AspisRR.RoundSalt12
end
