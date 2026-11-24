import AspisRR240First
import AspisRR228Score

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round241
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round236
attribute [local instance] Classical.propDecidable

/-- A verifier-origin first read before the selected pass belongs to an earlier pass;
    the selected block has no first-read charge for that address. -/
theorem verifier_first_read_charged (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (ok : Bool) (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (good : GoodK tape D H (pre ++ KBlk.sub L inp ok V :: post) 0)
    (i : Nat) (a : Bytes) (u : State)
    (hi : i < (pre.flatMap KBlk.log ++ L).length)
    (read : (pre.flatMap KBlk.log ++ L)[i]? = some (a,u))
    (origin : ((pre ++ [KBlk.sub L inp ok V]).flatMap KBlk.orig)[i]? =
      some VisitTrace.Origin.verifier) :
    ∃ (before between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
      pre = before ++ KBlk.sub L' inp' ok' V' :: between ∧
      plenK before + L'.length ≤ i ∧ i < plenK before + L'.length + V'.length ∧
      (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp') ∧
      a ∈ (pre.flatMap KBlk.log).map Prod.fst ∧
      Round227.fcount entAddr a
        (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
        (blockSeg (KBlk.sub L inp ok V)) = 0 := by
  obtain ⟨p, mid, L', V', inp', ok', eq, lo, up, ev⟩ :=
    verifier_before_selected pre L V inp ok post tape D H good i hi origin
  have hp : i < (pre.flatMap KBlk.log).length := by
    rw [eq]; simp [plenK, List.flatMap_append, KBlk.log] at up ⊢; omega
  have hr : (pre.flatMap KBlk.log)[i]? = some (a,u) := by
    rw [List.getElem?_append_left hp] at read; exact read
  have mem : a ∈ (pre.flatMap KBlk.log).map Prod.fst := by
    exact List.mem_map.mpr ⟨(a,u), List.mem_of_getElem? hr, rfl⟩
  refine ⟨p, mid, L', V', inp', ok', eq, lo, up, ev, mem, ?_⟩
  apply later_block_not_charged
  have hmap : ((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).map entAddr =
      (pre.flatMap KBlk.log).map Prod.fst := by
    have e : ∀ l : List Ent, l.map entAddr = (l.map Prod.fst).map Prod.fst := by
      intro l; simp [entAddr]
    rw [e, List.map_fst_zip (by rw [flat_orig_lengthK])]
  rw [hmap]; exact mem

#print axioms verifier_first_read_charged
end AspisRR.Round241
end
