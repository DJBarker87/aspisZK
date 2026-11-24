import AspisRRSalt104Names
import AspisRRSalt96Presampling

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt105
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt17 AspisRR.RoundSalt46 AspisRR.RoundSalt74

/-- The saved salt is the installed value at its same bounded derivation coordinate. -/
theorem saved_presampled_coordinate {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (seeds : Fin (8 * n) → NZ)
    (distinct : Function.Injective seeds)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) H))
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Fin n) (j : Fin 24) (i : Fin 262144),
      l.instanceId = ⟨8 * m.val + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ ∧
      l.position = i.val ∧ m.val = v.history.replies.length ∧
      l.salt = values (Fintype.equivFin (DerivIndex n) (m,(j,i))) := by
  let K := complete (Round102.install (derivAddress D seeds) values emptyTable) H
  obtain ⟨m,j,i,hm,hid,hpos,hrep,hsalt,_,_⟩ :=
    RoundSalt104.saved_sampler_coordinate D (tapeOf seeds) C dec K v hv t l saved
  let x : DerivIndex n := (⟨m,hm⟩,(j,i))
  have addr : derivAddress D seeds (Fintype.equivFin (DerivIndex n) x) =
      derivA D (tapeOf seeds) m (j,i) := by
    simp only [derivAddress, Equiv.symm_apply_apply, RoundSalt15.derivAll, x]
  have installed := (RoundSalt96.installed_event_presampling D C dec seeds distinct
    (fun _ => True)).2 values H (Fintype.equivFin (DerivIndex n) x)
  rw [addr] at installed
  exact ⟨⟨m,hm⟩,j,i,hid,hpos,hrep,hsalt.trans installed⟩

#print axioms saved_presampled_coordinate
end AspisRR.RoundSalt105
end
