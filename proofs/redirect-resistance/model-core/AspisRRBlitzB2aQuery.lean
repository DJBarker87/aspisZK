import AspisRRRealReuseKS
import R1QuerySamplerBridge

/-! All eight Q22 squeezes have a real read producing their input state.
No decoding, query-position arithmetic, or concrete verifier is unfolded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2a
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1

theorem mapped_eval {C : Type} {L : Nat} (H : Bytes → State)
    (s : Sampler (Addr L) State C) :
    eval H (ProgramSamplerMap.map Addr.toBytes s).toProgram =
      mapView Addr.toBytes (eval (fun a => H a.toBytes) s.toProgram) := by
  unfold ProgramSamplerMap.map
  rw [ProgramSamplerMap.toProgram_fromProgram, eval_rename]
  rfl

/-- The predecessor is the absorb for block zero, and the preceding advance
for every later block. This does not assume collision-freedom or acceptance. -/
theorem query_squeeze_predecessor {M Cv C : Type} {L : Nat}
    (p : Params M Cv L) (H : Addr L → State) (a : Addr L)
    (out : AspisV8R19.Q22SamplerProgram.Result → C) (k : Nat) (hk : k < 8) :
    ∃ b, b ∈ (eval H (QuerySamplerBridge.sampler p a out).toProgram).1.map Prod.fst ∧
      H b = QuerySampler.state p H (H a) k := by
  cases k with
  | zero => exact ⟨a, QuerySamplerBridge.reads_absorb p H a out, rfl⟩
  | succ k =>
    exact ⟨advanceA p (QuerySampler.state p H (H a) k),
      (QuerySamplerBridge.reads_pairs p H a out k (by omega)).2, rfl⟩

/-- A raw-byte read receipt for the state used by any of the eight squeezes. -/
theorem query_squeeze_raw_predecessor {M Cv C : Type} {L : Nat}
    (p : Params M Cv L) (H : Bytes → State) (a : Addr L)
    (out : AspisV8R19.Q22SamplerProgram.Result → C) (k : Nat) (hk : k < 8) :
    ∃ b, (b, QuerySampler.state p (fun q => H q.toBytes) (H a.toBytes) k) ∈
      (eval H (ProgramSamplerMap.map Addr.toBytes
        (QuerySamplerBridge.sampler p a out)).toProgram).1 := by
  let Hb : Addr L → State := fun q => H q.toBytes
  obtain ⟨b, hb, hs⟩ := query_squeeze_predecessor p Hb a out k hk
  obtain ⟨av, hav, ha⟩ := List.mem_map.mp hb
  have he : av.2 = Hb b := by
    rw [← ha]
    exact FS.eval_consistent Hb _ av hav
  rw [mapped_eval]
  refine ⟨b.toBytes, List.mem_map.mpr ⟨av, hav, ?_⟩⟩
  exact Prod.ext (congrArg Addr.toBytes ha) (he.trans hs)

/-- A byte-address cover, not an event-inclusion assumption. The list must be
fixed before oracle resampling to use `targetHit_lazy`; a provider's seed list
can supply it, including all retry attempts if selection depends on H. -/
def ChallengePrefixCover (programmed : Bytes → Prop) (T : List State) : Prop :=
  ∀ s, programmed (AspisRR.Fixed.challengeInput s) → s ∈ T

theorem query_programmed_implies_target {M Cv C : Type} {L : Nat}
    (p : Params M Cv L) (H : Bytes → State) (a : Addr L)
    (out : AspisV8R19.Q22SamplerProgram.Result → C)
    (programmed : Bytes → Prop) (T : List State)
    (cover : ChallengePrefixCover programmed T) (k : Nat) (hk : k < 8)
    (hit : programmed (AspisRR.Fixed.challengeInput
      (QuerySampler.state p (fun q => H q.toBytes) (H a.toBytes) k))) :
    AspisRR.RealReuseKS.TargetHit T
      (eval H (ProgramSamplerMap.map Addr.toBytes
        (QuerySamplerBridge.sampler p a out)).toProgram) := by
  obtain ⟨b, hb⟩ := query_squeeze_raw_predecessor p H a out k hk
  exact ⟨_, hb, cover _ hit⟩

/-- Simultaneous exclusion for all eight reads, under a raw-oracle evaluation.
Transport to the programmed journal is a separate, explicitly open obligation. -/
theorem eight_squeezes_unprogrammed {M Cv C : Type} {L : Nat}
    (p : Params M Cv L) (H : Bytes → State) (a : Addr L)
    (out : AspisV8R19.Q22SamplerProgram.Result → C)
    (programmed : Bytes → Prop) (T : List State)
    (cover : ChallengePrefixCover programmed T)
    (clean : ¬ AspisRR.RealReuseKS.TargetHit T
      (eval H (ProgramSamplerMap.map Addr.toBytes
        (QuerySamplerBridge.sampler p a out)).toProgram)) :
    ∀ k, k < 8 → ¬ programmed (AspisRR.Fixed.challengeInput
      (QuerySampler.state p (fun q => H q.toBytes) (H a.toBytes) k)) :=
  fun k hk hit => clean (query_programmed_implies_target p H a out programmed T cover k hk hit)

end AspisRR.BlitzB2a
#check AspisRR.BlitzB2a.mapped_eval
#print axioms AspisRR.BlitzB2a.mapped_eval
#check AspisRR.BlitzB2a.query_squeeze_predecessor
#print axioms AspisRR.BlitzB2a.query_squeeze_predecessor
#check AspisRR.BlitzB2a.query_squeeze_raw_predecessor
#print axioms AspisRR.BlitzB2a.query_squeeze_raw_predecessor
#check AspisRR.BlitzB2a.query_programmed_implies_target
#print axioms AspisRR.BlitzB2a.query_programmed_implies_target
#check AspisRR.BlitzB2a.eight_squeezes_unprogrammed
#print axioms AspisRR.BlitzB2a.eight_squeezes_unprogrammed
