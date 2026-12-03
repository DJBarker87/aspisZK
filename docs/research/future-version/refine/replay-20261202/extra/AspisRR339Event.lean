import AspisRR339Cong

/-! Round 339 (L1), part 4: on a tape with distinct seeds, a `PrestartLeafRead` of the
actual block list under the pre-sampled oracle puts the leaf address `LA (salt)` of some
call `m`, at some salt position, into the log strictly before call `m`'s sampler. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round339
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round324 AspisRR.Round331 AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem prestart_reduce (node : NodeAddress) {n k : Nat} (τ : Fin n → Round196.Coord)
    (hg : Round196.GoodTape n (Round196.tapeOf τ)) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (ev : Round338.PrestartLeafRead node 262144
      (blocksAt (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
        Round155.tape Round155.tape D d (Round196.Ktau H τ) C 0 Round168.Fixed.initial)) :
    ∃ (m : Fin n) (pos : Fin Round196.KK),
      Round196.LA ((τ m).2 pos) ∈
        (preLog (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
          Round155.tape Round155.tape D d (Round196.Ktau H τ) m.val C 0
          Round168.Fixed.initial).map Prod.fst := by
  obtain ⟨a, before, after, S, CL, v, position, event, t, l, i, answer, split, ha, owning,
    hpos, hi, hlog⟩ := ev
  obtain ⟨fb, pole, com, ori, atEvent, _, _⟩ := owning
  have cnt := vis_count (Round196.sampleN (Round196.tapeOf τ)) (callCodeN node (Round196.tapeOf τ))
    Round155.tape Round155.tape D d (Round196.Ktau H τ) C 0 Round168.Fixed.initial
  rw [split] at cnt
  simp only [List.flatMap_append, List.flatMap_cons, KBlk.vis, List.length_append,
    List.length_singleton] at cnt
  have alt : a < n := by omega
  obtain ⟨hpre, h1, hr1, hv1, hv2, hv3⟩ := pre_decomp (Round196.sampleN (Round196.tapeOf τ))
    (callCodeN node (Round196.tapeOf τ)) Round155.tape Round155.tape D d (Round196.Ktau H τ)
    a C 0 Round168.Fixed.initial rfl (Nat.zero_le _) before after S CL v split (by omega)
  rw [hv3] at atEvent
  have addr := call_commit_address node (Round196.tapeOf τ) _ _ v.history (Round196.Ktau H τ)
    event t l fb pole com ori atEvent
  have hrep : v.history.replies.length = a := by rw [hv1]; exact hr1
  have hh : v.history = Round336.invocationHistory (Round196.tapeOf τ) (Round196.Ktau H τ) a h1 := by
    rw [hv1]; rfl
  have salt := Round336.salt_drawn_at_invocation (Round196.tapeOf τ) (Round196.Ktau H τ) a h1 position
  rw [← hh, ← hpos] at salt
  rw [hrep, salt] at addr
  have kt := Round196.Ktau_at H τ hg ⟨a, alt⟩ position
  rw [hpos] at addr
  have memLog : (l.address, answer) ∈ before.flatMap KBlk.log := by
    rw [split] at hlog
    simp only [List.flatMap_append] at hlog
    have hi' : i < (before.flatMap KBlk.log).length := hi
    rw [List.getElem?_append_left hi'] at hlog
    exact List.mem_of_getElem? hlog
  refine ⟨⟨a, alt⟩, position, ?_⟩
  rw [hpre, ← kt, ← addr]
  exact List.mem_map_of_mem (f := Prod.fst) memLog

#print axioms prestart_reduce
end AspisRR.Round339
end
