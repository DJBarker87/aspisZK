import R2LMaterialCursorNativeStream

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps PVSim.Prelude
namespace PTOP.R2L.Material
open aspis_prover.state_only_entropy aspis_prover.state_only_hiding
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def cursorBlock (block : Array U8 32#usize) : State :=
  fun i => sourceByte block.val[i.val]!

theorem cursor_block_source (block : State) : cursorBlock (sourceState block)=block := by
  funext i
  have hi : i.val < (sourceState block).val.length := by
    simpa only [(sourceState block).property,show (32#usize).val=32 from rfl] using i.isLt
  unfold cursorBlock
  rw [getElem!_pos (sourceState block).val i.val hi]
  simp only [sourceState,Array.make_val,List.getElem_ofFn,sourceByte_ofNat]

def maskCursorView (self : SeedExpander Hash) : Cursor :=
  ⟨self.counter.val,cursorBlock self.block,self.word.val⟩

def sourceCursorView (self : Profile21SourceExpander Hash) : Cursor :=
  ⟨self.counter.val,cursorBlock self.block,self.word.val⟩

def scalarListView : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError →
    Option (List Nat)
  | .Err _ => none
  | .Ok words => some (words.map UScalar.val)

theorem scalar_list_view_matches
    (r : core.result.Result (List aspis_core.field.M31) StateOnlyMaskBuildError)
    (value : Option (List Nat)) (atValue : ScalarListAt r value) :
    scalarListView r = value := by
  cases value with
  | none => rw [show r = .Err .MaskSampleExhausted from atValue]; rfl
  | some ns =>
    obtain ⟨words,rfl,eq⟩ := atValue
    exact congrArg some eq

theorem mask_cursor_view_matches (hash : Hash) (seed : State) (self : SeedExpander Hash) (s : Cursor)
    (atCursor : MaskCursorAt hash seed self s) : maskCursorView self=s := by
  rcases atCursor with ⟨hh,hs,hc,hb,hw,hbound⟩
  unfold maskCursorView
  rw [hc,hb,hw,cursor_block_source]

theorem source_cursor_view_matches (hash : Hash) (seed : State) (self : Profile21SourceExpander Hash) (s : Cursor)
    (atCursor : SourceCursorAt hash seed self s) : sourceCursorView self=s := by
  rcases atCursor with ⟨hh,hs,hc,hb,hw,hbound⟩
  unfold sourceCursorView
  rw [hc,hb,hw,cursor_block_source]

/-- A concrete consumer of the continuation theorem: no result-equality premise. -/
theorem mask_stream_projection_program (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : SeedExpander Hash) (s : Cursor)
    (atCursor : MaskCursorAt oracle seed self s) :
    maskCursorStream n self (fun pair => .done (ok (scalarListView pair.1,maskCursorView pair.2))) =
      AspisV8R19.OracleProgramOps.bind (PVSim.Causal.streamCode false seed n s)
        (fun stream => .done (ok (stream.value,stream.cursor))) := by
  apply mask_stream_model platform oracle seed n self s atCursor _ (fun value t => .done (ok (value,t)))
  intro r st value t atSt atValue
  rw [scalar_list_view_matches r value atValue,mask_cursor_view_matches oracle seed st t atSt]

theorem source_stream_projection_program (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : Profile21SourceExpander Hash) (s : Cursor)
    (atCursor : SourceCursorAt oracle seed self s) :
    sourceCursorStream n self (fun pair => .done (ok (scalarListView pair.1,sourceCursorView pair.2))) =
      AspisV8R19.OracleProgramOps.bind (PVSim.Causal.streamCode true seed n s)
        (fun stream => .done (ok (stream.value,stream.cursor))) := by
  apply source_stream_model platform oracle seed n self s atCursor _ (fun value t => .done (ok (value,t)))
  intro r st value t atSt atValue
  rw [scalar_list_view_matches r value atValue,source_cursor_view_matches oracle seed st t atSt]

/-- Exact ordered occurrence list, including duplicate reads and rejected suffix.
The literal exhaustion error is established by ScalarListAt in the stream theorem. -/
theorem mask_stream_projection_trace (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : SeedExpander Hash) (s : Cursor)
    (atCursor : MaskCursorAt oracle seed self s) :
    eval oracle (maskCursorStream n self
      (fun pair => .done (ok (scalarListView pair.1,maskCursorView pair.2)))) =
      (reads oracle (stream oracle false seed n s).trace,
        ok ((stream oracle false seed n s).value,(stream oracle false seed n s).cursor)) := by
  rw [mask_stream_projection_program platform oracle seed n self s atCursor]
  simp only [eval_bind,PVSim.Causal.streamCode_eval,eval,List.append_nil]

theorem source_stream_projection_trace (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : Profile21SourceExpander Hash) (s : Cursor)
    (atCursor : SourceCursorAt oracle seed self s) :
    eval oracle (sourceCursorStream n self
      (fun pair => .done (ok (scalarListView pair.1,sourceCursorView pair.2)))) =
      (reads oracle (stream oracle true seed n s).trace,
        ok ((stream oracle true seed n s).value,(stream oracle true seed n s).cursor)) := by
  rw [source_stream_projection_program platform oracle seed n self s atCursor]
  simp only [eval_bind,PVSim.Causal.streamCode_eval,eval,List.append_nil]

/-- Actual sequenced emitted m31 calls produce the model stream values/cursor.
This does not identify the whole material chart with this flat sequencing. -/
theorem mask_stream_projection_result (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : SeedExpander Hash) (s : Cursor)
    (atCursor : MaskCursorAt oracle seed self s) :
    Aeneas.Std.bind (scalarStream (SeedExpander.m31 oracleDigest) n self)
      (fun pair => ok (scalarListView pair.1,maskCursorView pair.2)) =
        ok ((stream oracle false seed n s).value,(stream oracle false seed n s).cursor) := by
  have native := mask_stream_native_program oracle n self atCursor.1
    (fun pair => .done (ok (scalarListView pair.1,maskCursorView pair.2)))
  exact native.trans (congrArg Prod.snd
    (mask_stream_projection_trace platform oracle seed n self s atCursor))

theorem source_stream_projection_result (platform : I1.PlatformWord64)
    (oracle : Hash) (seed : State) (n : Nat) (self : Profile21SourceExpander Hash) (s : Cursor)
    (atCursor : SourceCursorAt oracle seed self s) :
    Aeneas.Std.bind (scalarStream (Profile21SourceExpander.m31 oracleDigest) n self)
      (fun pair => ok (scalarListView pair.1,sourceCursorView pair.2)) =
        ok ((stream oracle true seed n s).value,(stream oracle true seed n s).cursor) := by
  have native := source_stream_native_program oracle n self atCursor.1
    (fun pair => .done (ok (scalarListView pair.1,sourceCursorView pair.2)))
  exact native.trans (congrArg Prod.snd
    (source_stream_projection_trace platform oracle seed n self s atCursor))

#print axioms cursor_block_source
#print axioms scalar_list_view_matches
#print axioms mask_cursor_view_matches
#print axioms source_cursor_view_matches
#print axioms mask_stream_projection_program
#print axioms source_stream_projection_program
#print axioms mask_stream_projection_trace
#print axioms source_stream_projection_trace
#print axioms mask_stream_projection_result
#print axioms source_stream_projection_result
end PTOP.R2L.Material
end
