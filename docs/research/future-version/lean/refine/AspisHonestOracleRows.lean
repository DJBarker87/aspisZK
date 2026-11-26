import AspisHonestOracle
import R1SelectedTranscriptParams

/-! Actual ordinary sampler answers at any reached prefix, and the actual
row-31 eight-state chain of the same total oracle. No run equation is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOracleRows
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open FS FS2 FS2.Duplex AspisR1 HonestOracle
attribute [local instance] Classical.propDecidable

variable {M Cv : Type} {L : Nat}

def bounded (blocks : Fin 8 → State) : Addr L → State := fun a => oracle blocks a.toBytes

theorem label_value (i : Nat) (hi : i < 40) :
    (SelectedTranscriptParams.label i).val = 160+i := by
  unfold SelectedTranscriptParams.label
  exact Nat.mod_eq_of_lt (by omega)

theorem ordinary_absorbed (i : Nat) (hi : i < 40) (hq : i ≠ 31) :
    absorbed (SelectedTranscriptParams.label i) = code (SelectedTranscriptParams.label i) := by
  have hv := label_value i hi
  have hn : SelectedTranscriptParams.label i ≠ 191 := by
    intro h; have := congrArg Fin.val h; change (SelectedTranscriptParams.label i).val = 191 at this; omega
  simp only [absorbed, if_neg hn]

theorem ordinary_squeeze_distinct (i j : Nat) (hi : i < 40) (hj : j < 40)
    (iq : i ≠ 31) (jq : j ≠ 31) (hne : i ≠ j) :
    squeeze (bytes (absorbed (SelectedTranscriptParams.label i))) ≠
      squeeze (bytes (absorbed (SelectedTranscriptParams.label j))) := by
  rw [ordinary_absorbed i hi iq, ordinary_absorbed j hj jq]
  intro h
  have hb := code_injective (AspisV8R19.UniformStateFirstHit.bytes_injective (squeeze_injective h))
  have hv := congrArg Fin.val hb
  rw [label_value i hi, label_value j hj] at hv
  omega

theorem ordinary_row (blocks : Fin 8 → State) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D])
      i P (.payload m)).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ i 0), 0) := by
  rw [UnifiedSampler.row_ordinary _ _ i h0 h26 h31, DuplexSamplers.plain_eval]
  have ha : bounded blocks (UnifiedSampler.absorb SelectedTranscriptParams.params i P m) =
      absorbed (SelectedTranscriptParams.label i) := by
    simp only [bounded, UnifiedSampler.absorb, absorbA, Addr.toBytes_ofBytes]
    exact absorb_answer blocks _ _ _ (by
      intro h; have hv := congrArg Fin.val h
      change (SelectedTranscriptParams.label i).val = 255 at hv
      rw [label_value i hi] at hv
      norm_num at hv
      omega)
  simp only [ha, ordinary_absorbed i (by omega) h31]
  have hs : bounded blocks (squeezeA SelectedTranscriptParams.params
      (code (SelectedTranscriptParams.label i))) = 0 := by
    simp only [bounded, squeezeA, Addr.toBytes_ofBytes, squeeze]
    exact ordinary_pair blocks _ (by rw [label_value i (by omega)]; omega) 1
  have hx : bounded blocks (advanceA SelectedTranscriptParams.params
      (code (SelectedTranscriptParams.label i))) = 0 := by
    simp only [bounded, advanceA, Addr.toBytes_ofBytes, advance]
    exact ordinary_pair blocks _ (by rw [label_value i (by omega)]; omega) 2
  rw [hs,hx]
  rfl

theorem query_path (p : Params M Cv L) (blocks : Fin 8 → State) (j : Nat) (hj : j ≤ 8) :
    QuerySampler.state p (bounded blocks) (code 240) j = code ⟨240+j, by omega⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [QuerySampler.state, ih (by omega)]
    simp only [bounded, advanceA, Addr.toBytes_ofBytes]
    have he : (⟨241+j,by omega⟩ : Fin 256) = ⟨240+(j+1),by omega⟩ := by
      apply Fin.ext
      change 241+j = 240+(j+1)
      omega
    rw [← he]
    exact query_advance blocks ⟨j,by omega⟩

theorem query_blocks (p : Params M Cv L) (blocks : Fin 8 → State) :
    QueryStateList.blocks p (bounded blocks)
      (QuerySampler.state p (bounded blocks) (code 240)) 8 = List.ofFn blocks := by
  unfold QueryStateList.blocks
  have hr : List.range 8 = List.ofFn (fun i : Fin 8 => i.val) := by
    symm
    exact List.ofFn_getElem (xs := List.range 8)
  rw [hr, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_def]
  rw [query_path p blocks j.val (by omega)]
  simp only [bounded, squeezeA, Addr.toBytes_ofBytes]
  exact query_squeeze blocks j

theorem row31_blocks (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    AcceptedQuery.rowBlocks SelectedTranscriptParams.params (bounded blocks) P m = List.ofFn blocks := by
  unfold AcceptedQuery.rowBlocks
  have ha : bounded blocks (UnifiedSampler.absorb SelectedTranscriptParams.params 31 P m) = code 240 := by
    simp only [bounded, UnifiedSampler.absorb, absorbA, Addr.toBytes_ofBytes]
    rw [absorb_answer _ _ _ _ (by decide)]
    rfl
  rw [ha]
  exact query_blocks _ blocks

#print axioms label_value
#print axioms ordinary_absorbed
#print axioms ordinary_squeeze_distinct
#print axioms ordinary_row
#print axioms query_path
#print axioms query_blocks
#print axioms row31_blocks
end AspisRefine.HonestOracleRows
