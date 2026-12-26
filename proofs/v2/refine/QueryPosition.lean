import PrepQuery
import MergedOpenings
import FieldRead
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict
open V2.Sound.RO.Exchange.Strict.Sequential V2.Sound.RO.Exchange.Strict.Run

theorem final_frame (b data : Slice U8) (valid : wireChecks (bytes b.val))
    (read : sectionAt b 10392#usize 12952#usize = Result.ok data) :
    data.val.length = 2560 ∧
      ∀ claims, frameBytes (bytes b.val) claims 34 = some (frame 34#u8 data) := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨s,e,card,eq⟩ := region b 10392#usize 12952#usize 2560 (by simp) (by simp; omega)
  have es : s = data := by rw [← Result.ok.injEq,← e]; exact read
  subst s
  refine ⟨card,fun claims => ordinary_frame _ claims 34#u8 data 2560 (by decide) rfl (by simpa [Sequential.pieces] using eq.symm) ?_ (by decide)⟩
  refine ⟨by rw [bytes_length,card],?_⟩
  intro i hi
  have limb := valid.2.2.2 (60+i) (by omega)
  rw [slice_word _ _ _ _ (by omega)] at limb
  rw [eq,slice_word _ _ _ _ (by omega),UScalar.ofNatCore_val_eq,
    show 10392+4*i = 10152+4*(60+i) by omega]
  exact limb

theorem array_lines (u : Keys) (good : Good u 21#usize) :
    ∃ lines : Fin 21 → Line₁, ∀ j, (at21 u j).val = (line (lines j)).val := by
  have small (j : Fin 21) : (at21 u j).val < 2^21 := by
    have lt : j.val < u.val.length := by rw [u.property]; exact j.isLt
    apply good.2.2
    rw [seen,List.take_of_length_le (by rw [u.property]),at21,
      List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_mem _
  exact ⟨fun j => line.symm ⟨(at21 u j).val,small j⟩,fun j => by rw [Equiv.apply_symm_apply]⟩

theorem logged_step (H : Bytes → Block) (x claims : Bytes) (st : State)
    (data : Slice U8) (fr : frameBytes x claims 34 = some (frame 34#u8 data))
    (stops : Stops) (keys pre post : List Bytes)
    (order : keys = pre ++ (absorbKey st 34#u8 data ::
      queryCalls H (stops.scan.val+1) (H (absorbKey st 34#u8 data))) ++ post)
    (script : Script keys.reverse.length)
    (pos : (script .queries 0).pos.val = pre.length) :
    step (history H keys) script x claims stops (value st.state) 34 =
      some (value (afterBlocks H (stops.scan.val+1) (H (absorbKey st 34#u8 data)))) := by
  let key := absorbKey st 34#u8 data
  let calls := queryCalls H (stops.scan.val+1) (H key)
  have rev : keys.reverse = (post.reverse ++ calls.reverse) ++ key :: pre.reverse := by
    rw [order,List.reverse_append,List.reverse_append,List.reverse_cons]
    simp only [List.append_assoc,List.singleton_append,calls,key]
  have i := slot_input H _ key _ _ rev (script .queries 0).pos (by rw [pos,List.length_reverse])
  have first := lookup_event H keys.reverse key (by rw [rev]; simp)
  have next := scan_calls H (stops.scan.val+1) (H key) keys.reverse
    (fun k hk => by rw [rev]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hk)))
  unfold key absorbKey at i first next
  simpa [-List.map_reverse,history,Sequential.step,fr,show stageOf 34 = (.queries,0) by rfl,i,first,squeezeRow,absorbKey] using next

#print axioms final_frame
#print axioms array_lines
#print axioms logged_step
end
end V2.Refine
