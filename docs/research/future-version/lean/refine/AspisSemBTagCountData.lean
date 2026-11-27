import AspisSemBTagCountChunk0
import AspisSemBTagCountChunk1
import AspisSemBTagCountChunk2
import AspisSemBTagCountChunk3
import AspisSemBTagCountChunk4
import AspisSemBTagCountChunk5
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
/-- Complete finite histogram, assembled from bounded checked descriptor chunks. -/
theorem semB_tag_count_totals (j : Fin 30) :
    semBTagCount 136 j.val=semBTagOffset ⟨j.val+1,by omega⟩-semBTagOffset ⟨j.val,by omega⟩ := by
  by_cases h0 : j.val<5
  · have result := semB_tag_count_chunk0 ⟨j.val-0,by omega⟩
    have e : j.val-0+0=j.val := by omega
    simpa only [e] using result
  by_cases h1 : j.val<10
  · have result := semB_tag_count_chunk1 ⟨j.val-5,by omega⟩
    have e : j.val-5+5=j.val := by omega
    simpa only [e] using result
  by_cases h2 : j.val<15
  · have result := semB_tag_count_chunk2 ⟨j.val-10,by omega⟩
    have e : j.val-10+10=j.val := by omega
    simpa only [e] using result
  by_cases h3 : j.val<20
  · have result := semB_tag_count_chunk3 ⟨j.val-15,by omega⟩
    have e : j.val-15+15=j.val := by omega
    simpa only [e] using result
  by_cases h4 : j.val<25
  · have result := semB_tag_count_chunk4 ⟨j.val-20,by omega⟩
    have e : j.val-20+20=j.val := by omega
    simpa only [e] using result
  have result := semB_tag_count_chunk5 ⟨j.val-25,by have := j.isLt; omega⟩
  have e : j.val-25+25=j.val := by omega
  simpa only [e] using result

theorem semB_tag_offset_upper (j : Fin 31) : semBTagOffset j≤272 := by
  fin_cases j <;> decide +kernel
#check semB_tag_count_totals
#print axioms semB_tag_count_totals
#check semB_tag_offset_upper
#print axioms semB_tag_offset_upper
end AspisRefine.Semantic
