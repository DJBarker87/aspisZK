import AspisSemBCopyLinks
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_copy_terminal

def semBGroupKey (i : Fin 30) : Fin 4 × Fin 16 :=
  (![0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3] i,![0,1,2,4,6,10,11,12,14,2,6,10,11,12,14,0,1,2,4,5,6,7,9,10,12,13,6,7,9,12] i)

def semBPatternKey (i : Fin 43) : Fin 4 × Fin 14 × Fin 16 :=
  (![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3] i,![0,1,1,1,1,1,1,2,4,6,6,7,7,7,9,10,11,1,6,13,13,13,13,0,1,3,6,7,7,7,8,10,11,11,12,12,12,12,1,5,6,7,8] i,![11,2,6,10,11,12,14,12,12,1,12,0,2,4,6,0,10,11,12,2,6,10,14,0,12,12,6,0,2,4,7,0,9,10,1,5,9,13,12,12,7,9,6] i)

def semBPatternOut : Fin 43 → Fin 26 := ![0,1,1,1,1,1,1,2,3,4,4,5,5,5,6,7,8,9,10,11,11,11,11,12,13,14,15,16,16,16,17,18,19,19,20,20,20,20,21,22,23,24,25]

def semBEndpointGroup (i : Fin 136) (side : Bool) : Fin 30 :=
  if side then ![15,15,15,15,15,15,15,24,24,24,29,15,17,18,20,26,21,27,22,28,23,24,29,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,24,15,16,24,15,19,24,15,22,24,15,25,24,15,16,24,15,19,24,15,22,24,15,25,24,15,16,24,15,19,24,15,22,24,15,25,24,15,16,24,15,19,24,15,22,24,15,25,24,15,16,24,15,19,24,15,22,24,15,25,24,15,16,24,15,19,24,15,22,24,15,25,24,15] i else ![6,6,6,6,6,6,6,6,7,7,7,13,7,7,0,2,3,4,0,1,6,6,12,5,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,12,6,2,9,6,4,10,6,5,11,6,8,14,6,2,9,6,4,10,6,5,11,6,8,14,6,2,9,6,4,10,6,5,11,6,8,14,6,2,9,6,4,10,6,5,11,6,8,14,6,2,9,6,4,10,6,5,11,6,8,14,6,2,9,6,4,10,6,5,11,6,8,14] i

def semBEndpointPattern (i : Fin 136) (side : Bool) : Fin 43 :=
  if side then ![23,23,23,23,23,23,23,24,24,25,39,27,28,29,26,42,30,40,32,41,33,24,38,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,24,31,34,24,31,35,24,31,36,24,31,37,24,31,34,24,31,35,24,31,36,24,31,37,24,31,34,24,31,35,24,31,36,24,31,37,24,31,34,24,31,35,24,31,36,24,31,37,24,31,34,24,31,35,24,31,36,24,31,37,24,31,34,24,31,35,24,31,36,24,31,37,24,31] i else ![0,0,0,0,0,0,0,4,5,7,8,18,10,10,11,12,13,14,15,9,4,4,17,16,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,17,4,1,19,4,2,20,4,3,21,4,6,22,4,1,19,4,2,20,4,3,21,4,6,22,4,1,19,4,2,20,4,3,21,4,6,22,4,1,19,4,2,20,4,3,21,4,6,22,4,1,19,4,2,20,4,3,21,4,6,22,4,1,19,4,2,20,4,3,21,4,6,22] i

def semBNativeEndpoint (i : Fin 136) (side : Bool) : CompiledPoolV1PairForestEndpoint :=
  if side then (semBNativeLink i).consumer else (semBNativeLink i).producer

theorem semB_group_keys_unique (a b : Fin 30) (h : semBGroupKey a=semBGroupKey b) : a=b := by
  have hi : Function.Injective semBGroupKey := by decide +kernel
  exact hi h

theorem semB_pattern_keys_unique (a b : Fin 43) (h : semBPatternKey a=semBPatternKey b) : a=b := by
  have hi : Function.Injective semBPatternKey := by decide +kernel
  exact hi h

theorem semB_group_key_source (i : Fin 30) :
    (arrayAt COPY_GROUP_LOCAL_COORDINATE_GROUPS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBGroupKey i).1.val ∧
    (arrayAt COPY_GROUP_LOCAL_COORDINATE_LOCALS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBGroupKey i).2.val := by
  fin_cases i <;> decide +kernel

theorem semB_pattern_key_source (i : Fin 43) :
    (arrayAt COPY_PATTERN_LOCAL_COORDINATE_GROUPS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBPatternKey i).1.val ∧
    (arrayAt COPY_PATTERN_LOCAL_COORDINATE_PATTERNS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBPatternKey i).2.1.val ∧
    (arrayAt COPY_PATTERN_LOCAL_COORDINATE_LOCALS ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBPatternKey i).2.2.val ∧
    (arrayAt COPY_PATTERN_LOCAL_OUTPUT_COORDINATES ⟨i.val,by have := i.isLt; scalar_tac⟩).val=(semBPatternOut i).val := by
  fin_cases i <;> decide +kernel

theorem semB_endpoint_group_key (i : Fin 136) (side : Bool) :
    (semBGroupKey (semBEndpointGroup i side)).1.val=
      (if side then 2 else 0)+(semBNativeEndpoint i side).slot.val ∧
    (semBGroupKey (semBEndpointGroup i side)).2.val=(semBNativeEndpoint i side).row.val%16 := by
  cases side <;> fin_cases i <;> decide +kernel

theorem semB_endpoint_pattern_key (i : Fin 136) (side : Bool) :
    (semBPatternKey (semBEndpointPattern i side)).1.val=
      (if side then 2 else 0)+(semBNativeEndpoint i side).slot.val ∧
    (semBPatternKey (semBEndpointPattern i side)).2.1.val=(semBNativeEndpoint i side).pattern.val ∧
    (semBPatternKey (semBEndpointPattern i side)).2.2.val=(semBNativeEndpoint i side).row.val%16 := by
  cases side <;> fin_cases i <;> decide +kernel

theorem semB_pattern_output_key (i : Fin 43) :
    semBPatternId (semBPatternOut i)=(semBPatternKey i).2.1 ∧
    semBPatternOffset ⟨(semBPatternKey i).1.val,by have := (semBPatternKey i).1.isLt; omega⟩≤(semBPatternOut i).val ∧
    (semBPatternOut i).val<semBPatternOffset ⟨(semBPatternKey i).1.val+1,by have := (semBPatternKey i).1.isLt; omega⟩ := by
  fin_cases i <;> decide +kernel

#check semB_group_keys_unique
#print axioms semB_group_keys_unique
#check semB_pattern_keys_unique
#print axioms semB_pattern_keys_unique
#check semB_group_key_source
#print axioms semB_group_key_source
#check semB_pattern_key_source
#print axioms semB_pattern_key_source
#check semB_endpoint_group_key
#print axioms semB_endpoint_group_key
#check semB_endpoint_pattern_key
#print axioms semB_endpoint_pattern_key
#check semB_pattern_output_key
#print axioms semB_pattern_output_key
end AspisRefine.Semantic
