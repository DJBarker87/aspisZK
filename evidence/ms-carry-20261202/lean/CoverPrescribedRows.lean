import CoverSemanticFreshness

/-! Prescribe all received semantic row values AND their final state while
preserving the complete earlier program under one consistent byte oracle. -/
noncomputable section
open Classical
namespace ManySpend.Cover
open V1Close PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- The next state is prescribed even for the last row. Empty sequences retain
the starting state. No distinct-address hypothesis is added: row freshness
and the existing bounded unused-key argument supply consistent programming. -/
theorem prescribed_rows {O : Type} (x : AspisRR.Public)
    (payload : Nat → Fin 256 × Bytes) (rest : List Q4) (r : Nat)
    (state next : State) (H : Hash) (p : Program Bytes State O)
    (fresh : BeforeSemanticRow r (eval H p).1) (limit : r+rest.length ≤ 27)
    (width : ∀ j, r ≤ j → j < r+rest.length →
      (payload j).2.length = semanticPayloadWidth35 j)
    (room : 2*((eval H p).1.length+3*rest.length) < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      (eval K (rowsCode3 x payload r rest.length state)).2.values = rest ∧
      (eval K (rowsCode3 x payload r rest.length state)).2.state =
        if rest = [] then state else next := by
  induction rest generalizing O r state H p with
  | nil => exact ⟨H,rfl,rfl,rfl⟩
  | cons q rest ih =>
    have hr : r < 27 := by simp only [List.length_cons] at limit; omega
    let row := rowCode4 x state r (payload r).1 (payload r).2
    obtain ⟨K,hp,hq,hs⟩ := extend_row_preserving H p x state next r
      (payload r).1 (payload r).2 q
      (fresh r (by omega) hr state _ _ (width r (by omega) (by simp))) (by omega)
    let prior := bind p (fun _ => row)
    have hf : BeforeSemanticRow (r+1) (eval K prior).1 :=
      row_extension_fresh K p x state r _ _ (by rw [hp]; exact fresh) hr
    have plen : (eval K prior).1.length = (eval H p).1.length+3 := by
      rw [eval_bind,hp,List.length_append]
      exact congrArg ((eval H p).1.length+·) (row_eval_length x K state r _ _)
    obtain ⟨L,hprior,hvalues,hstate⟩ := ih (r+1) next K prior hf
      (by simp only [List.length_cons] at limit; omega)
      (fun j hj hb => width j (by omega) (by simp only [List.length_cons]; omega))
      (by rw [plen]; simp only [List.length_cons] at room; omega)
    have htrace := congrArg Prod.fst hprior
    have hleft : eval L p = eval K p := contained_eval_preserved K L p prior
      (by intro av hav; rw [eval_bind]; exact List.mem_append_left _ hav) htrace
    have hrow : eval L row = eval K row := contained_eval_preserved K L row prior
      (by intro av hav; rw [eval_bind]; exact List.mem_append_right _ hav) htrace
    have hvalue : (eval L (stepCode3 x state r (payload r).1 (payload r).2)).2.value = q := by
      change (eval L row).2.challenge = q
      rw [hrow,hq]
    have hnext : (eval L (stepCode3 x state r (payload r).1 (payload r).2)).2.state = next := by
      change (eval L row).2.advanced = next
      rw [hrow,hs]
    refine ⟨L,hleft.trans hp,?_⟩
    simp only [List.length_cons,rowsCode3,eval_bind,eval,hvalue,hnext]
    rw [hvalues,hstate]
    simp only [ite_self,reduceCtorEq,ite_false]
    trivial

end ManySpend.Cover
end
#print axioms ManySpend.Cover.prescribed_rows
