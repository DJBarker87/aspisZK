import V1RowExtension

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- No received address can be the absorb of a remaining arithmetic row.
This is a trace invariant, not a new premise on the requested headline. -/
def BeforeSemanticRow (r : Nat) (rs : List (Bytes × State)) : Prop :=
  ∀ j, r ≤ j → j < 27 → ∀ s tag payload,
    payload.length = semanticPayloadWidth35 j → ∀ av, av ∈ rs →
    av.1 ≠ semanticAbsorbAddress s j tag payload

theorem beforeSemanticRow_mono {r t : Nat} {rs : List (Bytes × State)}
    (h : BeforeSemanticRow r rs) (ht : r ≤ t) : BeforeSemanticRow t rs := by
  intro j hj hb s tag payload width av hav
  exact h j (le_trans ht hj) hb s tag payload width av hav

theorem beforeSemanticRow_append {r : Nat} {xs ys : List (Bytes × State)}
    (hx : BeforeSemanticRow r xs) (hy : BeforeSemanticRow r ys) :
    BeforeSemanticRow r (xs ++ ys) := by
  intro j hj hb s tag payload width av hav
  exact (List.mem_append.mp hav).elim
    (hx j hj hb s tag payload width av) (hy j hj hb s tag payload width av)

/-- Row numbers separate absorbs; the phase addresses have length 33 and
cannot equal any semantic absorb. No assumption on answer values is needed. -/
theorem row_reads_before_next (x : AspisRR.Public) (z : Row4) (hr : z.row < 27) :
    BeforeSemanticRow (z.row+1) (z.reads x) := by
  intro j hj hb s tag payload width av hav
  simp only [Row4.reads,List.mem_cons,List.not_mem_nil,or_false] at hav
  rcases hav with rfl | rfl | rfl
  · intro he
    have he' : semanticAbsorbAddress z.before z.row z.tag z.payload =
        semanticAbsorbAddress s j tag payload := he
    have hrow := semantic_row35 z.before s z.row j z.tag tag z.payload payload
      (by omega) (by omega) he'
    omega
  · intro he
    have hl := congrArg List.length he
    simp only [AspisRR.Repaired.frameAddress,challengeInput,List.length_append,
      bytes_length,List.length_singleton,semantic_length35] at hl
    omega
  · intro he
    have hl := congrArg List.length he
    simp only [AspisRR.Repaired.frameAddress,advanceInput,List.length_append,
      bytes_length,List.length_singleton,semantic_length35] at hl
    omega

/-- The invariant advances when the prescribed row is appended to a
preserved earlier execution. -/
theorem row_extension_fresh {O : Type} (H : Hash) (p : Program Bytes State O)
    (x : AspisRR.Public) (state : State) (r : Nat) (tag : Fin 256) (payload : Bytes)
    (fresh : BeforeSemanticRow r (eval H p).1) (hr : r < 27) :
    BeforeSemanticRow (r+1)
      (eval H (bind p (fun _ => rowCode4 x state r tag payload))).1 := by
  rw [eval_bind,rowCode4_eval]
  apply beforeSemanticRow_append (beforeSemanticRow_mono fresh (by omega))
  exact row_reads_before_next x (rowAnswers4 x H state r tag payload) hr

#print axioms beforeSemanticRow_mono
#print axioms beforeSemanticRow_append
#print axioms row_reads_before_next
#print axioms row_extension_fresh
end V1Close
