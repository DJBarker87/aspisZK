import V1SemanticFreshness

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeWidths35P
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048

/-- Equality of a containing actual trace preserves every subprogram whose
reads occur in it. Repeated addresses are handled by oracle consistency. -/
theorem contained_eval_preserved {A B : Type} (H K : Hash)
    (p : Program Bytes State A) (q : Program Bytes State B)
    (sub : ∀ av ∈ (eval H p).1, av ∈ (eval H q).1)
    (keep : (eval K q).1 = (eval H q).1) : eval K p = eval H p := by
  apply eval_agree8
  intro av hav
  have hm : av ∈ (eval K q).1 := keep ▸ sub av hav
  exact (eval_answers8 K q av hm).trans (eval_answers8 H p av hav).symm

def challengeRows (x : AspisRR.Public) (payload : Nat → List Q4 → Fin 256 × Bytes)
    (n r : Nat) (state : State) (alpha : List Q4) : Program Bytes State (List Q4) :=
  match n with
  | 0 => .done alpha
  | n+1 => bind (rowCode4 x state r (payload r alpha).1 (payload r alpha).2) fun row =>
      challengeRows x payload n (r+1) row.advanced (alpha ++ [row.challenge])

theorem row_eval_length (x : AspisRR.Public) (H : Hash) (s : State)
    (r : Nat) (tag : Fin 256) (payload : Bytes) :
    (eval H (rowCode4 x s r tag payload)).1.length = 3 := by
  rw [rowCode4_eval]
  simp only [Row4.reads,List.length_cons,List.length_nil]

/-- Prescribe a sequence of adaptive semantic challenges using ONE oracle,
while preserving the complete earlier execution. The freshness and size
conditions are explicit intermediate obligations, not headline premises. -/
theorem consistent_challenge_rows {O : Type} (x : AspisRR.Public)
    (payload : Nat → List Q4 → Fin 256 × Bytes) (rest : List Q4)
    (r : Nat) (state : State) (alpha : List Q4) (H : Hash) (p : Program Bytes State O)
    (fresh : BeforeSemanticRow r (eval H p).1)
    (limit : r + rest.length ≤ 27)
    (width : ∀ j a, r ≤ j → j < r+rest.length →
      (payload j a).2.length = semanticPayloadWidth35 j)
    (room : 2*((eval H p).1.length + 3*rest.length) < 2^128) :
    ∃ K : Hash, eval K p = eval H p ∧
      (eval K (challengeRows x payload rest.length r state alpha)).2 = alpha ++ rest := by
  induction rest generalizing r state alpha H p with
  | nil => exact ⟨H,rfl,by simp only [List.length_nil,challengeRows,eval,List.append_nil]⟩
  | cons q rest ih =>
    have hr : r < 27 := by simp only [List.length_cons] at limit; omega
    let row := rowCode4 x state r (payload r alpha).1 (payload r alpha).2
    obtain ⟨K,hp,hq,hs⟩ := extend_row_preserving H p x state 0 r
      (payload r alpha).1 (payload r alpha).2 q
      (fresh r (by omega) hr state _ _ (width r alpha (by omega) (by simp; omega)))
      (by omega)
    let prior := bind p (fun _ => row)
    have hf : BeforeSemanticRow (r+1) (eval K prior).1 := by
      apply row_extension_fresh K p x state r _ _
      · rw [hp]; exact fresh
      · exact hr
    have plen : (eval K prior).1.length = (eval H p).1.length + 3 := by
      rw [eval_bind,hp,List.length_append]
      exact congrArg ((eval H p).1.length + ·) (row_eval_length x K state r _ _)
    obtain ⟨L,hprior,hrest⟩ := ih (r+1) 0 (alpha ++ [q]) K prior hf
      (by simp only [List.length_cons] at limit; omega)
      (fun j a hj hb => width j a (by omega) (by simp only [List.length_cons]; omega))
      (by rw [plen]; simp only [List.length_cons] at room; omega)
    have htrace := congrArg Prod.fst hprior
    have hleft : eval L p = eval K p := contained_eval_preserved K L p prior
      (by intro av hav; rw [eval_bind]; exact List.mem_append_left _ hav) htrace
    have hrow : eval L row = eval K row := contained_eval_preserved K L row prior
      (by intro av hav; rw [eval_bind]; exact List.mem_append_right _ hav) htrace
    refine ⟨L,hleft.trans hp,?_⟩
    simp only [List.length_cons,challengeRows,eval_bind]
    change (eval L (challengeRows x payload rest.length (r+1)
      (eval L row).2.advanced (alpha ++ [(eval L row).2.challenge]))).2 = _
    rw [hrow,hq,hs,hrest,List.append_assoc,List.singleton_append]

#print axioms contained_eval_preserved
#print axioms row_eval_length
#print axioms consistent_challenge_rows
end V1Close
