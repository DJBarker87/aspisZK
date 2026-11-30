import V1PrefixFreshness

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode preludeCode c2Code3

theorem beforeSemanticRow_nil (r : Nat) : BeforeSemanticRow r [] := by
  intro j hj hb s tag payload width av hav
  cases hav

theorem beforeSemanticRow_bind {A B : Type} (r : Nat) (H : Hash)
    (p : Program Bytes State A) (f : A → Program Bytes State B)
    (hp : BeforeSemanticRow r (eval H p).1)
    (hf : ∀ a, BeforeSemanticRow r (eval H (f a)).1) :
    BeforeSemanticRow r (eval H (bind p f)).1 := by
  rw [eval_bind]
  exact beforeSemanticRow_append hp (hf _)

theorem early_step_before_arithmetic (x : AspisRR.Public) (H : Hash) (state : State)
    (r : Nat) (tag : Fin 256) (payload : Bytes) (width : payload.length ≤ 32) :
    BeforeSemanticRow 15 (eval H (stepCode3 x state r tag payload)).1 := by
  intro j hj hb s tag' payload' width' av hav he
  have large : 896 ≤ payload'.length := width' ▸ later_semantic_width j hj
  simp only [stepCode3,eval,List.mem_cons,List.not_mem_nil,or_false] at hav
  rcases hav with rfl | rfl | rfl
  all_goals
    have len := congrArg List.length he
    simp only [AspisRR.Repaired.frameAddress,semantic_length35,AspisRR.Fixed.challengeInput,AspisRR.Fixed.advanceInput,
      List.length_append,bytes_length,List.length_singleton] at len
    omega

theorem early_rows_before_arithmetic (x : AspisRR.Public) (H : Hash)
    (payload : Nat → Fin 256 × Bytes) (r n : Nat) (state : State)
    (width : ∀ j, r ≤ j → j < r+n → (payload j).2.length ≤ 32) :
    BeforeSemanticRow 15 (eval H (rowsCode3 x payload r n state)).1 := by
  induction n generalizing r state with
  | zero => exact beforeSemanticRow_nil 15
  | succ n ih =>
    unfold rowsCode3
    apply beforeSemanticRow_bind
    · exact early_step_before_arithmetic x H state r _ _ (width r (by omega) (by omega))
    · intro z
      apply beforeSemanticRow_bind
      · exact ih (r+1) z.state (fun j hj hb => width j (by omega) (by omega))
      · intro tail
        exact beforeSemanticRow_nil 15

theorem semantic_before_arithmetic (x : AspisRR.Public) (H : Hash) (attempt : Nat)
    (coins : Coins) (store : Store) (ready : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (width : ∀ r hs i, (enc r hs i).length = 128) :
    BeforeSemanticRow 15
      (eval H (semanticCode x attempt coins store ready state prior helper pad enc mask)).1 := by
  unfold semanticCode
  apply beforeSemanticRow_bind
  · exact early_step_before_arithmetic x H state 0 0 [] (by simp)
  · intro z0
    apply beforeSemanticRow_bind
    · exact early_step_before_arithmetic x H z0.state 1 0 [] (by simp)
    · intro z1
      split
      · exact beforeSemanticRow_nil 15
      · rename_i raw hh
        split
        · exact beforeSemanticRow_nil 15
        · rename_i hs hp
          split
          · exact beforeSemanticRow_nil 15
          · split
            · exact beforeSemanticRow_nil 15
            · apply beforeSemanticRow_bind
              · apply tree_before_arithmetic x H _ .c2
                intro i hi
                change (enc (restrictReady ready) hs i).length ≤ 480
                rw [width]
                omega
              · intro tree
                apply beforeSemanticRow_bind
                · apply early_rows_before_arithmetic
                  intro j hj hb
                  have hw := prefix_payload_width35 tree.1 (mask (restrictReady ready) hs) j hj (by omega)
                  rw [hw]
                  simp only [semanticPayloadWidth35]
                  split <;> try omega
                  split <;> try omega
                  split <;> omega
                · intro rows
                  exact beforeSemanticRow_nil 15

#print axioms beforeSemanticRow_nil
#print axioms beforeSemanticRow_bind
#print axioms early_step_before_arithmetic
#print axioms early_rows_before_arithmetic
#print axioms semantic_before_arithmetic
end V1Close
