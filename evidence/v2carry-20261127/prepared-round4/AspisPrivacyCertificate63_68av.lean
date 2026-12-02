import AspisPrivacyCertificate63_68ao
import SafePrefixArithmeticS7Core

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- Under the deterministic candidate invariant a sample uses one word,
so the number of expansion reads is at most the number of samples. -/
theorem stream_trace_safe68 (H : Hash) (source : Bool) (seed : State)
    (answers_added : ∀ counter, SafeBlock67 (answer H (.expand source seed counter)))
    (n : Nat) (s : Cursor) (block_added : SafeBlock67 s.block) (word_added : s.word ≤ 8) :
    (Prelude.stream H source seed n s).trace.length ≤ n := by
  induction n generalizing s with
  | zero => simp [Prelude.stream]
  | succ n ih =>
    have next_added := next_safe67 H source seed s answers_added block_added word_added
    have sample_added := sample_safe67 H source seed s answers_added block_added word_added
    have tail_added := ih (next H source seed s).2.1 next_added.2.1 next_added.2.2
    have trace_added := next_trace_le3 H source seed s
    simp only [Prelude.stream,sample_added]
    simp only [List.length_append]
    omega

theorem material_trace_safe68 (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (sec : Secrets) (store : Store) (safe_added : ∀ a, SafeBlock67 (H a)) :
    (material H enc w c sec store).trace.length ≤ 4+21345+4096+4*2^18 := by
  have mask_added := stream_trace_safe68 H false (answer H (maskFrame c sec.root))
    (fun _ => safe_added _) 21345 initial safe_zero67 (by decide)
  have source_added := stream_trace_safe68 H true
    (answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c sec.root))))
    (fun _ => safe_added _) 4096 initial safe_zero67 (by decide)
  unfold material
  dsimp only
  split
  · simp only [List.length_cons]; omega
  · split <;> simp only [List.length_append,List.length_cons,List.length_nil,saltTrace_length3] <;> omega

theorem prelude_trace_safe68 (st : Statement) (w : Witness) (coins : Coins) (H : Hash)
    (enc : Encoder) (available : Fin 16 → Bool) (store : Store)
    (safe_added : ∀ a, SafeBlock67 (H a)) :
    (prelude st w coins H enc available store).trace.length ≤ 6+21345+4096+4*2^18 := by
  unfold prelude
  split
  · split <;> simp
  · rename_i sec secrets_added
    dsimp only
    split
    · simp
    · rename_i ns reserved_added
      have material_added := material_trace_safe68 H enc w
        ⟨answer H (.statement st.pub.pubBytes),
          answer H (.precommit st.pub.pubBytes st.variant
            (answer H (.statement st.pub.pubBytes)) sec.nonce),sec.nonce⟩ sec ns safe_added
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega

theorem safe_prefix_budget68 :
    (6+21345+4096+4*2^18)+2*524287+46 = (2122643:Nat) := SafePrefixArithmeticS7Core.exact_count

theorem honestPrefix_safe_bound68 {Seed : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : AspisRR.Public) (history : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (safe_added : ∀ a, SafeBlock67 (H a)) :
    (eval H (honestCode3 data seed x history helper padding enc mask)).1.length ≤ 2122643 := by
  rw [causal_eval3]
  dsimp only
  have prelude_added := prelude_trace_safe68 ⟨x,(data seed).variant⟩ (data seed).witness
    (data seed).coins H (eraseEncoder (data seed).encoder) (data seed).available (data seed).store safe_added
  have count_added := run_count_le3 x H (nonceId (data seed).coins.1) (data seed).coins
    (prelude ⟨x,(data seed).variant⟩ (data seed).witness (data seed).coins H
      (eraseEncoder (data seed).encoder) (data seed).available (data seed).store)
    helper (Semantic.applyPadding padding) (fun r => enc (restrictReady r)) (fun r => mask (restrictReady r))
  change Semantic.readCount x H _ ≤ 2122643
  unfold runAttempt3R Semantic.runAttempt
  dsimp only at count_added ⊢
  norm_num at prelude_added count_added
  omega

theorem honestArithmetic_safe_bound68 {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : AspisRR.Public) (history : AspisRR.History) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (a : Arith4 C) (safe_added : ∀ b, SafeBlock67 (H b)) :
    (eval H (honestCode4 data seed x history helper padding enc mask a)).1.length < 2200000 := by
  have prefix_added := honestPrefix_safe_bound68 data seed x history H helper padding enc mask safe_added
  have suffix_added := (afterPrefix4_count a (data seed) x H helper padding enc mask
    (eval H (honestCode3 data seed x history helper padding enc mask))).2
  rw [honestCode4_eval,List.length_append]
  omega

#print axioms stream_trace_safe68
#print axioms material_trace_safe68
#print axioms prelude_trace_safe68
#print axioms safe_prefix_budget68
#print axioms honestPrefix_safe_bound68
#print axioms honestArithmetic_safe_bound68
end PTOP.AspisPrivacyCertificate62
