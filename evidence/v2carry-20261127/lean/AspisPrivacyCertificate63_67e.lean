import AspisPrivacyCertificate63_67d

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeSeparation36sP
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- A deterministic sampler invariant, not an extra security event. -/
def SafeBlock67 (b : State) : Prop := ∀ w : Nat, w < 8 → candidate b w < modulus

theorem safe_indexState67 (i : Fin 28423216) : SafeBlock67 (indexState66 i.val) := by
  intro w bound_added
  have ib := i.isLt
  interval_cases w <;> norm_num [candidate,littleWord,byteAt,indexState66,modulus]
  omega

theorem safe_word67 (n : Fin 256) (bound_added : n.val < 127) : SafeBlock67 (word36s n) := by
  intro w word_added
  have bytes_added : ∀ j : Nat, byteAt (word36s n) j = n.val := by intro j; rfl
  simp only [candidate,littleWord,bytes_added,modulus]
  omega

theorem safe_zero67 : SafeBlock67 zero := by
  intro w word_added
  norm_num [candidate,littleWord,byteAt,zero,modulus]

theorem bindingTestTape_safe67 (changed : Bool) (i : Fin 28423216) :
    SafeBlock67 (bindingTestTape67 changed i) := by
  cases changed
  · exact safe_indexState67 i
  · by_cases same_added : i = 2676
    · subst i
      simpa [bindingTestTape67] using safe_word67 9 (by decide)
    · simpa [bindingTestTape67,Function.update_of_ne same_added] using safe_indexState67 i

/-- One valid candidate consumes exactly one word; range and cursor bounds
are preserved. ADDED hypotheses are the local block/range invariant. -/
theorem next_safe67 (H : Hash) (source : Bool) (seed : State) (s : Cursor)
    (answers_added : ∀ counter, SafeBlock67 (answer H (.expand source seed counter)))
    (block_added : SafeBlock67 s.block) (word_added : s.word ≤ 8) :
    (next H source seed s).1 < modulus ∧
      SafeBlock67 (next H source seed s).2.1.block ∧
      (next H source seed s).2.1.word ≤ 8 := by
  by_cases refill_added : s.word = 8
  · simp only [next,if_pos refill_added]
    exact ⟨answers_added s.counter 0 (by decide),answers_added s.counter,by decide⟩
  · simp only [next,if_neg refill_added]
    exact ⟨block_added s.word (by omega),block_added,by omega⟩

/-- The concrete sixteen-candidate sample returns immediately under the
local invariant. No recursion through the concrete full stream is used. -/
theorem sample_safe67 (H : Hash) (source : Bool) (seed : State) (s : Cursor)
    (answers_added : ∀ counter, SafeBlock67 (answer H (.expand source seed counter)))
    (block_added : SafeBlock67 s.block) (word_added : s.word ≤ 8) :
    sample H source seed 16 s =
      ⟨some (next H source seed s).1,(next H source seed s).2.1,(next H source seed s).2.2⟩ := by
  have good := (next_safe67 H source seed s answers_added block_added word_added).1
  change sample H source seed (15+1) s = _
  simp only [sample,if_pos good]

/-- Symbolic stream induction supplies success for every count. -/
theorem stream_safe67 (H : Hash) (source : Bool) (seed : State)
    (answers_added : ∀ counter, SafeBlock67 (answer H (.expand source seed counter))) :
    ∀ (n : Nat) (s : Cursor), SafeBlock67 s.block → s.word ≤ 8 →
      ∃ values, (Prelude.stream H source seed n s).value = some values := by
  intro n
  induction n with
  | zero => intro s block_added word_added; exact ⟨[],rfl⟩
  | succ n ih =>
    intro s block_added word_added
    have next_added := next_safe67 H source seed s answers_added block_added word_added
    have sample_added := sample_safe67 H source seed s answers_added block_added word_added
    obtain ⟨values,tail_added⟩ := ih (next H source seed s).2.1 next_added.2.1 next_added.2.2
    refine ⟨(next H source seed s).1 :: values,?_⟩
    simp only [Prelude.stream,sample_added,tail_added,Option.map_some]

#print axioms safe_indexState67
#print axioms safe_word67
#print axioms safe_zero67
#print axioms bindingTestTape_safe67
#print axioms next_safe67
#print axioms sample_safe67
#print axioms stream_safe67
end PTOP.AspisPrivacyCertificate62
