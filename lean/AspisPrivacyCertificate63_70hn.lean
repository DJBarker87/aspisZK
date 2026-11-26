import AspisPrivacyCertificate63_70hm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.ComposeChallenge40P PTOP.ComposeTerminal31P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33

/-- Relative physical ordinal of the whole post-prelude chain, retaining
its interleaved forests and the arithmetic/opening block boundaries. -/
def transcriptChainOffset70 (t : Fin 115) : Nat :=
  let c := transcriptCoordinateX t.val
  if c.1 = .prefixTranscript then c.2
  else if c.1 = .arithmetic then B40+44+c.2 else B40+80+c.2

/-- All 115 exact native labels lie at fixed relative physical offsets in
ONE post-prelude segment. Only its starting physical offset is existential.
No Good, paired-run, rejection-count or equal-offset hypothesis occurs. -/
theorem native_chain_fixed_offsets70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8) (pub : Publication)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    ∃ offset : Nat, ∀ t : Fin 115, ∃ a : (Occurrence33 × Bytes) × State,
      (nativeHistory68 s0 store x u)[offset+transcriptChainOffset70 t]? = some a ∧
      a.1.1 = (k.val,transcriptCoordinateX t.val) := by
  let H := nativeHash68 s0 store x u
  let s := withCoins50 s0 (jointCoins62 u)
  obtain ⟨target,reached,slots⟩ := native_published_chain_coordinate70 s0 store x u k pub published_added
  obtain ⟨precheck,targetS,reachedS,⟨stage⟩⟩ := native_published_stage63 s store H k.val pub published_added
  obtain ⟨m,hm,sm⟩ := reached_threaded35 H s 8 0 store k.val target reached
  obtain ⟨n,hn,sn⟩ := reached_threaded35 H s 8 0 store k.val targetS reachedS
  have mn : m = n := by omega
  rw [mn] at sm
  have target_eq : targetS = target := sn.trans sm.symm
  rw [target_eq] at stage
  have variant : (attemptData7 (backbone21 s).data k.val target).variant = 2 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
  obtain ⟨prefLength,arithLength,_⟩ := transcript_chain_block_lengths70 H s store k.val target pub stage variant precheck reached
  obtain ⟨before,after,segment⟩ := native_chain_after_segment70 s0 store x u k.val target precheck reached
  let pref := markReads36s k.val .prefixTranscript 0 (nativeAfterBlock36s H s k.val target .prefixTranscript)
  let arith := markReads36s k.val .arithmetic 0 (nativeAfterBlock36s H s k.val target .arithmetic)
  let opening := markReads36s k.val .opening 0 (nativeAfterBlock36s H s k.val target .opening)
  have prefCount : pref.length = B40+44 := by simpa only [pref,mark_reads_length36s] using prefLength
  have arithCount : arith.length = 36 := by simpa only [arith,mark_reads_length36s] using arithLength
  change nativeHistory68 s0 store x u = before ++ pref ++ arith ++ opening ++ after at segment
  refine ⟨before.length,?_⟩
  intro t
  obtain ⟨_,a,_,_,slot,_⟩ := slots t
  let e : Bytes × State := (a.1.2,a.2)
  have block : (transcriptCoordinateX t.val).1 = .prefixTranscript ∨
      (transcriptCoordinateX t.val).1 = .arithmetic ∨ (transcriptCoordinateX t.val).1 = .opening := by
    cases hb : (transcriptCoordinateX t.val).1 <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | simp only [hb,nativeAfterBlock36s,List.getElem?_nil,reduceCtorEq] at slot
  rcases block with bp | ba | bo
  · rw [bp] at slot
    have seg : nativeHistory68 s0 store x u = before ++ pref ++ (arith ++ opening ++ after) := by
      simpa only [List.append_assoc] using segment
    have index := marked_read_index70 _ before (arith ++ opening ++ after) k.val .prefixTranscript 0 _ seg
      (transcriptCoordinateX t.val).2 e slot
    refine ⟨(((k.val,Block33.prefixTranscript, (transcriptCoordinateX t.val).2),e.1),e.2),?_,Prod.ext rfl (Prod.ext bp.symm rfl)⟩
    simpa only [Nat.zero_add,transcriptChainOffset70,if_pos bp] using index
  · rw [ba] at slot
    have seg : nativeHistory68 s0 store x u = (before ++ pref) ++ arith ++ (opening ++ after) := by
      simpa only [List.append_assoc] using segment
    have index := marked_read_index70 _ (before ++ pref) (opening ++ after) k.val .arithmetic 0 _ seg
      (transcriptCoordinateX t.val).2 e slot
    refine ⟨(((k.val,Block33.arithmetic, (transcriptCoordinateX t.val).2),e.1),e.2),?_,Prod.ext rfl (Prod.ext ba.symm rfl)⟩
    have offsets : (before ++ pref).length+(transcriptCoordinateX t.val).2 =
        before.length+transcriptChainOffset70 t := by
      simp only [List.length_append,prefCount,transcriptChainOffset70,ba,reduceCtorEq,if_false,if_true]
      omega
    simpa only [Nat.zero_add,offsets] using index
  · rw [bo] at slot
    have index := marked_read_index70 _ (before ++ pref ++ arith) after k.val .opening 0 _ segment
      (transcriptCoordinateX t.val).2 e slot
    refine ⟨(((k.val,Block33.opening, (transcriptCoordinateX t.val).2),e.1),e.2),?_,Prod.ext rfl (Prod.ext bo.symm rfl)⟩
    have offsets : (before ++ pref ++ arith).length+(transcriptCoordinateX t.val).2 =
        before.length+transcriptChainOffset70 t := by
      simp only [List.length_append,prefCount,arithCount,transcriptChainOffset70,bo,reduceCtorEq,if_false,if_true]
      omega
    simpa only [Nat.zero_add,offsets] using index

#print axioms native_chain_fixed_offsets70
end PTOP.AspisPrivacyCertificate62
